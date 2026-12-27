import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s27060 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 158336117121040) (lf 12483280954) (lf 158336117121040) (lf 158336117121040)) (node (lf 1597507) (lf 7674521151578461880332) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 7674674284960909033504) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646761) (lf 117656804573268) (lf 1646761) (lf 1646761)) (node (lf 12416589993) (lf 1022405085873045518) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140365) (lf 6125039686479826386958) (lf 51132727140365) (lf 51132727140365)) (node (lf 111830139851395718072385586) (lf 6936768496512700645414) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 1026940572411920474) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651726) (lf 1022413883174158368) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51133264076821) (lf 7010591491709087449108) (lf 51133264076821) (lf 51133264076821)) (node (lf 3227913) (lf 8117423179721670639676) (lf 3227913) (lf 3227913))) (node (node (lf 10671579275) (lf 117659421818926) (lf 10671579275) (lf 10671579275)) (node (lf 11511025036863824265240) (lf 127558584041528) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810525) (lf 8117423158830949711894) (lf 1810525) (lf 1810525)) (lf 3440955))) (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 1032276) (lf 12013887651) (lf 12013887651)) (node (lf 918844288368394372) (lf 7674584201973245181964) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288176133264657432618) (lf 8117423164328507850784) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624369291) (lf 126452763705446) (lf 13624369291) (lf 13624369291)) (node (lf 12550758539) (lf 1022407285298987028) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 8117315068041846112270) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224480056518695862450) (lf 8117504232420335550502) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840614172431630340) (lf 810742496564248620) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879686313) (lf 1022408385884373028) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215151126) (lf 7305793440084505690132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195157) (lf 7969930293024530235454) (lf 3195157) (lf 3195157))) (node (node (lf 12684894363) (lf 7896044232040197341236) (lf 12684894363) (lf 12684894363)) (node (lf 103916399648923) (lf 1130524465500487742) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967038111) (lf 8117288053041151606810) (lf 14967038111) (lf 14967038111)) (lf 3211591))) (node (node (node (lf 122887) (lf 11543085061) (lf 122887) (lf 122887)) (node (lf 8412526037914533249156) (lf 126459138850916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 8117396131735627300876) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 8191345248612301635616) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 1035923582410866734) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915728511117) (lf 1022405086409916438) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966939791) (lf 8117459183229922230286) (lf 14966939791) (lf 14966939791)) (node (lf 2023657) (lf 8191210149419573297200) (lf 2023657) (lf 2023657))) (node (node (lf 7895918115861830975622) (lf 11543412780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638579237) (lf 1022421580158320678) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 6789122477532624715798) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 8191345269503022563398) (lf 3211553) (lf 3211553))) (node (node (lf 14832607381) (lf 125356405981236) (lf 14832607381) (lf 14832607381)) (node (lf 1548469) (lf 127558584156230) (lf 1548469) (lf 1548469)) (node (lf 1859683) (lf 1044956070164529178) (lf 1859683) (lf 1859683)) (lf 3473751))) (node (node (node (lf 335897) (lf 98965106982964) (lf 335897) (lf 335897)) (node (lf 1035923583082487942) (lf 1022413881831981068) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8560262142083443769540) (lf 1044953870201716748) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735087) (lf 1044936279626022948) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473613) (lf 10604232758) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169870) (lf 138004279771158) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716465226405969936) (lf 7010483405318030360596) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826975096895) (lf 7969840217733447778360) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10805780631) (lf 810743598894448686) (lf 10805780631) (lf 10805780631)) (node (lf 9002857885867424759972) (lf 1022435874480783408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825608357357961242) (lf 6789194535126662774806) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522863)) (node (node (lf 105014032031887) (lf 786486) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819341473) (lf 1130525567025397852) (lf 12819341473) (lf 12819341473)) (node (lf 128108474179749) (lf 7969741125347505913888) (lf 128108474179749) (lf 128108474179749)) (lf 3473761)))) (node (node (node (node (lf 548871) (lf 3391859) (lf 548871) (lf 548871)) (node (lf 10805829777) (lf 119860458373196) (lf 10805829777) (lf 10805829777)) (node (lf 13624713411) (lf 6493947545257412608012) (lf 13624713411) (lf 13624713411)) (node (lf 15638241481) (lf 1044936279357587488) (lf 15638241481) (lf 15638241481))) (node (node (lf 1812045835) (lf 1106004) (lf 1812045835) (lf 1812045835)) (node (lf 1400875) (lf 1022413881966198798) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 7010483402019495477262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007251) (lf 6936804525309719674918) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 10604232800) (lf 12013707411) (lf 12013707411)) (node (lf 26941189365777) (lf 1022424878290599968) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762089264516544363790356) (lf 8117396136133673811988) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3178765) (lf 8117459208518689669180) (lf 3178765) (lf 3178765))) (node (node (lf 14698111123) (lf 11677728814) (lf 14698111123) (lf 14698111123)) (node (lf 1515701) (lf 1022431477239513148) (lf 1515701) (lf 1515701)) (node (lf 53332555767885) (lf 8191237156723686408214) (lf 53332555767885) (lf 53332555767885)) (lf 3178813))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 126458199326806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878649892996) (lf 6494001588452941152268) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941707) (lf 8117450185926272122912) (lf 1941707) (lf 1941707))) (node (node (lf 9887797105876965343236) (lf 917511) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941055082509) (lf 1022420479438716948) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 8117360104038119899150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007269) (lf 1044956070969835558) (lf 2007269) (lf 2007269))) (node (node (lf 12147957909) (lf 837764092583657516) (lf 12147957909) (lf 12147957909)) (node (lf 3691421747) (lf 1022420480512458788) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 1044949472692011028) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326229) (lf 8117540274411494113342) (lf 3326229) (lf 3326229))) (node (node (lf 14832328853) (lf 98962489638964) (lf 14832328853) (lf 14832328853)) (node (lf 9224227824150619963546) (lf 1022425980218163268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690051105) (lf 7010510430214329516058) (lf 53332690051105) (lf 53332690051105)) (lf 3375437))) (node (node (node (lf 1171591) (lf 94567060717612) (lf 1171591) (lf 1171591)) (node (lf 56628540153895) (lf 15435956326) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286981) (lf 8191201122429109239820) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 7969741127546529169444) (lf 7315693645) (lf 7315693645))) (node (node (lf 11745239183) (lf 98966650142772) (lf 11745239183) (lf 11745239183)) (node (lf 6936768500368374268044) (lf 1130504671606538262) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845455) (lf 8191327224318187470862) (lf 16040845455) (lf 16040845455)) (node (lf 2007257) (lf 8117459201921619902512) (lf 2007257) (lf 2007257))) (node (node (lf 1253401) (lf 119858310889516) (lf 1253401) (lf 1253401)) (node (lf 64325255864341) (lf 1022438072832983078) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287332425) (lf 8117288050842128351254) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178789) (lf 8191345275000580702288) (lf 3178789) (lf 3178789))) (node (node (lf 990895282853200020) (lf 12080513076) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 34638576148527) (lf 1022438075651555408) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876195) (lf 6936714450018637217824) (lf 1876195) (lf 1876195)) (lf 3227993))) (node (node (node (lf 1187975) (lf 12080701492) (lf 1187975) (lf 1187975)) (node (lf 3288670247) (lf 1022424876948422668) (lf 3288670247) (lf 3288670247)) (node (lf 1679563) (lf 7674512145478718750734) (lf 1679563) (lf 1679563)) (node (lf 1657386792662171728) (lf 8191201135623248773156) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5436219409) (lf 12483543098) (lf 5436219409) (lf 5436219409)) (node (lf 97318524510351) (lf 1022420479841370138) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912656949392) (lf 8117288049742616723476) (lf 114912656949392) (lf 114912656949392)) (node (lf 14093884496544902398014) (lf 8117423177522647384120) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393365) (lf 95665028251694) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424645268) (lf 127558583975984) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610379350227) (lf 8191147084731138834454) (lf 122610379350227) (lf 122610379350227)) (lf 3260721)) (node (node (lf 122606218043535) (lf 917558) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564849) (lf 138004280361054) (lf 1564849) (lf 1564849)) (node (lf 9003056068993060733092) (lf 6789194540624220913696) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3539315) (lf 286739) (lf 286739)) (node (lf 1319057) (lf 13691125836) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 6936696424625011425292) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 7674692299359418548256) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 14630469637) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 1022424877082640398) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 8191075022739054264334) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 7010609516003201613862) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1294448) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 1022435873407041568) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 7674692292762348781588) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 8117540273311982485564) (lf 3293453) (lf 3293453))) (node (node (lf 102815008776339) (lf 1035923579323858990) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 1130525564877914172) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 8191291199919214952470) (lf 53332690034775) (lf 53332690034775)) (lf 3350935))) (node (node (node (lf 172037) (lf 1294343) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 125358956118106) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430052551) (lf 8191102043237306908684) (lf 14430052551) (lf 14430052551)) (node (lf 1958091) (lf 8191246169420499304480) (lf 1958091) (lf 1958091))) (node (node (lf 11610988683) (lf 1106046) (lf 11610988683) (lf 11610988683)) (node (lf 90673421184014633310388236) (lf 1130517865612050452) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966988999) (lf 8117396132835138928654) (lf 14966988999) (lf 14966988999)) (node (lf 8523800663) (lf 1044936280431329328) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256632912558071889926) (lf 7527109346167288709164) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12550840499) (lf 1022431475628900388) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 1044956069761875988) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277079) (lf 1044957172092092478) (lf 3277079) (lf 3277079))) (node (node (lf 10805747853) (lf 117659824472116) (lf 10805747853) (lf 10805747853)) (node (lf 33539064504365) (lf 1130524465903140932) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555800657) (lf 8117414153830718210074) (lf 53332555800657) (lf 53332555800657)) (lf 3260753))) (node (node (node (lf 57349) (lf 11677319175) (lf 57349) (lf 57349)) (node (lf 88858040197222780681601030) (lf 1022395190134030348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 1044939576550342668) (lf 14564270279) (lf 14564270279)) (node (lf 15906480301) (lf 8117360116132747804708) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745353871) (lf 12080889908) (lf 11745353871) (lf 11745353871)) (node (lf 8707709976289488437388) (lf 1022431474689376278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978771065159822) (lf 6789077440436839301140) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1777849) (lf 1044949474571059248) (lf 1777849) (lf 1777849))) (node (node (lf 5972893719) (lf 1035922479812231212) (lf 5972893719) (lf 5972893719)) (node (lf 101716973740181) (lf 1022418282294476848) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210304249880) (lf 7674584207470803320854) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3309861) (lf 1044957174105358428) (lf 3309861) (lf 3309861))) (node (node (lf 88521357615255) (lf 12482723894) (lf 88521357615255) (lf 88521357615255)) (node (lf 1432179320012849198) (lf 127558584238160) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1876069) (lf 8117306070738196004896) (lf 1876069) (lf 1876069)) (lf 3440987))) (node (node (node (lf 1187973) (lf 12482723845) (lf 1187973) (lf 1187973)) (node (lf 3825606697) (lf 1022435872064864268) (lf 3825606697) (lf 3825606697)) (node (lf 1663171) (lf 7674521152677973508110) (lf 1663171) (lf 1663171)) (node (lf 1657386792527724592) (lf 1044939578160955428) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14026940559) (lf 117658348077140) (lf 14026940559) (lf 14026940559)) (node (lf 131403519221903) (lf 1130517866014703642) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 7231862348601457147924) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 7969930289725995352120) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 837765194645454894) (lf 1269787) (lf 1269787)) (node (lf 65425170178103) (lf 1022424879901212728) (lf 65425170178103) (lf 65425170178103)) (node (lf 121510733439131) (lf 8117396137233185439766) (lf 121510733439131) (lf 121510733439131)) (lf 3424567)) (node (node (lf 8191210140627843104918) (lf 117660227125306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685025441) (lf 7969633027961332547596) (lf 12685025441) (lf 12685025441)) (node (lf 13208400242012121219110) (lf 7305703374689027883040) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 786516) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 7969714092754625363980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909355) (lf 7231979448788838760480) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 786439) (lf 10403045515) (lf 10403045515)) (node (lf 11745452195) (lf 1022438071222370318) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 8117306060842591354894) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056371) (lf 8117423167627042734118) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 6862972516317008347180) (lf 1220629) (lf 1220629)) (node (lf 11216124826914660876304) (lf 1022439171941974048) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106488855) (lf 7969849205141493235732) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 1044957171957874748) (lf 3244303) (lf 3244303))) (node (node (lf 120409073868939) (lf 12080037940) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665770) (lf 1022431477373730878) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1576329145255452758) (lf 8191345243114743496726) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3227973))) (node (node (node (lf 1220741) (lf 810742499986800684) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 15301640288) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044291) (lf 8117360102938608271372) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056395) (lf 1044949473497317408) (lf 2056395) (lf 2056395))) (node (node (lf 13758734477) (lf 94568604221484) (lf 13758734477) (lf 13758734477)) (node (lf 95119232770189) (lf 1022439171136667668) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966988943) (lf 8117414147233648443406) (lf 14966988943) (lf 14966988943)) (node (lf 7986667575) (lf 8191201142220318539824) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421443301523) (lf 102266124582956) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824083) (lf 127558583877668) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 8191048005539336503318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195163) (lf 8191327254005001420868) (lf 3195163) (lf 3195163))) (node (node (lf 14832377997) (lf 981883683269722164) (lf 14832377997) (lf 14832377997)) (node (lf 1548475) (lf 1022435875957178438) (lf 1548475) (lf 1548475)) (node (lf 12986944728738600517712) (lf 1044949473094664218) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473749))) (node (node (node (lf 598023) (lf 98965106638900) (lf 598023) (lf 598023)) (node (lf 127005338427555) (lf 1022405085738827788) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 8117504218126684389388) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 7010591500505180471332) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731791) (lf 117658348077110) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994319) (lf 1130524462816133142) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 6051252713483388846100) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007707) (lf 1044956071640924208) (lf 1007707) (lf 1007707))) (node (node (lf 3825475609) (lf 11543756844) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447573) (lf 1022424879364341808) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 7305658333195195957270) (lf 1794139) (lf 1794139)) (lf 3457325)) (node (node (lf 122606352326807) (lf 117655261069366) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325087) (lf 1022439175700070488) (lf 12819325087) (lf 12819325087)) (node (lf 13134568224772871192612) (lf 6789149504627947126816) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3318163))) (node (node (node (lf 1384593) (lf 112156629106695) (lf 1384593) (lf 1384593)) (node (lf 15637749927) (lf 1130525561656688652) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 6493947546356924235790) (lf 14698504331) (lf 14698504331)) (node (lf 974931) (lf 8117540260117842952228) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 117658348159062) (lf 14027202705) (lf 14027202705)) (node (lf 105015105872015) (lf 1130525562596212762) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569923) (lf 1044926382947483668) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 8191327247407931654200) (lf 3547567) (lf 3547567))) (node (node (lf 1270064574753816586) (lf 11677630510) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 93696104730989123407855638) (lf 1022435875017654328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 8117414151631694954518) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277113)) (node (node (lf 1318945) (lf 125356808634426) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 8191020978444014092300) (lf 1515697) (lf 1515697)) (node (lf 9076870068535266394310) (lf 8191147090228696973344) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391851))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 1297089471455625232) (lf 963882476215369804) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4765294659) (lf 7969669056758351577100) (lf 4765294659) (lf 4765294659)) (node (lf 15638257893) (lf 7969822190140798730272) (lf 15638257893) (lf 15638257893))) (node (node (lf 7379454317793767374980) (lf 9060483156) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637815465) (lf 1130491476929937422) (lf 15637815465) (lf 15637815465)) (node (lf 51132458639373) (lf 6493974567954688507918) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023669) (lf 7010555472807673069606) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 14631026778) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715618958) (lf 1022418281220735008) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 7231952420594004721684) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 8191210156016643063868) (lf 3260681) (lf 3260681))) (node (node (lf 12550660251) (lf 963865986225324078) (lf 12550660251) (lf 12550660251)) (node (lf 1405154423445192728) (lf 1022421581634715708) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332555817045) (lf 8191210135125922136086) (lf 53332555817045) (lf 53332555817045)) (lf 3473723))) (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 119861129461846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 7969732107153134878732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958125) (lf 8191210140623480274976) (lf 1958125) (lf 1958125))) (node (node (lf 7453250302387237781643) (lf 126452897923174) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6862972516324592599178) (lf 1022408384810631188) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8117504253868195217548) (lf 6936768483318561112078) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852564565) (lf 8117540261217354580006) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182981059645284720644) (lf 8043591158634331406380) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11879686289) (lf 1130494776941264932) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 7969930269934786052116) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227925) (lf 8117504245614475083838) (lf 3227925) (lf 3227925))) (node (node (lf 14832378011) (lf 102266661453876) (lf 14832378011) (lf 14832378011)) (node (lf 105015911211163) (lf 1130525565012131902) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610177982622) (lf 1044923084815204378) (lf 122610177982622) (lf 122610177982622)) (lf 3227975))) (node (node (node (lf 188423) (lf 11543814188) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 1035953267077333092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 8191183108030599725068) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 1044956070567182368) (lf 7584194661) (lf 7584194661))) (node (node (lf 1215997189231337478) (lf 95668115734574) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 130304007577741) (lf 1022408384944848918) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845511) (lf 7969930266636251168782) (lf 16040845511) (lf 16040845511)) (node (lf 2023641) (lf 7969876242132420296752) (lf 2023641) (lf 2023641))) (node (node (lf 963853893275631750) (lf 8043744281021662281772) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538930286629) (lf 1022424878693253158) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348821) (lf 7010483406417541988374) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244321) (lf 8117540284307098763344) (lf 3244321) (lf 3244321))) (node (node (lf 14832607373) (lf 1026919679543509044) (lf 14832607373) (lf 14832607373)) (node (lf 1548461) (lf 138004280164422) (lf 1548461) (lf 1548461)) (node (lf 827491) (lf 6125057710773940551712) (lf 827491) (lf 827491)) (lf 3490135))) (node (node (node (lf 598041) (lf 12080021509) (lf 598041) (lf 598041)) (node (lf 1035923583015338118) (lf 1022418279878557708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 8191345237617185357836) (lf 6107537483) (lf 6107537483)) (node (lf 1958119) (lf 7010609514903689986084) (lf 1958119) (lf 1958119))) (node (node (lf 5435957261) (lf 918836589168787514) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943850287122137102) (lf 1022405086678351898) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716473473078722576) (lf 7231844334202947633172) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 69826438225983) (lf 8117414170323392626744) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416393367) (lf 918829986595913774) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424759956) (lf 1022438073504071728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608357357895706) (lf 7674638250666331865110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178801)) (node (node (lf 122606218076303) (lf 8456503350) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564861) (lf 127558584336476) (lf 1564861) (lf 1564861)) (node (lf 9003074085041039229124) (lf 8117315077937450762272) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3424627) (lf 155659) (lf 155659)) (node (lf 1319071) (lf 13690994764) (lf 1319071) (lf 1319071)) (node (lf 14161584323) (lf 6051252709085342334988) (lf 14161584323) (lf 14161584323)) (node (lf 15638241449) (lf 7010609512704666730528) (lf 15638241449) (lf 15638241449))) (node (node (lf 1812062219) (lf 1026938371845161046) (lf 1812062219) (lf 1812062219)) (node (lf 3154485291) (lf 1130500273023090702) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 7674566188674247294990) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 7674674288259443916838) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 15302115428) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688749) (lf 1022425977802244128) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632852) (lf 1044936278552281108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3195149) (lf 7969930291925018607676) (lf 3195149) (lf 3195149))) (node (node (lf 12550627467) (lf 95665968119854) (lf 12550627467) (lf 12550627467)) (node (lf 12416622761) (lf 1130517868296405052) (lf 12416622761) (lf 12416622761)) (node (lf 14832853197) (lf 8191246163922941165590) (lf 14832853197) (lf 14832853197)) (lf 3277117))) (node (node (node (lf 1597603) (lf 117658348478550) (lf 1597603) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 14362214486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 7010510422517748121612) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 8191237162221244547104) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017446539126980612) (lf 1106032) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 1022421578950361108) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898083468) (lf 8191147080333092323342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007221) (lf 7010591507102250238000) (lf 2007221) (lf 2007221))) (node (node (lf 810731505810817156) (lf 963864884029079596) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959857203) (lf 1022421580024102948) (lf 3959857203) (lf 3959857203)) (node (lf 135804653084887) (lf 8117540251321749930004) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162391) (lf 8191327250706466537534) (lf 3162391) (lf 3162391))) (node (node (lf 12684845197) (lf 12080283700) (lf 12684845197) (lf 12684845197)) (node (lf 9224218816401005428890) (lf 1022431477776384068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 7010555466210603302938) (lf 53332690018385) (lf 53332690018385)) (lf 3457357))) (node (node (node (lf 1237127) (lf 95666571755566) (lf 1237127) (lf 1237127)) (node (lf 30239724199971) (lf 15436071014) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973352521) (lf 7674701295563557027852) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 1044926384021225508) (lf 7315693613) (lf 7315693613))) (node (node (lf 96217938911371) (lf 837768497341087796) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 1022420479572934678) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978771065159878) (lf 8191345238716696985614) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2007225) (lf 1044943977012838448) (lf 2007225) (lf 2007225))) (node (node (lf 1677910037) (lf 981879285223211052) (lf 1677910037) (lf 1677910037)) (node (lf 33538661720085) (lf 1130524463889874982) (lf 33538661720085) (lf 33538661720085)) (node (lf 103971162662587912732344344) (lf 8191075027137100775446) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195173) (lf 1044956073788407888) (lf 3195173) (lf 3195173))) (node (node (lf 990895282853200012) (lf 12080627764) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 69823216705591) (lf 1130524466708447312) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 7010501426313609642016) (lf 1892579) (lf 1892579)) (lf 3277145))) (node (node (node (lf 1253511) (lf 98965107228724) (lf 1253511) (lf 1253511)) (node (lf 3825541159) (lf 1022425976460066828) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 8117234003248553295886) (lf 13758980291) (lf 13758980291)) (node (lf 1657386792662171696) (lf 7674701308757696561188) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9731956877) (lf 102265185615930) (lf 9731956877) (lf 9731956877)) (node (lf 97318524477583) (lf 1022421579353014298) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 8191075026037589147668) (lf 1728595) (lf 1728595)) (node (lf 14093884496544365527102) (lf 1044939579503132728) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563877013) (lf 11677384750) (lf 14563877013) (lf 14563877013)) (node (lf 34638441930803) (lf 138004279984176) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610379350219) (lf 1044931880639922198) (lf 122610379350219) (lf 122610379350219)) (lf 3309873)) (node (node (lf 122608365592719) (lf 1032246) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564833) (lf 5903597691702104670220) (lf 1564833) (lf 1564833)) (node (lf 9003074083391570215076) (lf 6936768493214165762080) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 13691240524) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 7010483400919983849484) (lf 55531042054213) (lf 55531042054213)) (node (lf 892971) (lf 7969840204539308245024) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 14630838362) (lf 10403029131) (lf 10403029131)) (node (lf 11611234467) (lf 1022425976594284558) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 1044923084009897998) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 7969840207837843128358) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 10604232816) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672337) (lf 1130522264463933472) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775721031) (lf 7969840197942238478356) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326221) (lf 8191327249606954909756) (lf 3326221) (lf 3326221))) (node (node (lf 102815008776331) (lf 126455514972206) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638710399003) (lf 127558584074300) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701915) (lf 1044949472826228758) (lf 69825498701915) (lf 69825498701915)) (lf 3547567))) (node (node (node (lf 303109) (lf 1294471) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 126458467762266) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503794375) (lf 7010555458514021908492) (lf 15503794375) (lf 15503794375)) (node (lf 1958059) (lf 7969930276531855818784) (lf 1958059) (lf 1958059))) (node (node (lf 13758472331) (lf 94568603631660) (lf 13758472331) (lf 13758472331)) (node (lf 90673421238057828838834188) (lf 1022435872601735188) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040730823) (lf 7010609502809062080526) (lf 16040730823) (lf 16040730823)) (node (lf 8523800631) (lf 7010609521500759752752) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777027746147745798) (lf 837764094328520748) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12148170915) (lf 1022435873675477028) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 7010456384819777716246) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293463) (lf 1044943978355015748) (lf 3293463) (lf 3293463))) (node (node (lf 12684894357) (lf 963869284760207412) (lf 12684894357) (lf 12684894357)) (node (lf 173726931255340) (lf 1022439174357893188) (lf 173726931255340) (lf 173726931255340)) (node (lf 53332555800609) (lf 8117423161029972967450) (lf 53332555800609) (lf 53332555800609)) (lf 3342673))) (node (node (node (lf 139271) (lf 11678048302) (lf 139271) (lf 139271)) (node (lf 96218610196643) (lf 1022398488668962828) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638012103) (lf 1044942875085275148) (lf 15638012103) (lf 15638012103)) (node (lf 130307430383788) (lf 8191147092427720228900) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 6420178585566483398790) (lf 98966650732596) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433647) (lf 1130517865746268182) (lf 1433647) (lf 1433647)) (node (lf 1071978771065127054) (lf 7969669061156398088212) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 15638143161) (lf 8117540266714912718896) (lf 15638143161) (lf 15638143161))) (node (node (lf 2214797333) (lf 126455380754476) (lf 2214797333) (lf 2214797333)) (node (lf 103915996995749) (lf 1022420481317765168) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 7969732112650693017622) (lf 14564384969) (lf 14564384969)) (lf 3227943)) (node (node (lf 88521357615247) (lf 13690830902) (lf 88521357615247) (lf 88521357615247)) (node (lf 1432213954964701230) (lf 138004280246352) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 64328208785445) (lf 8191093047033168429088) (lf 64328208785445) (lf 64328208785445)) (lf 3473755))) (node (node (node (lf 1253509) (lf 12483338298) (lf 1253509) (lf 1253509)) (node (lf 11342766245) (lf 1022438071088152588) (lf 11342766245) (lf 11342766245)) (node (lf 1794251) (lf 8117243010447808053262) (lf 1794251) (lf 1794251)) (node (lf 974965) (lf 7969930278730879074340) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 10603987028) (lf 11879456909) (lf 11879456909)) (node (lf 105015105904807) (lf 1022435873004388378) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698602707) (lf 7674584206371291693076) (lf 14698602707) (lf 14698602707)) (node (lf 3326211) (lf 8117504242315940200504) (lf 3326211) (lf 3326211))) (node (node (lf 50031738707987) (lf 102266258800686) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772698647) (lf 1022425979412856888) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066907) (lf 1044936278686498838) (lf 122610245066907) (lf 122610245066907)) (lf 3178809)) (node (node (lf 8191210140627843104910) (lf 119859250413626) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 8117206980551277395980) (lf 1548465) (lf 1548465)) (node (lf 108203214782563297027211302) (lf 7674638256163890004000) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457383)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 15301640276) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 8117288045344570212364) (lf 125907571876035) (lf 125907571876035)) (node (lf 811083) (lf 7305766425083811184672) (lf 811083) (lf 811083))) (node (node (lf 11476787339) (lf 1106016) (lf 11476787339) (lf 11476787339)) (node (lf 12550791339) (lf 1130524462279262222) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 6936723447322287325198) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 8191210143922015158310) (lf 1859795) (lf 1859795))) (node (node (lf 46732801122323) (lf 95669054717996) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 1130525562998865952) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 8117423157731438084116) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260687) (lf 7969876249829001691198) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539877081226) (lf 98964502659124) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550600218) (lf 1130517868430622782) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967070935) (lf 1044956069896093718) (lf 14967070935) (lf 14967070935)) (lf 3260741))) (node (node (node (lf 1351813) (lf 918828887084204039) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 15435874400) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 8191147079233580695564) (lf 15503909063) (lf 15503909063)) (node (lf 2056363) (lf 8117540257918819696672) (lf 2056363) (lf 2056363))) (node (node (lf 7527046280383705464964) (lf 810743601041932334) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 1130525562193559572) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730767) (lf 7674701296663068655630) (lf 16040730767) (lf 16040730767)) (node (lf 2023655) (lf 7674701315354766327856) (lf 2023655) (lf 2023655))) (node (node (lf 118208171548823) (lf 837764097147093036) (lf 118208171548823) (lf 118208171548823)) (node (lf 837768498751226002) (lf 1022413883576811558) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076770979996205891734) (lf 6051252714582900473878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244315) (lf 1044953873959813188) (lf 3244315) (lf 3244315))) (node (node (lf 14832607393) (lf 1026919677798645812) (lf 14832607393) (lf 14832607393)) (node (lf 12685107381) (lf 1022438074980466758) (lf 12685107381) (lf 12685107381)) (node (lf 12986944728738600517664) (lf 8117540254620284813338) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490133))) (node (node (node (lf 204817) (lf 98961684070407) (lf 204817) (lf 204817)) (node (lf 783718705347707014) (lf 1130491476795719692) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564335817) (lf 1044949472155140108) (lf 14564335817) (lf 14564335817)) (node (lf 7584210991) (lf 7674674287159932289060) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473615) (lf 126454441230390) (lf 3288473615) (lf 3288473615)) (node (lf 34637770711055) (lf 1022439171270885398) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192777) (lf 6493974571253223391252) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007675) (lf 1044957171152568368) (lf 1007675) (lf 1007675))) (node (node (lf 5972959257) (lf 6862999539014284247086) (lf 5972959257) (lf 5972959257)) (node (lf 101716973625493) (lf 1022425978875985968) (lf 101716973625493) (lf 101716973625493)) (node (lf 52233044189211) (lf 7674593214670058078230) (lf 52233044189211) (lf 52233044189211)) (lf 3359023)) (node (node (lf 87421577519247) (lf 14362001462) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 1130525566756962392) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076771388835266596) (lf 7010510433512864399392) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375457))) (node (node (node (lf 1646737) (lf 112159246516300) (lf 1646737) (lf 1646737)) (node (lf 11879653541) (lf 127558583681036) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 7010456380421731205134) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 8191327236412815376420) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252850316) (lf 14362591318) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7010555477762724118670) (lf 127558583795738) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569875) (lf 7010555462912068419604) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 8191345261806441168952) (lf 3383707) (lf 3383707))) (node (node (lf 1270064576834265106) (lf 95665968021550) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 93696104730988573316399126) (lf 1022438074040942648) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029609626) (lf 8191201127926667378710) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309881)) (node (node (lf 158331889188880) (lf 1026922978078392378) (lf 158331889188880) (lf 158331889188880)) (node (lf 1515681) (lf 5903633720499123699724) (lf 1515681) (lf 1515681)) (node (lf 9076870068535266394278) (lf 1044931881311010848) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457387))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 1297089471455625232) (lf 13690896460) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97322144410151951708749891) (lf 8117243009348296425484) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15638257865) (lf 8117396142730743578656) (lf 15638257865) (lf 15638257865))) (node (node (lf 1138699) (lf 688133) (lf 1138699) (lf 1138699)) (node (lf 15637881001) (lf 1022407284896333838) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 6789122473134578204686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056437) (lf 8117360117232259432486) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 119857371660378) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 1022420480244023328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 7674674278363839266836) (lf 51132995510293) (lf 51132995510293)) (node (lf 3293449) (lf 1044939579771568188) (lf 3293449) (lf 3293449))) (node (node (lf 14698143899) (lf 119858445107246) (lf 14698143899) (lf 14698143899)) (node (lf 1405154423310975000) (lf 1022424880169648188) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332555817037) (lf 1044939577221431318) (lf 53332555817037) (lf 53332555817037)) (lf 3506491))) (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 14362083414) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 8117306059743079727116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941731) (lf 1044939577892519968) (lf 1941731) (lf 1941731))) (node (node (lf 42334217707533) (lf 917509) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 1022413882368851988) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 7674638246268285353998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564533) (lf 8191327237512327004198) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268876947) (lf 98967589650476) (lf 10268876947) (lf 10268876947)) (node (lf 797232803100295312) (lf 1022413883442593828) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748167) (lf 8117504222524730900500) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277077) (lf 8191291221909447508030) (lf 3277077) (lf 3277077))) (node (node (lf 10403094669) (lf 837768495193604148) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150620029098) (lf 127558584090686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690051161) (lf 7969732114849716273178) (lf 53332690051161) (lf 53332690051161)) (lf 3260743))) (node (node (node (lf 319495) (lf 94566926499884) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 15301738596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286983) (lf 7969840193544191967244) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 1044957170078826528) (lf 7584194637) (lf 7584194637))) (node (node (lf 96217938927759) (lf 11678236718) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915460010125) (lf 1022413882503069718) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966907023) (lf 8117504219226196017166) (lf 14966907023) (lf 14966907023)) (node (lf 2023609) (lf 1044942877501194288) (lf 2023609) (lf 2023609))) (node (node (lf 963857191877664902) (lf 117659287601196) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538930286613) (lf 1022425978204897318) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348809) (lf 7674566193072293806102) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277089) (lf 8191327260602071187536) (lf 3277089) (lf 3277089))) (node (node (lf 846764701211852940) (lf 126455917625396) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12685058221) (lf 1022435876628267088) (lf 12685058221) (lf 12685058221)) (node (lf 843875) (lf 6493992592248802672672) (lf 843875) (lf 843875)) (lf 3178841))) (node (node (node (lf 598057) (lf 12080685108) (lf 598057) (lf 598057)) (node (lf 1384489) (lf 1022420478901846028) (lf 1384489) (lf 1384489)) (node (lf 6107521091) (lf 1044956069225005068) (lf 6107521091) (lf 6107521091)) (node (lf 16040911023) (lf 7674692301558441803812) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 981886983952089146) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943849737030778894) (lf 1022413882771505178) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432137) (lf 7674566191972782178324) (lf 14027432137) (lf 14027432137)) (node (lf 14093884496544902529118) (lf 8191201146618365050936) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563877015) (lf 95663149203502) (lf 14563877015) (lf 14563877015)) (node (lf 9002839869819446395028) (lf 1130524464560963632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584816600607743361050) (lf 7969786155846221561878) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211569)) (node (node (lf 122608365592731) (lf 15301640246) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819308721) (lf 138004280344668) (lf 12819308721) (lf 12819308721)) (node (lf 9003074085041039229092) (lf 8191102054232423186464) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3473779) (lf 286731) (lf 286731)) (node (lf 10805829785) (lf 125358016593996) (lf 10805829785) (lf 10805829785)) (node (lf 14161600707) (lf 6493974566855176880140) (lf 14161600707) (lf 14161600707)) (node (lf 1049465172316979368) (lf 7231970441589584003104) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2885902347) (lf 14362001415) (lf 2885902347) (lf 2885902347)) (node (lf 3959791659) (lf 1130504671069667342) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 7969714093854136991758) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056439) (lf 8117396146029278461990) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 125354929799268) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 1022431475360464928) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726246480931749908) (lf 7010609506107596963860) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3244301) (lf 8117504244514963456060) (lf 3244301) (lf 3244301))) (node (node (lf 14698111115) (lf 125356003328046) (lf 14698111115) (lf 14698111115)) (node (lf 1515689) (lf 1022435875286089788) (lf 1515689) (lf 1515689)) (node (lf 14832845004) (lf 1044943975268007958) (lf 14832845004) (lf 14832845004)) (lf 3162431))) (node (node (node (lf 7158066364012550996100) (lf 1294341) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905424130211) (lf 14362329174) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027664485213765386246) (lf 7305658327697637818380) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1958115) (lf 1044942876427452448) (lf 1958115) (lf 1958115))) (node (node (lf 9887797121270128132100) (lf 1089662) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538124849165) (lf 1022424877485293588) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966989003) (lf 1044931880103051278) (lf 14966989003) (lf 14966989003)) (node (lf 16443547829) (lf 7674674293757002055728) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 11543167020) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 1022424878559035428) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881943) (lf 8191327227616722354196) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211543) (lf 8191345265104976052286) (lf 3211543) (lf 3211543))) (node (node (lf 14832328845) (lf 8043744285419708792884) (lf 14832328845) (lf 14832328845)) (node (lf 9224227823600260169882) (lf 1022435875822960708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018337) (lf 8117396139432208695322) (lf 53332690018337) (lf 53332690018337)) (lf 3490125))) (node (node (node (lf 1368199) (lf 11677319173) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 1032304) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512069) (lf 7969849200743446724620) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 7010555471708161441828) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671480971) (lf 981883685417205812) (lf 10671480971) (lf 10671480971)) (node (lf 8707709976289488486540) (lf 1022424877619511318) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 999913480043151502) (lf 1044956069359222798) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1908953) (lf 7969930285327948841008) (lf 1908953) (lf 1908953))) (node (node (lf 2214797335) (lf 11543511084) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 1022439172344627238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691760790363645214744) (lf 1044923084546768918) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227941) (lf 8191345279398627213400) (lf 3227941) (lf 3227941))) (node (node (lf 990895282450497676) (lf 102261024309302) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 69823216705583) (lf 1022439175163199568) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 7674584212968361459744) (lf 1859779) (lf 1859779)) (lf 3359067))) (node (node (node (lf 1384583) (lf 1089590) (lf 1384583) (lf 1384583)) (node (lf 3288670245) (lf 1022431474018287628) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 5903633721598635327502) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510795824) (lf 7969849213937586257956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715087) (lf 112160790020172) (lf 10805715087) (lf 10805715087)) (node (lf 131403519221927) (lf 1022424877887946778) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 1044923084412551188) (lf 5839167571) (lf 5839167571)) (node (lf 115457101795695841518534718) (lf 7969876246530466807864) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14563942553) (lf 95665967775790) (lf 14563942553) (lf 14563942553)) (node (lf 34638441930791) (lf 1022420481854636088) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350171) (lf 6936804516513626652694) (lf 122610379350171) (lf 122610379350171)) (lf 3375413)) (node (node (lf 7010483411371519295630) (lf 112162668904506) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685090993) (lf 6493893502061884063756) (lf 12685090993) (lf 12685090993)) (node (lf 1892455) (lf 7010555469509138186272) (lf 1892455) (lf 1892455)) (lf 3506533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 14362001492) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 7305631306099873546252) (lf 55531042086981) (lf 55531042086981)) (node (lf 909411) (lf 8117414157129253093408) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 125353386082400) (lf 11476770955) (lf 11476770955)) (node (lf 12550774955) (lf 1022431474152505358) (lf 12550774955) (lf 12550774955)) (node (lf 130306960662733) (lf 7674584203072756809742) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056419) (lf 7674701309857208188966) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 1294462) (lf 14161240211) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 1022438072430329888) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65427317923927) (lf 8117414150532183326740) (lf 65427317923927) (lf 65427317923927)) (node (lf 3162383) (lf 1044953873422942268) (lf 3162383) (lf 3162383))) (node (node (lf 120409073901723) (lf 11677859886) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064487963) (lf 1022424880303865918) (lf 33539064487963) (lf 33539064487963)) (node (lf 69825498701911) (lf 8117540252421261557782) (lf 69825498701911) (lf 69825498701911)) (lf 3490115))) (node (node (node (lf 565253) (lf 810742499852582956) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 14630649946) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430036163) (lf 7674638245168773726220) (lf 14430036163) (lf 14430036163)) (node (lf 1859787) (lf 8117504229121800667168) (lf 1859787) (lf 1859787))) (node (node (lf 11611021453) (lf 981879287370694700) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 1022438071625023508) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027382927) (lf 7674692289463813898254) (lf 14027382927) (lf 14027382927)) (node (lf 7986798679) (lf 7969840213335401267248) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546404981246148614) (lf 7896044227642150830124) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 1022438072698765348) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 7674539171474529533974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326231) (lf 8117504248913009967172) (lf 3326231) (lf 3326231))) (node (node (lf 14832378005) (lf 981883681256456244) (lf 14832378005) (lf 14832378005)) (node (lf 12685107381) (lf 127558584139844) (lf 12685107381) (lf 12685107381)) (node (lf 53332555735073) (lf 8117459189826991996954) (lf 53332555735073) (lf 53332555735073)) (lf 3375445))) (node (node (node (lf 204807) (lf 95666438127662) (lf 204807) (lf 204807)) (node (lf 127004935774371) (lf 1022399588180606988) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027399365) (lf 8117459182130410602508) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 1044931881579446308) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 102265185058870) (lf 1187857) (lf 1187857)) (node (lf 34637904994343) (lf 1022435872735952918) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071978770662473870) (lf 8191029990041315360788) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1108019664322756792) (lf 8191327243009885143088) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3825410069) (lf 1035922480751755308) (lf 3825410069) (lf 3825410069)) (node (lf 103915996995733) (lf 1022421580829409328) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384921) (lf 8191093041535610290198) (lf 14564384921) (lf 14564384921)) (lf 3260711)) (node (node (lf 88521357582479) (lf 688182) (lf 88521357582479) (lf 88521357582479)) (node (lf 1432213954964668462) (lf 1022438076188426328) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 13134604257418382426180) (lf 1044925284241145888) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3490139))) (node (node (node (lf 1384581) (lf 12482723847) (lf 1384581) (lf 1384581)) (node (lf 11879653543) (lf 1130524462145044492) (lf 11879653543) (lf 11879653543)) (node (lf 1663115) (lf 8191029986742780477454) (lf 1663115) (lf 1663115)) (node (lf 958547) (lf 8117504231320823922724) (lf 958547) (lf 958547))) (node (node (lf 14026940557) (lf 1294420) (lf 14026940557) (lf 14026940557)) (node (lf 96218744414351) (lf 1022438072027676698) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 8117306064141126238228) (lf 14430134467) (lf 14430134467)) (node (lf 3416479) (lf 8191291218610912624696) (lf 3416479) (lf 3416479))) (node (node (lf 50031738707979) (lf 837765196658720814) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638307581975) (lf 1022431476971077688) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 7010609507207108591638) (lf 122610245001371) (lf 122610245001371)) (lf 3211577)) (node (node (lf 8191210140627843072142) (lf 12483035194) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548449) (lf 6051198665889813790732) (lf 1548449) (lf 1548449)) (node (lf 131407277777063) (lf 7969786161343779700768) (lf 131407277777063) (lf 131407277777063)) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 15435874388) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 8191075021639542636556) (lf 125907840311491) (lf 125907840311491)) (node (lf 1007691) (lf 7674701306558673305632) (lf 1007691) (lf 1007691))) (node (node (lf 13624270987) (lf 15301910628) (lf 13624270987) (lf 13624270987)) (node (lf 11745452171) (lf 127558583697422) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 7674593210272011567118) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 1044939578295173158) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 783720901618548780) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879702697) (lf 127558583844896) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 8191210134026410508308) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 8117450202418946539582) (lf 3293455) (lf 3293455))) (node (node (lf 10805797013) (lf 7527109350565335220276) (lf 10805797013) (lf 10805797013)) (node (lf 94905178115550791936065562) (lf 1022435875420307518) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245099679) (lf 1044957169407737878) (lf 122610245099679) (lf 122610245099679)) (lf 3342661))) (node (node (node (lf 1613957) (lf 94564442800135) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 917600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 1044931879968833548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 8191327234213792120864) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 95668115259438) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 127558583746580) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966939847) (lf 8117423154432903200782) (lf 14966939847) (lf 14966939847)) (node (lf 2023639) (lf 7969849220534656024624) (lf 2023639) (lf 2023639))) (node (node (lf 118208171532435) (lf 112161729380396) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 1022418281623388198) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 6125039690877872898070) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277083) (lf 8191345268403510935620) (lf 3277083) (lf 3277083))) (node (node (lf 12684796045) (lf 12080382004) (lf 12684796045) (lf 12684796045)) (node (lf 12685107373) (lf 1130524466037358662) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600452128) (lf 8191327230915257237530) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3408215))) (node (node (node (lf 335889) (lf 98965106884660) (lf 335889) (lf 335889)) (node (lf 8486285992611741450374) (lf 1022407284762116108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 8117540246923703418892) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 7969822192339821985828) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 10604118070) (lf 5435957263) (lf 5435957263)) (node (lf 91276186993368266130636814) (lf 1130525562327777302) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192721) (lf 6789122476433113088020) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056411) (lf 7010609525898806263864) (lf 2056411) (lf 2056411))) (node (node (lf 5973155865) (lf 7896017207143898185774) (lf 5973155865) (lf 5973155865)) (node (lf 134702591025301) (lf 1022431476434206768) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398212635) (lf 8117315072439892623382) (lf 51133398212635) (lf 51133398212635)) (lf 3440943)) (node (node (lf 105014032031895) (lf 117656200593462) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911243935) (lf 127558584303704) (lf 105015911243935) (lf 105015911243935)) (node (lf 130307766132933) (lf 7305658338692754096160) (lf 130307766132933) (lf 130307766132933)) (lf 3408225))) (node (node (node (lf 1384601) (lf 13691297868) (lf 1384601) (lf 1384601)) (node (lf 12416524453) (lf 1022398488803180558) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140421) (lf 8117261024846317568014) (lf 51132727140421) (lf 51132727140421)) (node (lf 811091) (lf 8191345250811324891172) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 117658348404822) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 1022407286104293408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 981902380672499858) (lf 8117360107336654782484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3178761) (lf 1044956072177795128) (lf 3178761) (lf 3178761))) (node (node (lf 1270064576834265098) (lf 8043744282121173909550) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1515577) (lf 1022439173552586808) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 7674701301061115166742) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359035)) (node (node (lf 1297089471455625232) (lf 126456320278586) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1450145) (lf 6493929530858903093260) (lf 1450145) (lf 1450145)) (node (lf 8781695141208057757862) (lf 6936804522011184791584) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3285391))))) (node (node (node (node (node (lf 286727) (lf 3359091) (lf 286727) (lf 286727)) (node (lf 10805829785) (lf 117661435084876) (lf 10805829785) (lf 10805829785)) (node (lf 13356277955) (lf 8191029985643268849676) (lf 13356277955) (lf 13356277955)) (node (lf 15638257833) (lf 8191183119025716002848) (lf 15638257833) (lf 15638257833))) (node (node (lf 1006739467) (lf 688135) (lf 1006739467) (lf 1006739467)) (node (lf 8560118009301034123428) (lf 1022408384407977998) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947084) (lf 6936696425724523053070) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007267) (lf 1044931881713664038) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 1294432) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1022421579755667488) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 7969822183543728963604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3326217) (lf 7969876248729490063420) (lf 3326217) (lf 3326217))) (node (node (lf 12550627475) (lf 981880384734838830) (lf 12550627475) (lf 12550627475)) (node (lf 12416622761) (lf 1022425979681292348) (lf 12416622761) (lf 12416622761)) (node (lf 51133398294605) (lf 7305793441184017317910) (lf 51133398294605) (lf 51133398294605)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 125358687682646) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 8191093036038052151308) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056429) (lf 7969876233336327274528) (lf 2056429) (lf 2056429))) (node (node (lf 9887652990688889487364) (lf 1089648) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538393350181) (lf 1022418280415428628) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 7969786151448175050766) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852433461) (lf 8191345251910836518950) (lf 7852433461) (lf 7852433461))) (node (node (lf 12147925139) (lf 810742499382820908) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 1022418281489170468) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 8191291198819703324692) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293461) (lf 1044949475510583358) (lf 3293461) (lf 3293461))) (node (node (lf 12684845205) (lf 112162266251316) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029082) (lf 138004280098878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051153) (lf 6494001596149522546714) (lf 53332690051153) (lf 53332690051153)) (lf 3342663))) (node (node (node (lf 581639) (lf 94566456066055) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 15301853284) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 8117414146134136815628) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 6936723459416915230756) (lf 7584194605) (lf 7584194605))) (node (node (lf 10671497359) (lf 95668115849262) (lf 10671497359) (lf 10671497359)) (node (lf 130303739076749) (lf 1022418280549646358) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040648847) (lf 8117540248023215046670) (lf 16040648847) (lf 16040648847)) (node (lf 2007273) (lf 7969885249331675054128) (lf 2007273) (lf 2007273))) (node (node (lf 963857191810515078) (lf 963864886713696300) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339638464533) (lf 1022431475763118118) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 7969714098252183502870) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326241) (lf 1044953874765119568) (lf 3326241) (lf 3326241))) (node (node (lf 990879889287708812) (lf 1035926878798266420) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1564735) (lf 1130522267685158992) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 6789140497428692369440) (lf 811075) (lf 811075)) (lf 3211609))) (node (node (node (lf 79791760605869320014184452) (lf 12080021511) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 2751782949) (lf 1022421578413490188) (lf 2751782949) (lf 2751782949)) (node (lf 6107521035) (lf 7231790287708884205582) (lf 6107521035) (lf 6107521035)) (node (lf 1958063) (lf 8117414159328276348964) (lf 1958063) (lf 1958063))) (node (node (lf 5436088337) (lf 102265185501242) (lf 5436088337) (lf 5436088337)) (node (lf 97318524510375) (lf 1130504671874973722) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432081) (lf 7969714097152671875092) (lf 14027432081) (lf 14027432081)) (node (lf 14093884496544902529086) (lf 7674701319752812838968) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780629) (lf 95663954509870) (lf 10805780629) (lf 10805780629)) (node (lf 9002857884217955877012) (lf 1022439173015715888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825607806998102042) (lf 8117360108436166410262) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244337)) (node (node (lf 105014031999119) (lf 15435874358) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564857) (lf 127558584352862) (lf 1564857) (lf 1564857)) (node (lf 8707908163813707907236) (lf 1044926383752790048) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375461)))) (node (node (node (node (lf 548875) (lf 3506547) (lf 548875) (lf 548875)) (node (lf 1319065) (lf 126457528238156) (lf 1319065) (lf 1319065)) (node (lf 8338874188302428700867) (lf 6789122472035066576908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 7305757417884556427296) (lf 909421) (lf 909421))) (node (node (lf 5033385995) (lf 14362402902) (lf 5033385995) (lf 5033385995)) (node (lf 3959808043) (lf 1022420479036063758) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 8117288046444081840142) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 1044936279760240678) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 15436333158) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688721) (lf 1130517866417356832) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762974726248130400518164) (lf 7231970434992514236436) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3260685) (lf 8191291220809935880252) (lf 3260685) (lf 3260685))) (node (node (lf 14698373275) (lf 1026916381008625710) (lf 14698373275) (lf 14698373275)) (node (lf 1515673) (lf 1022438074309378108) (lf 1515673) (lf 1515673)) (node (lf 1826911) (lf 8117504223624242528278) (lf 1826911) (lf 1826911)) (lf 3309887))) (node (node (node (lf 106501) (lf 1294469) (lf 106501) (lf 106501)) (node (lf 99517413499043) (lf 14630518874) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512067) (lf 7969741114352389636108) (lf 13490512067) (lf 13490512067)) (node (lf 2056431) (lf 8117459193125526880288) (lf 2056431) (lf 2056431))) (node (node (lf 9887797121270329483268) (lf 1032199) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90673421238059478307651620) (lf 1022431474555158548) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027415695) (lf 7674674275065304383502) (lf 14027415695) (lf 14027415695)) (node (lf 8523800679) (lf 8117396151526836600880) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832447000599) (lf 94566456148012) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 1022425978070679588) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 8191345242015231868948) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 1044956072580448318) (lf 3227927) (lf 3227927))) (node (node (lf 14832607387) (lf 963869282746941492) (lf 14832607387) (lf 14832607387)) (node (lf 1548349) (lf 1022438074846249028) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 7969840201240773361690) (lf 53332689952801) (lf 53332689952801)) (lf 3244369))) (node (node (node (lf 1630343) (lf 11678031918) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 15571116155) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 8117423153333391573004) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 7969786163542802956324) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222795) (lf 98966650486836) (lf 11745222795) (lf 11745222795)) (node (lf 8707709974640019669132) (lf 1022425977131155478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074081079438) (lf 5903633724897170210836) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1908921) (lf 8117504237917893689392) (lf 1908921) (lf 1908921))) (node (node (lf 3825410071) (lf 125355869110316) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025196665124454420) (lf 127558583894054) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691792317210438467608) (lf 6936714444521079078934) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260709) (lf 1044956074325278808) (lf 3260709) (lf 3260709))) (node (node (lf 990895282853150860) (lf 102262098051126) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 69823216672815) (lf 1130525566220091472) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 7969732118148251156512) (lf 1859747) (lf 1859747)) (lf 3391835))) (node (node (node (lf 1646727) (lf 9060728886) (lf 1646727) (lf 1646727)) (node (lf 3825541157) (lf 1130517865075179532) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 7305586271203111387150) (lf 13758980235) (lf 13758980235)) (node (lf 1657386792661942320) (lf 8117423166527531106340) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11879456911) (lf 13691502668) (lf 11879456911) (lf 11879456911)) (node (lf 105015240155279) (lf 1022431474957811738) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 7010501419716539875348) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 8117450199120411656248) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576596) (lf 837765193840148526) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638441930775) (lf 1022421581366280248) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733439179) (lf 7674674279463350894614) (lf 121510733439179) (lf 121510733439179)) (lf 3424565)) (node (node (lf 8191075032088930599054) (lf 12482936890) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548473) (lf 7674485122781442850828) (lf 1548473) (lf 1548473)) (node (lf 13208400242012121219142) (lf 7231916398394055458848) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408231)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 14630469716) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 7674566187574735667212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909387) (lf 8191201133424225517600) (lf 909387) (lf 909387))) (node (node (lf 13624254603) (lf 1089632) (lf 13624254603) (lf 13624254603)) (node (lf 11611234443) (lf 1022435872199081998) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 7969732108252646506510) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056403) (lf 7969849215037097885734) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 783720896786710572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 1130524463487221792) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 7674701299961603538964) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 8191345264005464424508) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 11677974574) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576115739) (lf 1130512370872401982) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364451415) (lf 8191327228716233981974) (lf 69825364451415) (lf 69825364451415)) (lf 3195205))) (node (node (node (lf 1155205) (lf 810742494416699399) (lf 1155205) (lf 1155205)) (node (lf 125905692598437) (lf 14630764634) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777987) (lf 7969786150348663422988) (lf 15503777987) (lf 15503777987)) (node (lf 1859755) (lf 8191291205416773091360) (lf 1859755) (lf 1859755))) (node (node (lf 13758505101) (lf 11544018988) (lf 13758505101) (lf 13758505101)) (node (lf 97318390292621) (lf 1130524462681915412) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845521) (lf 7969840194643703595022) (lf 16040845521) (lf 16040845521)) (node (lf 7986798647) (lf 8117414165925346115632) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044238889312262) (lf 837764096207568940) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12550824099) (lf 1022439172210409508) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 8117261029244364079126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162395) (lf 1044949475913236548) (lf 3162395) (lf 3162395))) (node (node (lf 12684894349) (lf 119858847760436) (lf 12684894349) (lf 12684894349)) (node (lf 12685107373) (lf 1022431477910601798) (lf 12685107373) (lf 12685107373)) (node (lf 53332287299617) (lf 8117504225823265783834) (lf 53332287299617) (lf 53332287299617)) (lf 3424597))) (node (node (node (lf 335879) (lf 95666572345390) (lf 335879) (lf 335879)) (node (lf 127005338443943) (lf 1022401787203895308) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 7969930265536739541004) (lf 14564270277) (lf 14564270277)) (node (lf 7584211047) (lf 6936804524210208047140) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 112160789856310) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 1022438071759241238) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 1044917586854330388) (lf 1712209) (lf 1712209)) (node (lf 1040507) (lf 8191345257408394657840) (lf 1040507) (lf 1040507))) (node (node (lf 5972893717) (lf 11543642156) (lf 5972893717) (lf 5972893717)) (node (lf 99517816152213) (lf 1130507971886301232) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311374549144) (lf 6936723451720333836310) (lf 119311374549144) (lf 119311374549144)) (lf 3440941)) (node (node (lf 105014166282391) (lf 8456405046) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325103) (lf 1130524467245318232) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418382426148) (lf 6494001599448057430048) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162463))) (node (node (node (lf 1253521) (lf 963882479503720524) (lf 1253521) (lf 1253521)) (node (lf 12416524455) (lf 1022439170599796748) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 6125012664882062114830) (lf 14698504387) (lf 14698504387)) (node (lf 958515) (lf 1044949473765752868) (lf 958515) (lf 958515))) (node (node (lf 14027071633) (lf 981902377114878038) (lf 14027071633) (lf 14027071633)) (node (lf 105015105904783) (lf 1022439171539320858) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 6936723450620822208532) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 8117540271112959230008) (lf 3514795) (lf 3514795))) (node (node (lf 1270046982567772170) (lf 112161863598126) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 93696104730989123407855654) (lf 1130517868027969592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 7969840199041750106134) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227961)) (node (node (lf 8191210140077751713934) (lf 102263037886522) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416589985) (lf 7231790286609372577804) (lf 12416589985) (lf 12416589985)) (node (lf 128108608413863) (lf 8117360113933724549152) (lf 128108608413863) (lf 128108608413863)) (lf 3359083)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 917588) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 1044923083875680268) (lf 125907840344261) (lf 125907840344261)) (node (lf 614443) (lf 7969849211738563002400) (lf 614443) (lf 614443))) (node (node (lf 11476885643) (lf 15436144742) (lf 11476885643) (lf 11476885643)) (node (lf 12550758563) (lf 1022405086275698708) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 7969741115451901263886) (lf 130306960629901) (lf 130306960629901)) (node (lf 1728691) (lf 7969930279830390702118) (lf 1728691) (lf 1728691))) (node (node (lf 10182981044251920580612) (lf 7527082324569524437036) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879702673) (lf 138004279853088) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151174) (lf 1044939577087213588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178773) (lf 8117459209618201296958) (lf 3178773) (lf 3178773))) (node (node (lf 10805797005) (lf 837768492375031860) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124557991190806554) (lf 1022438074443595838) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967070879) (lf 7674566195271317061658) (lf 14967070879) (lf 14967070879)) (lf 3162439))) (node (node (node (lf 1105927) (lf 1035922479140667399) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 1032288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 7969822179145682452492) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 1044953871543894048) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1215980696489771014) (lf 837765198806204462) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 130304007577765) (lf 138004279754772) (lf 130304007577765) (lf 130304007577765)) (node (lf 13624729743) (lf 8117450176030667472910) (lf 13624729743) (lf 13624729743)) (node (lf 16577781975) (lf 8117423173124600873008) (lf 16577781975) (lf 16577781975))) (node (node (lf 711652314142883974) (lf 963864884029325356) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538930286643) (lf 1022420480646676518) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 6493974572352735019030) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178785) (lf 1044956072983101508) (lf 3178785) (lf 3178785))) (node (node (lf 14832279693) (lf 98964503003188) (lf 14832279693) (lf 14832279693)) (node (lf 12685058221) (lf 1022439174492110918) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738332016672) (lf 8191345245313766752282) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3424599))) (node (node (node (lf 598033) (lf 98962489376775) (lf 598033) (lf 598033)) (node (lf 1035920284480454790) (lf 1022408384273760268) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638143177) (lf 8191327223218675843084) (lf 15638143177) (lf 15638143177)) (node (lf 7449927727) (lf 8117396144929766834212) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731789) (lf 1294390) (lf 2214731789) (lf 2214731789)) (node (lf 91277957943850287122169894) (lf 127558583762966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632368042000) (lf 6936696429023057936404) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056379) (lf 7674692312553558081592) (lf 2056379) (lf 2056379))) (node (node (lf 10268893333) (lf 98967723868206) (lf 10268893333) (lf 10268893333)) (node (lf 6936804533563976614036) (lf 1130517867491098672) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825608357357961290) (lf 8191102048734865047574) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3457327)) (node (node (lf 122606218076311) (lf 14630469686) (lf 122606218076311) (lf 122606218076311)) (node (lf 105015844126878) (lf 1022439175968505948) (lf 105015844126878) (lf 105015844126878)) (node (lf 130307766132901) (lf 7674593220167616217120) (lf 130307766132901) (lf 130307766132901)) (lf 3440993))) (node (node (node (lf 1646745) (lf 13691314252) (lf 1646745) (lf 1646745)) (node (lf 15637749925) (lf 1022399588314824718) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 6051252710184853962766) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 1044956070835617828) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 119857371414618) (lf 1543675923) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 1022408385615937568) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076869) (lf 6936804515414115024916) (lf 51133264076869) (lf 51133264076869)) (node (lf 3211529) (lf 7969849227131725791292) (lf 3211529) (lf 3211529))) (node (node (lf 10671579283) (lf 963865985285799982) (lf 10671579283) (lf 10671579283)) (node (lf 31339772813337) (lf 1130525564609478712) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956382669815962) (lf 7969849206241004863510) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391803)) (node (node (lf 158336117121048) (lf 12483166266) (lf 158336117121048) (lf 158336117121048)) (node (lf 855787295642878112) (lf 7305586270103599759372) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9076843046387410583718) (lf 7010591498306157215776) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p27060 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x108a210c03d0841109e01e8426884b00f42124429807a10a21d2c6df07490e9e36f83a687531b7c1d443ab8dbe0eaa2f3c5c90bcd17ae2e485ea803f00ec00f501d8dba40727adc04d1eb51bbe3778014813b034c04d809d0c7d424621e85cd081a1a82847c6a1022e422a846c4f509ee00b2845c637211541860ab803520c1422e31a80a31fe5422601084fca10f073c0e480930175421632e85f0a107192c11382aea103241c83fc593120541f636c86d7146d41ee35786b1145141e623a80cd014541de2288457081d41b62aa8536803f01b400f82408f270e241af47878f0e1e4c8365075903a1f9a7e6c5c50cbe1adc12785f09caf05547e64e478eba0b7a6a7ce571a9e0dcc7234759900a1d627b0c28f1ec141ce2cb86e4a0c3140c830507186761a82837c6db051e0f241cc506d90524002835c75f0f051d6e40f875aa0d3099c5a7505d80ce417405747cd8f9a207c3ed85b88fd720143f547158082205c38a80be84071d1410145ef8cba17ba380c8130e02019a3a3c7b303fa1e443a347af8f5e019a81cc067207208a2833c5290a5e07d2832c7c50e57205c39548099036202434047038e06019a831c1fd208b411439750618aa2047c82fc7c70e43206439045518892154282ed0410dfd416e3a182048e3b1dac3ec871ca0b303fc0995057a0ae41645058587143141662c185851409415e5178a090b12285a82ac165027d414e51f8a2f0b2e28927e2c1fb0e173f143855051879e25ca81ec9d1207a27aa827c6af0d6e27aa826c32b065e26623b8c8150ee1412e352880b902a202c34047c990261f22824c8170e29411e0fe87c9208b204c3a15043879227aa3e0c6b50a3e1f042f7504190321c2a81fc3cb207b0f344b5503b8e16206439650398e961bfa381c703023e1ff439247af8e02204c3d7503780920c123a6c8130e9940d60788082a06709b41145031a03a15f431f84fb09f20a5c817c29300593dee0c18f7aa05b0ce419b8ff6a0571b6c1e587e28f7f20543df502981f2020a813c7930f0d1fce40287f29fb71b6c1e58fdaa04b13c42c8855ea0470ee40c79012a0430ee4809501f8d5e1974372501d8c6a1a6c2be501b88e618fa7acc45901053d5636f8f5507563d6419b83391ff51cde40b8736a0331d142fac5f500cd3d5636f863d053e0a847aa50178e861dde40987768ef71f643bd501589e214823fdc6590dc918863fd86209ff31b7c34f833706723fe42bf50138dbe0a6c1eb83a8a0230344268500d8ca24032807c295077a403605c82cca017207c3e646eb8dae1baa3f1c6b30dd11bde37b87e29f97019c7e58384a01304340a350078cb21acc37250058a86148229ec30707fd14de29e86910a6d1b9e33086d70d660f3c373500388ea11c401650018dae1abc32e86e68be717142f94fff8b96198c21d86bf0c013ff613c82730bc93d6e2e585cf04b91fde7ad86e48df71bec3fb86208fab1bdc3ea47cf90361f3a7fdc4791ff311dc0164ff788de11ac0164ff58dca1bd637a87ce8fe31fc44114ff38b9a173c0164ff189e616742bf47ab900a1eaa7f7c81d0ffd3fb63238fe10cd61d6c40f87fe9fd719447d54fe989de161c2af4fe78cb23f9636b86e69fc7193431f4761843e098a37cc6f90ec11d763ae87f1902a1fc27f0c28b06160b7a3fcc7f90c411f063f988050f813f563768fd505bd3f7e1e182ca9fbb02e41674fdb865e0e627ecc28f065e0e7a3d4c4ed0a3d1b9636b86e4890f157c24387cd103e1ea23afc8050ebd3f5e36b828f079a0b943768fd58ebe20144124fd384b6199412f4fd1820a04aa7e7c04d04b619947ca4fcd8706019c7e5c7790beb1ff438142ed809a17d4176825c86d300ec139821704810d7e1af868b06d13f260a98101023a07fc7e3c7211f8b20643a0417d89e615e20bdc17d001605ea7e1c0df03f5042608581090d413f0619883a49f7f1a4c34f85348a57148c29586a09f7b37ec1388e089f7704542b984fc9f7300e40b480829f6f17dc2298f9e9f6b085c11f4fb384ea09cc1654fb19c5a111c71c43a38c9a1832179c2f307463ebe10e82a2897b12f47d6843d0962101c2504fad889a113c2504fab8dbe0a5431f4fa98cc63e9e234863e9f4b379c1338dd49f3f01347cf4fa3834a06ac66f4fa180f601e40348f9f84be00ac21e4f9d809e114c0414f9b836206dc1b34f9987ce0fe46f6474b90321d2a7cac2731f293e5e00680010452192c1154f95809a085c12f4f93809a09d41304f91801e000c0008067085a1bf43cfc8170f3d3e3e1c6838f01053e3622e80829f170f647be4f8980ee155a7c3c4ed0a86147a7c2c66709a91df640f877c9f071b5c19786b3073e3d8c3734f819ed616e237ac6f510413d4e7a9857e9eff10d40164f7d8dbe3dee14a83b707513de6068830087371b5c1e68661051e1bac7b1839a9ebf170c352864b1ebd3dd636e858b1ee93dde3e684ef082a1bec3da85069eeb06142cf84730af5178e2e485e29ee71cbc40987189ee31b74236857c9edf03440f94f6d87120d8a7b5c81d0fb53da620e802c9ecf1b74279859b08e615da7b2c6dd09e6166c239857e9ec720843bfc81b0efd3d8619583989ebf089c2ed4f5d8dbe0ee41d24f5b8c4220843fcc81b0ff1207640f881c9eb315f434f83aa9eaf16242834f558afa3d4e27c84fb0059) (q (ReplayFast.packedGroup 6 0x45328abc6a122ab086c120475184e6096a031c06300be019411487510e4e1c448a9c11d0016029a8a8c7510e21453e080811ea29b204c8a5c72d22931c8408f51478ea21c9a8a2c4071f76180c2124717810e1c5a88ac11d222a04ca8a0c08701811c5e05f91410e2d450e081817902661cbc39d5141a08202a289fc089014e05e439b8708a24711cc2cf857e9eff42348918535027a3dfa89ec27b048144ee13e823e9eb300f47ac5139812202ea89bc4f30a7125f62c9897ca26b13c42768a16a2673c4c78585af1c2544c65c885ab171544be06d80d91be544b604580bea257039c06e8c82a25300c401a803319e1449e2258bd0a24b37dc76985b71d9d448e8468538a2431abc80087f10bdd447e14782e09f7711347dd511d842a08a288dc2bd047d3dae7b585bca23313b42855117823a4456390872ca227198437651118dee16ea2edc6490bb5443e3878724881b103427e510d88c61222885c10d0281442633c86170abd3d863308f60a20f198c35f843b0bf1441611386a50bad440e30f839ea1931b1c2fc43b7876e4322880c291060143fe148863ea1fb037c057434d844e0d3287dc4ef0ac1176e20a85da87770eec19850f98ece43de3bb8384a1eb1afc3504fc18cc63f02879c6ad0bc542c635490b0a1e3186c2af50ef812200b2876c6bb0c0126463308990a1c70f5c87150eb82be04fa874c23b0bc9439e3f88fcc86630cc41d350e585420ea2871c29b0769438605c865105220c6c16650df81ce406680c81faa1bb1c0438c500589da40127b6c6ab1ed9436e31e82cca1b305940a250d784ee098286ac07709d1434e1988362a13b0ef484e50d18e421bf2867c64f0bd5433623690bea1971ac42a186e91ed616ea864c29507491ebe236858b0af913863d784e0a18f0a541da50c5845e0b2a858c6bb21613f0621d84ca876b0ed47e050c388161082860c3d7213142fe32880b9094d42f6353880aa1770be430050b9903a157c30b86e4a163180c2ff4ffd8faa15822ffc5f90bfe188c3328ffd2162096a85bc6650bf142d610d823ca167063c1dc8f54a163085c2f250af8c92150c35184ed0b1242b620a8507090a1eae3d587b8a15709e412d50a98f9e157a853c4170f22019a852c09d099d428e326841f0bc5428604c80d2a13f058c09f509d852a0eaa84dc30106060a6412f476b8ed61bfa84cc29b07493f5e3248fd69fc3161c7f08802a12f20843e78802a12b09ac40b4f57882a150c27686a31ead424e39586f2a10b0c7c18e8082a0bb16142318810a063161481850598baa40ce28387bb0fd940c6231855ea04b09ec1224fed850618327f4c3230642020a7f0c5070f3a1f427eec10d027d3f6637f876b06313f5e20a85d49fab0a3c1cf451f8f7e147a266c63109993eee203843c9f471f542af480388c6200a7ccc02f20b93e0e36e90309ec31b5c7ea44878db2121a04ec04901391f062e287c09ea70c2c7f6481f8dba3d4a40dc6611fad12f602784bc90330f2c7c148178b8a421240ac6db1ec1204e02190588bdf17142f748118db24092407c0332065203632d8fe0900f19447ee480587923f623f1c6d70fc5200e36c8fe88ffb067c7d147e98a463eea3f2c3fb1f3117562e185d4823b00c408e422b806608aa114c0330451106601a8418882f00d420b40ab805e02aa056c02f0159029e01780a6815300bc05440af805e02ba09ac043026904ce0218132826f010c09b4131808604c2090c0310241030602080c0817f010405f40c38082030a128c04504a1048e0188122823f00c408f442d808e10b2374c6d70dd117c62e285f08fb3206c3f44705903e1c12378c7fd0de11e6e3fe879a8eab1ff43aa474f8ffa1d3a387c7fd0e1d1da63fe87688e371ff438d47b18ffa1ec23d2c7fd0f491e6640987988ea7204c3a9472f90261cba391c8130e451e8e40987a2880b1f9420247c38fca1f0a3ddc7e50f751eb63f287ac8c43201431047b7900a200a3b7c8150edd1e7640a87b68f231e443ce47b38f221eca3d3c7910f4d1e3e3ec878e8ed71f643b547518fb21d423cbc8190f2d1ce640c87388ddf205c37747d7902e1f5a3c6c8170f191a0640886808f2b203c3404707901a1a02382c8070d0110163ca840480cf1c1c03346ff8e0a019a37ec6ff00cd1bce37e8066802b1bcc00a46f18de200521ccc6db07310e7e36d839e873b1b6c1ce46ed8dae1bb22b1c6d90ac5159e36c85668abf1b642af45618db215822b2c6d90ac9175e2e185d68bb3170c2ec45db8b86176a83bc5cd20ed41560259054a01f19448074f7b8dbe3dea3b0c04d0ec10bb613a82ec9f9f09cc7e74fd3809a3f4a7fec5c91ff93f4601c8fd0a013012c8044ff18dba3fc20bec6dd02f93f0636f8fc09f6b09cc7da42f3813e0bca7dbc2791f6d096e026825a84bb013412e425f809a097a131c04d04c510f6027843c84c30134130423f807608fa2bdc6dd0af515e636e8578875b1b7c1d6457f8dba15fa2bbc6dd0aed15f636e857c8447173c111440f8b9a103a300c5cb0c01050602581408287012c0a141478096051a0a2c04b0289034e02480d2817700dc05d412b807204aa09fc04b027d17962e485e48bd317242f445ff8b9617fa2fec5cb0bf917ee2e585fa8bf3172c2fc423d807608f2122c03b0489090601d8240848700ec1214423807a) (ReplayFast.packedGroup 6 0x1f1e39887a5085915362a691490f8d4afe1f38eb2a57b128482b52bb880610b295cc45908494ade229843ca56b08f48ee8240a43348640fd52a1a5420472959c407089a1082958c4570aad4abe071847f01514ab604480a8a53b054c94e52ab888610b2831c14d20c604ca954c285010549463bd8732a297052c8a592508e2f035c38b510b8c5213520e8c1d122154a9e04392a581ae02fa951c1fb202e0e0a950c7210e8207ea94fc74104094a7607f926ea537100c28e842ca53309fc7ce529780320074041401b84360cea00bc0170036020a94ac44309bd454e8209152a52745e4091529180864062211c40908454a3e0238403214d0d7622e84e886a304ac1a8835d0d414a367dd914f8cc617ea04bc153229d025604a80970c7d4a2e22d81650a5a155a8aec45922b9474e13991d2a5131d0c0fd470380621c0a943c495250544e624c9138a50b12bc25d863ea507116c27447a18882100c21684170f2e1e82263c4cd08d2132c8b584bf8cce490a178c4bf098e18fa174c2e905e218fa940c1df2215454628c8132a23b03d42458097017502b60569151223949fe08083470239493e135924ea4fb1dec1c0527b884a00a409552798056009c212807f0255417e0a6810320c604c22a5c1570a02047c82f854aa4ef043482a527584de0dbc1c04f8980f63e22939c4730af9097612e802301a508ae1338215045549c60a59158a4df07f47e3811e9f1b03e47c6526d81160302935c51915bd1f662eb87d90fdd49a653685b714e1499e5ce85b71731499604c8ff295e72bcc2db8aeea4b718dc92d5263809604347f98181027d49865ba85b716f1497e5508b2716da0d2c553525d81b22a5292dc2cf24760b3292cca9f02ae2c4292bc47f01c602ba92ac34502aa0472929c14b24a303fc098524f86da0e02926cbb5088e2f42834d0691671492e0088228a4930d2c88e524782b6054c5594fb39f66097a922c0eb248702440695241807600dc167523f81be48f604480a6a47717242e7913ca47303a406d8a94954348e45548343154148e61a2834716512a8e59f8345154548de5c485b7171940e610a9038a46b11fc7cc523381be039c53651538e42454a918c49b084d48be1ad91eea45b2f442db8bdc950f01140208a86a4572da41348b4ea45301145a7520188a24802913cbcd16222c642d58b0c979b489c5e285ad1799489e2db85af17b1489655985b7155d488e0809060a44347fc3a0521f9556140c5ca521d81be0224053921b8e1607f290cd1730e7d47be2e485cf23dd1db63be876ca42f2dd45b8847f14c548560a68132a427011c0218acea4231a3c34d853b096214e2907c0c709a147ee9068b1523f62c42906d20d0b6e16d45ea520d979216cc5e2520b8c3e1592904c5c90b9e09fc12050598c92105482c52079612140c58852058b2213c42b052038b92173421252018b961734294843ca3ff410405351fd891e115421151fb8b622c328f4c03923d147e659c8abd068e2e028fbc455084947d622a80f5092613a240ac5c90b9601bc036860c8f0f0f343c38814a3e7097c17e516f81ea45ba3b5c76b062947c61b482fca3df09f412051ed96062bf41a38a9ea3d72efc5ec851915b547a608380931fe5479e03f807d0c1947960c68189005943a635690e8a3c7188c3158300a3c3087c19d51df86d2474c8eec64f0bc5476e2038424a3b311cc26851d784ee097a8eac10502be050a7e8c15f1fa1474e10b823c9d030b6c74051d184820da413f85faa39f0cdc14f83a4a157180485585f8a39b17ac13f85e2a397193420e85eaa3931944167419983324392864c6bb21921a82734cc491cd20aa475c51c78d8a1b2c3504f55831e162c7aa51c581da42828e1c04b009207da8e0c1951ff206548df83ac9ff31a7c7fc51bf8c7a0a7c150881e890b105424251bd8d663f928ddc46d0aed46e613e8244a36f0ca435c8704a36b009c12d4ff98afe11e47fc51b389e614d28d8c43b0d7e14d2839c6b120e5416e380905a9f53172c7d451afa04e20a47f251ad88da3fc23b2c0e1062a029c8208764a3573f9430c8398890b175424287ad8f5a1fb28d4c27f0489469e22c8428a34b180c36a51a38cb2191426c8668a3430a341cc519f860e19aa8cec69306c1466e8c78824a33308ec32782caa32f1f644005195866a049c1b151938c9a128425485e301ea182c3048082a3230b44166822f052e00b28c7c7b70cd5463634886d4a317207437251899fde1b92874c64f21d1461e7f78668a30b25344a085831291460e27480f109a9460606c81fa8223050c087c111021e1a8287fc4690cce43fa255c6230c621292251d0ed0c19127e25586290945123624f848d0c7d1d1e073874709bd45fe19b829f075545f608e917b870245e63bd87268e531104201811f0e52105a8bbc23122eb193c2f24fa7884a10843268fa6a2e71cac0984d8b8c5618f4253473586b604aa1d1c4530bee0e8c7d344d38f4e1cd2266c4cd09a51e4602380431b151c4e20b87910e2545c607c84e8a2df125c274516d8262004412850cd8b1643328b5c6230c62129a87fc65121fd1ca63c887288e2b022c38a51698c5218f416551678916126431f516584de00cc021814f0be9458e23484a6a2c31fcc383515f81d644e28aec5e10849044e08986a0a2b703fc08f515981fe))) (q (q (ReplayFast.packedGroup 6 0x1f442af53d38efa1f9a822d045026d147e28f8822a7a33d9c0d18f648563089415853cf8b163d9a9e6c633059946ee2c591baa79706142bd53c9883a103a9e3c18d08f215fa9e2c63320194cae1dc932a8be719742f953c38b2e23e29e0c3cd27494efe7e881c4a633162c98c53bd8c8618829ddc27506494ee634385c91f6a0d829dbc36905fd15ee239859f0af505f62ce817ca76b0d4c35053b38aee06bc2bf53b1831e3d9298fc15f263d4ebe21d86bf0cc642aa7facff510054eb606882faa7571f5440153a9901643c63e790f0a74f412406153a58cc23f929b2d01d26ca15f29d1c0d103e94e863f885f2a3571e0441191aa8157021c06b80aaa73f02e40e5539d830a4c223d7c46d0b161ebc80e936589f213ec9b2863ea73711a4252539988d242fa766c5b51d99445e07f814b222d424e8498132a72f317438b8cc6a72b4d5c254539388ae10a29c8c4d709994e3e3db87e08bd700f401d85eaa71b0b240df835ea71701a4016538989f61eba9c3c46d094d4e160b4812aa707060c1dd53818c6a1a827fdc3331ff54dfe97186a08d6b13b435a537d88e615ea9bdc6bd226d467e12c919ea31b1a248c653798cce134290fd21f17394dde35d85f8a6eb1a2c34986d4a6e7193497e5371809a013c300536f84a21d54398536d849e20329b5c29904454b3604480df25994da632685e2a22f445c0985367806200d428646b58b8a1ad2838c029005641c29b2c29d053200b2062c0c501f5443605c8d8b20191eb63d6910c8f2b141c3dd8794a6c713cc350510d8b0e44329b0c02b083a473280dc66720354d7e212849ea6bb199c265535b81ce418a9acc78f0e651d768cb86688d6b1ad440545f185be1d742f85347825a14fa98ac33326294cb6083812a8843115c2104d078b0e4d1a681cd071a064cb298ac29326294d5e314863d059d4d5614c825904454d4e01d803705914d460cd8107039d4d3e3228643141946fe014819a9ddb03cc05d4d07a65a14042828eec9a07340c27f8d069ff30a6c1d44f69a37e3fe41d546ad8d5a3da2741c24f1d054d362828d18a697243c46f824f11894d1e2779346a6931af429c534788c615929a2d1970cd54d0e38287e6a683188c31884a0a67f115c212533d8cb619aa99dc60326731aec2fd5337839e03cc8434f698c9a178c7b485e48813102421053358d52180c85893338bca17a422684070c9a1082998c16b025510e6027843900594cbe33382fca14b18cc31b863d214946a63328259044646a42fd532d9dee34242818eeea0ab012c02481f49f7f3efc82a853ea657060c1d353298db213bc4045327a37e3fe41d64f6984663da28e6c5eb239a08f2808c66720214c9614d83dd075942a683984f10b2e42a4410519d8d064672862c29321894c8e3f587b70bae0a9c335519f8cca467c17e5321818e133298fc10502813fee34f83351ff615fa98ed31b23ca15e42bd84fb08f200b298dc4f908ee15da98cc46d01724c5e32884a8a62b08bc1115311a6221a7c2bb531386be45a416481a50af94c462bd85770d1213e41b0822f23c947263bf839e9c8f093c7238fcca1070a2c841513d8ca2472489e82cc8fb3190c3ec8fcca3430cac1d891a0a3271aa48c943a384f20e8a7bfc5a11efd028631c80a0a4df054c93752d9889a4b622a6c1570a994a3e220928e815b099c056435182d20d42864c5cb219145f60aa917ca19716548655091809e4242243c463090d3f6e3598fdaa3970f148e550638206418a93ac14d24e946060ac91809fc313bc7f04f538cb63d4a7e4c0311f914c2e197930aa37b19648de527f82aa49fa8a8c15122a149261339248a61f053490e514582a6047a2e3c459228910162e38404a27303ac89c525b8c4a496a39ac1690e69450606b9140a23709ec88d512f81ba44ba895c0e9225542563579094a1c30f0c87048178d5e205a409c14b102517be35785ee900b1b6c40247e988161fa225fc0eb097d476e22691daa61b115c9014fcf842e3f3a7dac03b1f6946be33380d106093f6e1e591af1fb54c2e14683cb0731028608980a103354b8e19a92e2a05f3fdc816818707553e0e05c85c908da3e0c254863f0312063420e902e840f08241038082a3971ab411d880723960a5c149802d066a049c1b3530988da162c2bd53078306404a982c6650bf94c0e13d823ca5a310849688424a603199c85052ff8086054438050f3847a43cc11f52fd8d52179297dc5a10a6d4be633384cea5ef05743804799806a1e643808009082d4bd6319863d09a91c2e3858fc2a5e7410496952f187b60bea977c4b503dd49be282926ea5db188c31982ca8ed31da43a252eb8d7a14fa7c6c2831f194ba607c92e785060c92972c0f709d14b8e199802c8ea3085c3a84faba13a3eac970c18b030e3fca181d0490e5602fc005813085f70c0c31982faa5bf196c17052dd8462088a2eac6430ba94b6e1478818a29703fc8a5515b8296456a96cc4071f4d4b5e82092aca5ab453c21e4113822a044a969c08701ae02a2968c64d0bc90ae615c863ea59f00d422385f48e2b1c5439f4019803a00640b5845b01054b3690d80a8a59716d43a352c988a2020a948c14d25214b1e23d92aca58b011c82d50dda1ba44b2961c6c90d86043a960c089255d4526228816d0a52155a168c34707090b26164862b05a1) (ReplayFast.packedGroup 6 0x18b41fc94cb05fa1b3c5a78b9316d22e9416a897512da21541c9837515f62b7c0b19262a24f449c5ee51fd8b9217348fe54cd83ca0c12a65c5cb0b9e475a992d4c9264921be43788a3049e215a903d207153d53260c881931fe552c6a588b60a97b18dc34e94bca85f50bc4d253d3a20a4f4c8d054a78b92173ca5354c79662297423f8b2c890329a42408baa9f572c041538b0490d718b431a869d0c4a26944358fab124d4e2e5328b8508fe2e22970c85510ae4b82424c5cf0b9a01c49c548459092211497054c595fa2c0c1a18b04a9872d4459382a914c55306137827116490c6613880e5063152fe2e585cd0a5e10f2a5ed2e1075548de91b8b04a977161451b54b98616265aa5bc34722f9080634e8687040152d6019826f20b5524e31a8625292552ae2e785cd295552ce1958704a9632a942818b58a95f06e425054ad80f601e430654aba3ca4072a54c5c90b9e0aeca53c27b047d52960059144a94746540588ff2a4cb04349324e67868a0d1c733503582a607ea3f8c45b206917ce80f87f10be55286327860325f9442e311910aa93f01bc2ab406b80de01ac2ab549d88a2116c265529980764a62a4dc04b009e14fa7dfc6931f7d0dee357824f0dce0f3c41288230fe61dc41bd85f2a9334cec32786030ea24bf2964c5ab1c3943ae08290eaa4ef013c964461987723d52171c1dd24ed0b76171861905b941ae32f906aa2070ee498350d18b2e13c48689103073e208430c86eca6f311a49bc5497a0021fc440b537f889e10f223cc6ab0dba18d423c937ea7031b749c0857ea92b1abc37650bd89de42f223ac475019a13529dec5c32779524e05984a8a92303d41ae548f816a0b22a46c3cb237941ae1e4906f049e41ac16f50ab84fe08fa19bd17f074e0ea43458693067218ac31982a1239a42ac203802c853f0cdc14f83aca9171074254548988f61632a43c22716553dee1ec8f7aa90b024c01653638dba4d8aa41c2471ea55206355803b00720d92907c4e7241d3c1e2d78f209a27344c2828f068e9b09b418a87670e9a1c04003c0070451099e02282668faf0f143eb53958ca24e52a3fc4b1081d51f610c82a2a8f712840e184a4a8f318f4250547791d20f34462527d856603841574733a4fa1cca85cd00b2171405e21a84ca870305641029017070151d647490e3118951161ed9444a233150c88c5473835a1282a38c6b30dd951b6276946ca8df13bc20a85870a1951b62a18506a68f200c3e987eb1fad0dee1bd842b268d4f7635993dca8d71964375546985160c2c96f546789ba519608081532541518e21a853ea8c30f041ff545f918a0c2c45b545da3b6133aa2dcfef1fc95166228843ca8af1af436a5455821a514e04c819aa5531174954545188e650d2a27c5950d621feaa26c2992035202619486a71011512e2c98ff4a89305b4041845108b613328b6c4cb099e03442d1503984ea0874173825a84cf099c81c47538e5e1d4c8b64145828a04fc35e810e8243055c08081208f5b3f5c20a87ac8de31bc439e81769f8f3f1c091544781fe1c0a9dcc69d27714d863269360a3330efc8cc50f58dba43d22edc6a30bb517ce35785f2a6570f649954fd78d463f5a882c64b220951061c39440a88b082c1ff54438792231aa20c27f06bd50fe1d88958a87b160c51b543b843a098a3d5c437215512263d58488a8731f3c4085437a362283a9c4d3530dba162c9c4543581a23e12a19c589142550c632b8668a85f0f244b047d781720b222ccc7d70b3141be197906ea85b06140f7511581fe4452a15ca3d0b2628d28d5c7712355440e3bf87cf220550a606380faa84f0f6ca12c0d103d93dbe10583db0b423dbaa11c4d90c8a19b2a10c6590cd1507e322893ca83b28442c48a1e8ecb02241558764a83711a425447698ed207eaa0cc4730afd406e36e901aa82f0114021837aa207440c2b354158dba11cc80d857d03123fca318c6310951504e36d828d0c8e18829eec32f0db6160c2c984ef27b950460729018a12f425c376540f851a246aa06c0d107b60c6c3339100a1a3409c41487850faa13c42cb86ed0c2e159a090d0d1024140c62c99030a8170a247ed540981a20bfa9efc3db27bd50161469404a80f01cc0949336a80b19647ed5403856a0afc31f5401820e4cc28b0c5c522c23f329ffc17125b51e562e184150f294ff61fc82caa5b7198496d539188564e4433653fb82fe04f40f853f9816606040e553f7816611bc25353f58c9a3fdc9fa802c8827104c82d53f5883a128287ac5cb21e94fce197839e803b00749f953c58e7e07fa9c6c12b00fa0902989d38d26254e269e28f82828f051c8049388a73f162c9cf53f380d604aa9f8c07706494fbe0c18906a7db10d420741978672065c1d353eb809601240f65199863646622ffc5e3256617fa00ac7a7002943d627990f4a7d34acc78e53e7851a3f6a9f2c28d07623f6a9efc5a101a24f7a100c3c106c507fe0ff805b0401448e0c29122a7c727841e58a3ea7c306147b253df8cce441c21d8f8525ea1334234830108ba45c28cfc299233d46c6279859b1eca06148d8519985224662905d20b073d4f7681593a91046185440551b18d7e10ec8d892770a7d4f6e13c8260a7b31bd483953a98db21b9441193a910414f5e7e881f08edb0cac1468227073a1db41a753d59016)) (q (ReplayFast.packedGroup 6 0x2dc40aa88a1067a0474393877b02321a74343836506c6172c7ca8b43249e2e5449083e11611248641a8aed020225445b888a1067a046434e868706ca055408e87210e82215c4b08b589143254441a8aed02022dc40aa88a1023a1c9c3bd8b41070922864a88b7110730d1c59f8b2c906b25445b888a1161220d41a281a1170920d64508b0912a2046431a869d0c4a173c2e68687167a29a47ae8b2d06ca2a845c2925b055a20e441a81a323ca2ebc25489231242161c48f4f5d91422c2459e8951023218dc2e486250b9e215c7ae824303420b327aec9510d3a04643438363154322845504b3d9142067c58448a192a22dc40aa8119167a039406f80d916b229a45488857006e06ac02484b924ca497c5d98acd1142445259ec95116e2055459e81fa968317242e58265176a11743064b3d92a22dc45958b2d167e0cf459e4b3fa4122ed259ec95116e204645958b2d10ae2d6413887430eee05541c24b2b8e861ddc168c15504de0b42592c5c90b9e42ac1df9208954712e45484aa183422c224fdc3ed16b126962e485cf054a0aa489d8b2c931f0d2c08e42c18c6a189416081c30942457a4bac48112ab06bc5d74855975617242e780e901ba038c0738b59152229a458481b7223621545c28b2d054a49224a8c6cf1769228628885cb0b9a145c28e8bad28b22ea2437d4bf1751215e34e868729520d8c91d48558c6a1894a57915e8f1b2a44043878d0e7e4124952478d82b23f0a128c26b06e6094238ac1811fe50f762e585cf05a60b6c1318b4287a703943b48314876f03640728a88876b196432e895086ff2b140828aa483af17242e585cf03ae27ac1da8aa1076e090c43782d312aa0f4c3c6873f10aa215c450825f10d601d41ee89a513f624ec38a837f044e082c5928afd12c303940fd485790de0b4c1db83b5075e215a42ac95510de0edc55083b513d6075c1e388550c5a18dc34e824706ea0db41828715158e076c1d6495590de0edc1da89eb03ae0f1c42a862d0c6e0e444228955048e0db417e83f316d925561db83b5072221140eb83c710de2a843168637114221ac7bc48a190de075c1e3862d0c6e2d0417e486f8b9e0ed42e483b7048627ac0eb85cb04c621bc590897507220f244aa942e90df173c1da85c9076e090c4f581d710aa0db459389610b9621bc55089eb03ae0f1c31b869d29a2093c1d688a1299125d64ba85cb0b9e098c1da85c9076e090c4f581d716420ee4a17898f044e24ea4bac5cb0b9e098c1db83b513d6075c1e386370d3a0e9442294cf167d0ede0eb83c70d3a0edc5518b3d165625d25a0c3f3167d2cf60eb89eb15460f244cb498f93f60f244c74aa383ae0f1c1da8b40954317240eb89eb167a24341da83c710aa234c475944315463d7445c822715413d760eb83c7076a27ac59e88eb28862d0655186370c4a0c6c7ef4b3d83ae0f1c31b869d1eb925864aa8960967718b431b8049009a0c12551c62d0c6e172c7ca923b05f90ed655181d7078e18dc1da8997165727ac0eb83c914012a8e0eb83c710aa18b431b869d0b961a1c55182fd1f2a0f041b04aa383ae0f1c42a831b07e62a8a38ac93b0b9227ec42a85cf04861c544d24aa38c5a18dc34e868727720d84a5382fc95432c9c59c836d0fea2c820ebc1d713d50b969338b0683af075c1f982e490d7172c2e7827504bd0f76435804d0c5a18dc1ee903710d71a7499242e585ca18b431b886b07b63de2435c1d710d60f04469486b90d60cf40eb85c90b9e0ee41e189fb048624ec1138aa0938f00e42e785cd0132041c016486b83ae21ac1f18ba490d717240eb83c305ca1fd443588b927a62432172c1d70786271c17285c903ae0f044b0895515430f8c59549c78b92075c2e783c1048525564c7822712391fd62e585cf0fdf09e412f41d785ca1fbc5c1885516da1fd434e8687138e2b2c4aa948106c643ac08281d703ce3fcc5828a8f010a056406c8a43924e03024aac95512c20f6c46949c790aa2db42e585cf06e6271a4aac5cb0b9e25544e3cb3f04be09e45c9495590aa2db41bf833d0b92173c1b98acb138e255403e815f04822a824e3c33d10aa2db40828aa124122e4a4aac13f03ba075c0f38ae9160a2a3c06c926d124f4124451c73f03f51fd6025804d0fe91fbe3f782e50c6e18942e58857132e0c6c1658f9510d6245242bc6370d3a211486092e107552116500943f13951fbe17288550d3a1a1c1b087ef108a245434388550d3a0d84a53885690d718b431b940890af51144cb484590aa18dc3128845059a1a74a4086872945211618d89968fdf172c7ca862d0c6e17242e7806d0092215c11f831b05fd1c561138b2685cb0b942e585cf05a6098c38a824f16820fa41f18a01167e2cec31b869d075621ac3f78a5f055621123f7cb3f10aa2cf434e85c90b9e1a1c3f781a506c6090c49382a7164121ae34e86370756215459e8625054a490416687ef0d3a18dc1d588550d0e21ac0d290d28fdf0694551471585ca172c45188a113fa1c543f747f595960dcc59f47ef8b96172452186370d3a173c1da83b7138e255412194868e2b0f8ca5e42e5a9a60a3c19785cb0b9e0b4c13188550cbe093c7e68b3d16821fbc3fa83e907d61dfc37c8b3b15fe0e7c17280e50e2a4602a69c5cb149553461e494cf93fa093c4ba48558d3a0fbc31b83e7074a) (ReplayFast.packedGroup 6 0x4441c8acd241a18d42e486250b9a1fd421384a7217e06f45968fd115d92cee316863501a607ac2654aed95f62f4456f935b159f2f749358bc0959b00445668acf07f62bb2596c69d0b92173c3438361047e2c26040920295db1a3c98686870da92b3e47c8010959b00442e485cd25722c72556cb0715fa228457f80fd153e1a6c34e8ac1022e0dd40d59173160a1c7c4c74aa38a5a132a0eac69b0d3a07540e98116954311ec2134a9186e6452a534c14b222927ee1b9917c8e2b05fc38a49c78c6a20e426749a58296511a4bac62d0c6a133a4aac5c90b963fb24a8c44525ed248e22a920291f317242e692b891e72f5428c8ad690df17242e68426907317248ed478d97be2eec28e8ad68a2f47ac3c685130a2e2b3a3c6cbb90a3a2b520e8c16103a10f76025810d12c108a631a862d09a1057e22894be826b14648314073a5e61d02008c011155a00e403983dd0452212c09a815f020a1e340d481bf211607a409f478d80222ab409a810507ba08a44258039175e52ac41c413587ba08a442586350c4a2b3409a878d175e415c90884a090971a3c34d804b009e14ea41ac57d0c6a189441a483980723fcca499056897b28ec50e858314650f761ee8011155a05ac41c43dd80222ab41ee931f159a04d45d78039175a12f4a55901d009e06745d48b090a3216cc47c483980222ab41ee931f159a04d401c8839293e52aa41cc011155a0f7498f8acd026a2ebc31a86250aae116c95e44bd80222ab41ee931f159a04d45d786350c4a12f45848835836220e225ec011155a0f7498f8acd026a2eb45d780730c4a172c2d988f311fe23e42c3851911da12f45d4413580222ab40d481348f1b004455680390b9e1734a5591e5026b06d4576813516110f760398011155a00e431a869b0c6e0f74025815f020a4a040f48ff3014602cc0df8baf0afa415a1eecacd07ba1e3457643dd80e600445568039020e1fd40c081e51fe62a445ca804d16762d0c1ee837510951e3641a8011155a18d4312878d036a06c45d788398952415a3c6c83500e6004455686350c4a2c2409a8baf0f1a06f45c2883910de4af2490c04921dd21be42a8135175e053403984b1175221bc0fe90630e8614643bb8bad12422dc43698bb4924305342e5837316822d0c1c28f9506862cb2437c5b304522eb242ac14d0206486241cc0e701b22a8c5d5478d961204d45d7814d020605c40398a690396022406f88390f1a04c482f872d20821ce4054858502f11e3642a878d16e121564d289fa8f1b0dbc3c681eb172920e609a8a69175e01cc98785b50b662eac5d684b90da21e345b84135829a004455681c1037e2e1453480df026a3f1491f483580222ab42ac818515da407408181c1036a06fc5c28b0914d2037c09a913e8eab116c2ab455b820a3fca128c14f06e609441c187550ef10f860f4853a80e718d4312807307c212a45d7869b0aee415a1f0cbb300e62ebc1f08aed0ab618d434d857700222ab40d88b090b5228ba1f0c011155a0f840d28a6887c3004455687f5152201cc5d78bb3033a2c242d492a720924f12039c07304531b345da407380e62ecc0088aad175a16b41f0407380222ab40398bad035207040da81bf15da2e145848a6902b608a23fac049138d12062e585cd26fd01ce0398011155a1a3c34d845b02d6155ca4d83e100222ab40df8a6902d6116c2ab851103522bb401c869d0d0e037c8318acd020a3f4484581c10fe22e141c58b7106c2056413d921d05562d62039c07317562ecc0088aad0b5e0f82039c011155a01cc1f0c1b5161101ce5d58011155a039c0398aed07c205645b8922f165a07040df81ff170a29a43a082ad208248f21f0c07315da004455681c1037e2e145348229a43a04d615282ad05562cb4a538b5880e700440d48aac802300444a88b71023209c41378b5910ae2cb2008c3e1175625445b8815500222b3407f813514d208a408e872500e61d3c42a422992a22dc42e485cf067a0d1c1a28b2d170a0b14121413580222b3407f83e1175625445b8815501c601cc08e833d107101ce07f8043175625445b881550062172c2e6871f0e4a1cac2fa843f249a110c5d4843d0a2204d41b987f5168500461f08bab12a22dc40aa8031009620d44378725124201cc54880410dfa41043a58923165a0d1c93f811d15da03f4008822912c229a496982ad090225545c249618b9e173401b948492470f845d58921006220d44a88b7102aa01cc54880410dfa410443787250096046434e85cf0b9a1a1c01d8b3f067a0d8c08e80fd020200b4576809314d225d4969407390de1c94025895116e205540398b2d007649945768101023a0cf459f407390de1c940398b5907c22eac4908835009625445b8815500620d1c93f811d15da001400892650dfa00dc3a58a69055208a2039c04b12a22dc40aa811910ae2cb41a3927f023a2bb407e926503b601cc09f492181d2039c5ac83fd161121be1f08bab0e9e21bc42ac0e901ba21545ac8a911686228613a82eb1eb521be1f08bab106a25445b88155006217d40238ba910de114c5da486f80620f845d5883512a22dc40aa85f500822a440238ba9297e13145d68bb30b5601145a1895116e217244378369165a0d1c42f486f82321a742e586871f2a0d9241ac43f0896110c4378bac87c320d4576810112a2)))) (q (q (q (ReplayFast.packedGroup 6 0x19c0f3422b9602079e1db8b1c82cf120c27f8a02825b4844240408d80ce296400884110c6a1a6c04681b5033a20d4539408d94a602345358a5500ce296402d80110d3a17242e7812d0a22059c2828a73037629947b6925b222a090c1a58a5c82cf4564529412d8b96173495b8a7a811b29540468a5301fe059c28e8011080604b20b3c08d14aa059c52881e714da03a453088a114be294c07f806714b201741fb83f110ae298c92f89fa83cf29dc0b384b914a1059e06e80db03ce29b2046ca5500ce29640b3822b0a221464538808d14a203743aa8a6c811b019c52c808d14da03a41fe8a60845708ac53680e914c2019c1fe8a58845708ac52880db03cf079c530422b8022100c52a87f514ae040c096406781be0dfc033923303cf0edc53d408d896a29ac28e84b914ed019e1bf80e700b6035400884110c6e1a742e485cf0d0e00dc88d808d159e0b045988049012222845c48ff3168e03f45e8822b0a362bbc1d580670ab6079c1cb8367155e2e64393834b07261dec7e488cb249e07a45ba86d31799146e2e785c922362cc400884110c6a18948f48aaf24920a94a3980ba80cf039c0468ad106fe2f441418acf009200dc0488ff301aa1a6c34e811700ce1cac39f81ff024a06fc041845f2419145e1418091006e1a3c34d85cb0b9a0bbc0698b3b03d64adc7ce816b0a71019e073808d06fe2f445678049006e02447f980fd11422d1c02d80d50b96173409981310a220dd495b8067173108ae073808d0022173c1bf85c922362cc456788a1168e012401b80911fe603f420882c100b61d243a78725072e2b448b9822b06e62e641f28b74872f2e2401b855b131e2aba115c05b06ea45ca096c05b00be1f1a046c37f076e036454e84b506fe02340d5804923d20f741db85cf0b92446c06c805b15be2ce43d98abd17262f0428e808f86964452046c12d009200dc0488ff301fa0dfc45083b70b9e172488d805300b6017c02e80d5002200d42e084b9096a2f9c5e08adf169e2bec59c8a4f0806156c0f38215157a2e940eb86e10dc6145c08e871f0e4a1e7c39b86ef0e9e10b4047808d1f2e08ac28d85970c42174c0bd83970e0d145e55e85cf0b92446c59c834b23f20fb45c941e783ce0bbc06943b788ba2552096c37f0122012401b8ff30d361a74096811701fa06fc1db88a100b6017c00884b9096a145c5a68b45080614743e3c7c70265145e34d869d025a045c07e837f00b6035441c92150262145c1b9801905022df428e8b7290730dfc02f87310e561e9439f8839177e16a40ff4839825a0044201842d0a3a145c5f3845b12a91e369b78130876f04b402d805f002212e425a878d177604cc20187c686ff0394073869b0d3a0edc5848b5d0092024401b8ff306fe04b441c8b63035a06fc08b483981ca2c241db80e716ba0dfc024803701223fcc07e883909722d9a41cc5a903fe1cfc39592150a2214742408b5a86ff012401b80911fe60dfc56283dd15ca21bc41c80970e421d040ff4839958a0f7434e86870d1e1a6c25c9381009200dc0488ff306fe0044282883890df2b1425c8b6707ba1a74343868f0d364e042d4883996c6125c2c647b3953a12e45f347a7a0821c84a5280a88a97037c04b910f2559137e22185f480cf0bbc59d401180224c3400888f900cd109e2e485cf2456446c8344067884e019c030805d04ca2cb4008854b23fa2b342e485cf245a2af443791ef047e0cf41528b5914f6454c94f442780ce2cb4917886e80cf2f7459680110a9647f456684df0b6e019c07283f916b9019e56684df165a00442a591fd224e20e45ca815b0b9217343d980310dfa019c82087210f4e109c008854b23fa20e456685b7176e11ec24d8a6d0152002c00791450a8610b23d9cacd09be16dc59680110a9647f48938839172a056c1be85c90b9a48c42138b71124629b423d92d70df9137e00885c90b9a2a842a5801123fa449c5968839172a2b340ad837d002247f401e85c90b9a480c213806f093648cc49186fd00ce41043d984df176e29b49568aef01524b4c7c88a950a3249945684923806200cc017892314a52e56a658b3c96b300442a585c90b9a48c2596c0110a9617242e68b59165a48c453d4b8582021c0a5acc2650b96173c5c0826b04be2d3a596cb59159a2cb4008854b23fa449c56680df005e00442e491db258a2f025b8caaf03522bba5accacd0022152c8fe922c907320e40084b438b92172c3064b4184da09c459c922f1701248e52e922f14c5156e025855a8a9700442e485cd25720044491854a9613039406f8a60938f056c0a68ad48a9718b400889c70a96004456681f9007a01245848ff30122026459fc3ef03952cf6023804516892c26566920d0a96004441c8049007a52ac5848b3d224e07e431b8625167e0fbc1fc81cb0596457c23d8bd117ba056c3a34b3f80921a3c31686350d3649940bf853b0b46132a479c8f3177521bea6590688a97152c4374b3d8c6a17242e785cd047e42fc2134b2d82b62bb60ac8b78959f039c92e486f8b9218d4008862d28b9152e5668011007a18d42e485cf009220e4901808115da21bc85f823f0a9649948938bdd17c62e0457d8bc117a22af459c91f9008e039c018850104de04822a5c049002200f4312886f27ee3fcc07e8839224e2b349068bdd17c62af4567854a95db) (ReplayFast.packedGroup 6 0x11fc371483b8636511241cc8930b06222241ac6230c52133a394c50501fe052c394453b8d061a2429d482f88fe38a23e3c04f009613cc97547b38b6238da3d2c2d504d21d4a1b2c6ab06c91e4e823854e8f2300dc7c74763806e4aa23aac0ef214211a4174474982aa2cac7e1442d8e361e9405f800f08591c9e32189e487a304c49ac83d08d7f00dc33386bf08761804a1a847504b2400c846813d0a7d1c7e22d9170815b0ab405646e381be4ab2370c4471e6504de13583730706494409b467585b20b5c74c466b9952328416a8cbc855f0c6c88082fb1f9e4bb2145c64705160c2c157462182a2053c77b45f7806e1a4c34f949b27da00b2287c1510265142628786750a1117ae16482cd043209022efc6652676474c99a45dd86de494a2e9c02508de4fdc8fb84a88b8300bc06f9290869b00d423f8447214d02963118633059d01d631e84a480e30c2c8414037806e22b201ec3471b8900ee147906a80731a941a64037807201c401b803b00ea1704183832507e64d5c45385d30cc200dc01e80a5112e22742ef86430ffe19b426b84d910fa194425245c1914e174c2ee830b0b82210a2eec8a70ba619842ef87ff0bba227435485eb0c8219aa2efc5d3103a1b9c43645dd8c8619aa2e9c039109d17061e193528a371ac42ca86e48a2f0ca40f344858c5612921fbc6a90bd10dfe6758d270b6e34b201cc03907724c1c417403990e600e44364055904a1edca104039914e0dfc02a8843007222b432c93e510c900e601c803b0f250dfe1d788ad0cb201549f3884285e3196433540a5807600f405242ef80862692115c6790ff5079e2e1904a82cf0aac729412d9b8e0d2c6fe40a58d52433a02ac3c300a9016606892f5235d015e351905880ab0c6c9a94005808a1e446af80a5000a193402a405181de4eea002c04118ea1e440b38d9d00b2015c0288c07000a02940208c75008a357c13c85dd0bbe36246aa847f10760aa46b480ef064901660228d5f00aa1e4202bc0a5008a357c02b879080a302940228d5f0f22014402bc64f00ab3674029c27908a617dc30640518f22010463a8005096a36440759243014a18ac3118add15b6457c23d848d1b3201441058d4a80a3015402c92ca800b010463a80451abe0be46c182eb1ad20b4c02880050006014c02a805900ae04b47ca8d5503ce0a941158d7b05920c543a6876306961cdc66a81a51a720e4c0bb422b8786079e0228d5f025a3e546aa804118ea0bac6b480a5000a014c0f382a9054e301c6bd915f093a44e40e181b7037a36246c88d991a9633542da926e83cf04b441f8847008a011c2f9412d808a357c096879082cf12d46c840a58f2201146af80a5025b17dc6ce40a58f2201146af80a515ba010463a8adb28760bc2052c04118ea01146af879115ba2b6c17a82f0811f3f4c880825a811b1adc8b0405f8c92121202dc0670d361a74046805b158206c40cf8117058229fc56f805b01ba036c56883b71589016e046806701aa004420886350c6e1a74312805b036206940df81bd15c62c5458283ab00be023c58684a101ba11f454089ed07262c7428b8b06811f019c046805b0362079c02fc08d00b6069403381b1037a1a6c31a81bf0afa2c0406d8a810582049c02f8625162a18dc1658afd1f56461202fd2091639016e046806700b6017c008808f033e06b454f8b1501fe141408f871f0f3e029458080db01d22a0458684b509722c2c94d8b18814b019c0b382ee811f0234033869b0d3a045c160808f1502037406d822b1619023e34d869d022e0294046803700b618d42e485cf0d0e05b40dc81b70afa04b406e80db0a36116c2ab851106fe446c1db8f9b07ee2ad45c7808f16690fde008841120ae11eca498ff3157a013c00880ff0a0a1ca442e8b8706962cba1bfc01115ca2d8c55281030a0a4532096c1b9002205b416085c90b9e29f454c8505025a446c544923908b6155c2889270825b004416081b9153214140db8a8f0d3a1a1c7cd837f1509029604680110d3a17242e78687014a446c0b383f7036e3e6c0968a9714fa2a3c542850306ff0d2c4d5412d811a02940b3837f07ee06e406e851b076e04b45ee451b8d3618d42be8011082218942509057179104b69088481076e2af40968bc087ef019c02d801116222a7c540850301fe037408f8b0d0e3e4844240872b07e34544585437f80ce067c177ca8101ba079c58641678b9e02342e4911b006e019c02d80d50d361a7402482c1022e067c38a90a105de2ab2052c067014a2c045888a9f01b603a45408b0d096a4844585812d8a32059a052c08d0d361a740cf8117058202941bf8a970a3204b21bfc51101ba036c5ae8b61090214645ad40a586fe04b406e80db16ba4844052412d95122a4c096923886ff1a6c347842b0a76029406d8a7d02ce2a5a160c0370b9e173449041678022140c50a40a580221044a588a14811b019c02d8011082218dc312808d01c20b041bf921109020fc45ad8b01158a2d8428c8167036a06ec55294b1059a03fc39480a5127d059e00884110c6a1894254816716c50fc61bf83b700ce0ff458e4397969e0dcc5c0437f86fe0232160c08d05820dfe0718067161a03841fe8b5c85830e5c04680e101ae2a2425a82c102da116c1bf439787fa0b021bfc68f0d3612e429f85568583023407080671602)) (q (ReplayFast.packedGroup 6 0x45423a5c27504b504c6137836f24ea1dcc3ba872b0e96492c098495d934226cc1e6895c8e67052c1b787330bb94166872802c92470ce4491504b868a2d6a5e6c4ef17990cde1d383a9066e1a4c3199370866f404c7be8336801b0b5c0065047829e04da009d0610a06002c0098712a06f103c557400f888e003a819c50505dd1bee14786fa8c2b18549d4503188aa13a2817c6090c16020a65ac0d919693fae52a8feaa05b0a44814c5c90c9e18fa801c6ab27693ff687386e69ff701243f84ca188aa45c222cc2190479108e081844b1941027e04c809f06010bb610b82ed009a11642f08fb5280629542114ff781fe48522a6c51901fe15327f9c16d0aad3fa63a882791a4d3f7e03e93f09f9f3ddc31f4fc98a86513c2ca8f809f7f39bc77483471a353e9e333916c93c7199c4f14e69875e501248cc0231cd1245e48b89189f3b087c12f4f7fa1223dfc21e494b9916377c16b8df2928705540ac8cce927724ec2c98595128524ee4a58591128d246648c893a9f370c2c01d420d841a05ba484c0ef010523fe47b88ff12113e5e2348663099d24161e689049eef08841518e6980420cea61dc7db0b75309e19486b3275127de02682790105278e068909a811b0ca404649cd8d463ddc68349c39f0251aa4dfc21b048526e60cd8023067507960f285a2936b0a349f949af8cb2425a4d6c9af0b2616544d649af936a165c4d7498b937e26e42c889b292531a8c35389c291ff4f0c47f41679cd2059c15382ad1875059e0b38c268baf1a8c2eb491d80f6020419249058796259247ec0d123c523de47b89050b2223f247bc5950b2623da45dc8c9079e22ea48cc919079e24a248bc917123925c64b889f713c60f244c549719f2e25c41e789cc9f2f0f341e589669f230f2c4634f8f879a0f244704f8da3a6091418e82fc9f071acc1bb4d33820203fc6994f7f805200ac19d4f7988824a427b9c08100fa155a7b5c2f7095e18fa48ec92f0792247248bc3cd0796245a2b1c4630b0a158a7b4c4d91ed5398e32a87d5206134367318edd068e34327aec333047d11e63338f7888ef11dc23c4f5b8b3e2caa7aac02b004e13f20c8c33903220e9a67fc3d9270533de6868cff06da33da37dc65b0df5176e20a90330bb53cce1e181c49ca701fc86a428584fe0a141b2454581ca151c2a290189c8f292c71bc64509b250c26e2c3c11ed9367619581e69b2316542c98a229323197432c89909b130a4c96e4d83855248fa6bdc4591ad3102c2124d5f8afa042c095495ba85e0f2c1e7895a9aab0a0413e82c89a730404a5b4d2786c20ccc12d47a58f4a4a2266ac0ff24a932860a8854f20ca143a63ac0e32559185630b861527a91c4e957847f0e2505e608181789843063c59d4bd18b921aa43504bcd8caa164c7fe478d8caa164c9d547538b26195437486eb0faa4422060c64f25f9003613487530e320304005800d0f192efe0b592b0976b06b47b349d9879a444a14dc29b07ae0c0235fc6b30caa1f542c986d70b0613bc2af86170c361bb440488208cab164c41386e90b26209c37589d90b26209c5d9946b14921aec32a93710d621acc35f49d98b26209ca3586610d6625a235fc9d90d7e23725d9c65d29292ebe7b992a6975b0a5c058818120f12eae2dc938f0cd12ea67dd84ce97330c2c99e4b9581724d5c85f4b8988d6103a5bac37310a92dce3618b7090c7193436f863f1fd60a849b0802c893700bc0198035006233d45fa849b19e10d3e1e183c107720ebc0178033006221c44318841051a0cac5ba82b30eae1dbc5b9834e96eb191c4524b6788c642a2244c02f006a161c231864509122d9a2eac6a30ba903ce079832496e71a9c4424b7182124cc25b3c4ef26cd2d6e1b9911696b3039442a4715a4920d2c3a78725069900de01b87148ab700dc2ad47f1806e1fc25a3c03729792d1601b94aa866f00dc19b4479806e11e2103c037040d2d0e01b92768c3300dc30c4b3b806e4c9a59cc03728912cbe01b9414965b00dc9fa4b2b806e4702584c0371ed12c1e01b93648f5f00dc3d74439806e10e2356c0370d592bee01b933695b700dc98e4acf806e3fea566c03726212b1601b902e957b00dc8e54aaf806e4b8a556c0371f052a9601b90b2954300dc7aa4a9d806e479254bc0371f192a5601b9262951f00dc8c84a89806e464a542c0371efd2a0601b908c94ff00dc8424a7d806e421a535c037211d298e01b908a94bf00dc7f44a5d806e40b252bc0372005295601b8ff694a700dc7f9481f806e207a528c0371f3900b601b802c810700dc0414a4f85560a9c6104a03829e1e624fdc13b03e9269601b845b2051137e02384de931f1b6485e47a586ea1e923d3c0df0f4d2546023895084a309ac128493f8d624342491c69f1f7d099e019826690bb18ec42e46bf8b421afa490c45d168523e6234920e915b1a8ca3747ad8c921eb23b6c3b10ed90d360a5834c85d7110495d405185d60142453c59f28a1227627a93ec912f1aac869487d8d5646521b0c6ab06c10d9e355836686c71aac1b1400580860012439c1d323891e56351879490df190c991486d8c9a4e22432c2992351217631590a4909f0f1498948478cae391a421d2031f4d1db6352876c814318d40504799806a4a3a1a6c0ff0239003e23f87990e1a02a4001800f0699137e07384de907f) (ReplayFast.packedGroup 6 0x66a011c023013647ca4b1c96309b2259a5c2cb851ac533de6a78cf715a634166b68edd06ea3a2215cc2c70571337e180863d099d33760188153203133660a981591a1504b60968cd919ba0d0c66f4cf399e6341468883471cc93a561e18a5f07fd00f666d803d1bd133ce6828345068633ca746c647283d39860ac92a29a0b396c682834b1dbd37561e183b91a8f33442e48d469b3f008c6ea41fd87860ffa002c6e1000a07f25fbc031006a00bc5fb4ca5a56a45546524d4584ee3e725c8cb911cc1249e02389269a73339470e8e011b9a35146cf82711a71052e0a58ccf029e3372745d1e11ab539fe13282611d0d334e6458cd29cef05340ac8d72972303945c84e61972203a40708c16800b039c2d7800520312fd60188033005e2fd272ac025237d35f622d8b0e8dc3110c3704d6f9dfa09bc73f4d5b9ab63b9c6be83731d29356e72a8d6f06da356a72ac36f06ea3a2a6efc36f06ea3a326ecc36f06ea37626eac027033534d669a8df31b9a0a9c7084dc98b0a240a65dc62b28f132d61a18130995f022c05f4c9584e209a46ec4c71822e294a634c05d01ce036465a8caf197632546388c6906961cca6dcc5cd20e11ff60d581a50ff9080e0738043029a4b3c1014a919bd234fc6eb8a9119b5047e7d88fbd023d07f607381fd0e861d1438084df0dc131be01a80e718dd30d60218c3496ef03945bb4cb581ce32d26d1cf770d4134f61b68d3c95632ac45bb47fd825a1ff25bfc15316fd35660a6904503f535466768e091a9a37546d18e251a730dbc69c4d4780361a82558c0e9156134d66a28ce51c22373438a8dde9a530f0c8af4c8b84da09c46458e6099f3021c7e18a430e820c2c8ff4cd79d8a11047654cd3991631d2668c9bf048632962e786a0991709948ef8e8698eb09bc72a4c6f888e416a569c26f068e2b4a636c27118b70d145694c35808e01146ac4bef80862fba13ac04d04ea020a096c12d068a0d1c6e447fd8ffa33741a18cd898134a9c8968c0896bf03645af4c018c560a6414890f297df01046364beb813207840cd414b82aa054c0a58d40921301244844be9802e02ea5e7c04d010525b67c8896c978f08d41c3835e850309ec140835e87171aac1c586d497232e4406f80e718692e4660680e31be52e2e52b8f848cdf19bc64180d7181903765c58b9101c603745f54b91982e035c6454b8b81be039c06c8bee970b3ab41b78eba96ff05640a68cd096ef44bc8958ca496bf054c7e381fa8ce319c47668ed28ce316dc2d98ece8cdf037c06c8bec8c1f19c4307866e962741ec37644398cb2508483d945a866b0ccc19a8aaf0872103a587d41b09d12be63138639094d2bc606480fa928709c455d814f12852b761388ad28f37054c3cd4ad382aa4a4c1c24abba1f20c52558c0db191529e66008d511b0634d2537cdb918b6360c73b4a6994d216d42db8f4e94d33d2c2d98f46935b078ca29498b9a5233b466b8cf91a3e03a43d24927808231ba46dc0db01c22faa46ad3a70e7d1e6e0ab814b1a8d02fe49380be8ecb05340ad8cd28e5f03c481844d1821a050a20bd2c302810d260ac81fb21ee1d0a177c0f509d107760ee900882c30dcc5ac412386da05548bd8122823f33b41778d4c81ff193c04bc6a90bc500260a98097170a1c94004879b082d03b636e908301da03fc08f85ad0b5e13445e38ab1037e06a4228816b0b1a155c5378af108f6144429786e315a61c34081872f242903fe07680ff02c22f3c2db86d117b505862d685af0da22f1a07fc0ed01fe2dfc2d78b7681ff03b407f811f0b5e13441a481c3035e05821a4c1190dba1a645c58363068a1c8a0b0c5af14de037c36e84d115e20584a4492ac82c3054c7e2411f81da2f3c2db8bdb0d9a2fa207fc0ed02a6420c2888161179e039c2db85b517b62f842978add01fe047c5c883452541047e07f8153038606bc53c8af9011204cc8a18a690e5a0d248208721107e31d47f0811e82c3144436e85ad0b5e13445e3852f15a63fdc534872d068a41045c581c3035e29bc578858d01be4b1a076c0ed161e05845894723935a262a268c5af0b522f2a0b0c6cd163d03b60b086dd01da082c47f40ed82c203b446a876509a22f6c23d85b117c2068c0da81b903762be455d8a7922620404071808901521c34391925507f62dfa46ac8d50dba18e431392bd17c1235636e86390c4e16340dc84a48ecb05b495844d18dba415c2c68be10b562f5a0b0c20b07d6245431c862f099610ac7e08161174613441e683cb0eca091c2f988da8ecb18ec31788bd07fa0bf2268cba30dbe27f42f983fb16fe0db446a41618dba41fa076c20b01da2b4c36e86390c4e058457881a3033e129c218d0571795058636f83eb07f60fd45cd8b7717160e4c1b788d481db1a5c3468bcf0dba23dca4d86390c5e058409f8021021a2bc426880ed01a60b4c265852f08622f1c94b8a7f0b4a09945af8bcb07ea06e4898876514dd134631c862f09a1421e36e85a2a10b189431a84a496272c6c2d58b128de7038c3799049254d420e3178639099541ae35583570d41419633383de990301140208c809bbb011c0228ddc9d1f09b472f4e879d0e41941348e8ea0cb3ac4743c26b04e23a1a6f2ce0704d63792831cde304d6381272cc3450696396282fd167017526ce0ac94b4934305945a147738e56))) (q (q (ReplayFast.packedGroup 6 0x6dc38e42c18a5e13520bec3a108b61b3488391f505de1b2435e848b113a03d42d081b7000a05f41d783e304064fac0f884bb01220344293813d058200b414f83c10786368c5f284bd0cae1c6c5b541379c12353409b8de689bf262c6c6803109bd203607280e71d9d1fc66dc8c088e3b001438e475d8c5e18e426a475b924e19bc66b8dfb1ac240621d0c3a1000a06cc2d083e307824f5a1d0c20b07411c761f182028bbb09fc11145d98c861762292c8391135147686192b30a7d0e8600281c6862b052c69c81fb0e7e1d043959041242a29e2086c10d1c39080e0f6852d03e5074e06d80c30e3a0c52055cc651b3633346988efd1e5e02ac2ee40d59872359c67e80d51951047e6478ce91a92306c06acbaf102502663378c39195237246fb403d88f611a435e84d50a7e30f4318860b1af5001606a81e10d86155436685530d92076c0e981a70296078c024817f0356061474a83c1007a2e4404c85250406474c7438c351086430c82b8bf7023e00147a54203972235f4101409997220f0429f80991baa4ccc8ed8203893e047c82b8ae718e9026657c80ed163e10c482b92b315b2322c1018bb0807b060c0c281ab0d9203540ed81d3034e02640f081e300920ebc26b87f101e2099427480d1096a441c23d853f09ea2a041d08d7d0bd20a1c8458247007a2a4463a403d897a461432b871b1db600f433685a90a3a1ffc4b8896f0eb620321d0c2650356069c1d78273045a4cfc1d0875d1523390c298c0e515cd0e865fb8c35029612f432b871b1db6335c54885a9203225c406f8c3281ab06840d3818501a9043668b8c4b1dce1d2473540d587c6035483385a1099903561f185a108b641540fa90670d9204ec29885270d9a441c08684e900f203544f182610d9a415c33583a11c86342681a81fb02b234221d0c73f2092030c666435383562c3a086c10d09ce11a404184d51f0a18bc31686a107421d841438353003532166ac8d6a9827304c1548dca92cb32146ac8d728e5b30e46b38ca919fa4b4c81d88128e374614185896f12c902ae396873120821c6c055830b22812b9e77e8d9b1e5e09c45734179811605e2757c0e5190a35761b7836d1ab931d66fb8eaf18723afc6b38c7501be2b9a4b7c9890b0626124b2c96512f64f9c4b74843a2c645ac3138842a1ab32c467c8c40995b19bc72181fb18ca1cfc82492a7199932161388e60987b32b438b8c3c98571c5c06182d905ae30aa63ace8723a631d2614c717018630cc16d8c28981f303c38b8c849f5f02e482b4cdf97ca044a66dcc8f0e2e306a5fecd91146d1e9e3338cde8e6703640728ca88a3b3b6c3d385a90a3a33f4399872c8f4f07fc4b8874119f61cce390915b0f4e2ff217ac2f51f5d00f669f8de919b637b401e8732a1a742dc9828fb5233943467f38fef05e1433e311862b05f932ae07280d9195542f60ac814d1ae142ce3378ccb1dae318c77d8e4102b233e2853c183031e168a573c36f1cc12b2615382ab18152a365648ae7151a417e0a68cae9b47368c82f50a58ea2098c1998360a10711a4841509780360cec11082ca97533e5c5d44cf59a2a34241a18cf4a123054c684482f905e306a72bccbd0e2e313a541cced1cae382252dca830e2e296a060c2370181423e32c907b211b4624336508b8c86191c4a74ba988d245ac5d4849e851708941454f6b87822dc2764c02908491d766b38df71d923b5c7578e85029a1d7246dcf6b013919be46d866e8a3b33f47648ed71ace14744094a919bee37bc5488cda9907116c24f435b86b646e2637cd6f20312ede008905b18de11045db4c0d8b0a26124dcc333165a3b32480c3c1137123961e181ce8817102c27e48b5916a233447293d3120130266a392d097db087412d46e38dc6303438b8c828dc707ec39f8741209241046048c790dc62fb25adc03d16b5420e9a084cea0ff11a497c4b5b9a7e37a46eb8b5b19b529ae343869d0d3629aa46dc0e511b52dde32882cc841302dc10481ca8c63188c3184ab196ee2ac2762cecf1d8a036c662503387120d82775c2692065347e7758f05068a347a838c58512913f868f0833b04420bfa762cfe11d9d09466fb8d49191e378c70282d704a135860a681591ac1372604380be8ceb241c6e488ee8cd719d43358ec51d7d41661a990b4a08b160c4814a918a0a2a4281bc2a91b993fde3a892d49087127c6c5846908ae210c20384ca9fc3363c7798ea1198a053c0064fcb812602ea03ac62b00e93f1e9868ede9f7b2ac408f4e2d968a15d47164fb18ada16327bbcedf037e42127aec14b21be35467de8d5088df11bc0514d859b0a3a741b98eea917b3e547ce8364916722cc18588bc9dbf189431a84a09dbb189431a84a89d9b3b341b14a5da39e064482c4485874e297424283a89d9b3d741af4ec585b63a12638c69d0d3631c275dcaaf06c500361b9800c9c5b06342b990370d41249e0218926823f33b4721811f0a0a38b2204c45708113ac619983649d5b3a1c61a870098a700d40178c529afb115c20592d099a735f424f4c8b99a6322c7584e89850624223aec51d026d17663ae85d88ceb19d43354975a40225d2732c469262d35b60ac8fca9ac7189431b82ce9a9f0adc161863e9a23189431b82cc9a1718a486d4b7f8c464f320a5cb7f0295259e14382fd0432090a00bd297002e) (ReplayFast.packedGroup 6 0x10d401642c188d251ea131c46b26bd045e1b78302800b333438b8c6480070fcc00281af0006045c1fa86870c4a001498686cd163a019c92683ef002200d434786350d361a74131852d0a52484c73b83c119164062131d38128f6163208bc005035e045a09bc3c9079e22fa08bc263000618dc34e83e3075a116c002916f07ea0fbc986869b075e07041e18117026e11ec160804909720c52160c2030dc5098e00186370d3a0f8c1d686cd08b600148b783ef075e012c296816503820f041e182c104c63dbc41c42638b96173c13142c18b92173c121868f0d2a0a1c7fd82c0826f116c31a863709d204dc0518848862b1a3c34d869d0d0e4e042c6868f0c6a1a6c34a86250a7e07040e1947b096a29aa09bc0f12505000e36680028267411c6eb410d94ae4d72055c2610445005e409842d0e61000e00281bb107600140d78f65000a0f8c0d7820307720f0c1e0878703862e440e086c90da2154c2c085110b1a11ec00186270c5e18e431d8abf163e129481a873f0e8a1e7c39587b110262b840f4852f01da005c4b882fd23a64b442008bd325562f0a00bc0ed17364a545cb400388f60ee41e18b910d7a154c05581f127f6149c29787f10d42006c62980750956322c19d821f05fa005c37080031c1233b46ee8a8302aa17d43bc8e2505a20db4725400399b207ec80c8741008e01140019041015230b200bcb91021a245c00b8cd903f61d048208a6f1da102ae10183b917221af42a9851103d2148c294852b029604cc24d80ab1b724b4464581370dc235447ae81fb008e010c001874117fe361c82092ae826f2e447458b8501fa0c52055cb9101563542099c14b0786474c6ea8e87186a03f41a7813703f6406439f87450e5604cc6c9844309be3b2a44ed1650e891e1e00281bb0f0e20ee1d783c3077220e646f891511d2501445b46e38cde052c371945f0cce0c0414489150cb2237c7ed88e88f0f00140d786c90d7a0ebc1e083e307860ee410180f1095e12e4068910709764a0c94381f1091e149c2f187870d4220ec41c8843079e2e9a421ca0112b23e6c525483b93ca25ac4f58999125a27441e693d29073264c4b989971236195c9f347878d323f3a01eca3f13ea26f43c38a3a802f305c81b8df2800b001400b86cd106600f45f18fc70f5f2d1482b403d9ece0ee41e085550aa6005c00288330da20fd41f18e950d7a1b24366871b1c86203441c8d090f5e1cfc395883b0a5a14bc01e80eb098e457a41dc5111a62204c6cd483997ca2dc23d7ce4319b2071c6568cdf28a5003e071800e8ba702cc2e94765a1ae42923aec58317991d6e2c389cc87930f247c8474d976a3d92396c64717311a5e1e1883a85eb076ca2a409b81360bd2114c97504510efe1df8bc68c7b054c3b2453188d64f22060c60b018111c6238889c8a3b196c8c743a180661d32090c031024109461e28acc836f193c556413f8dba2c1a08fc6dd0f5d035631e8ac4815725946424017802e3d9c00286cd013f1c6c5f1409d9bc6094410a8dd0802f005c07892830aaa1b341fa86c90da23d9c002871b013e0f041e183b91fa251540e391f5093202449b48be50139027e0028f670aaa005c0789283096a12e41fa86c90d9a1b4435e853f0d2e13dc7b583c107860ee4a2981c723ea126404893690139005e05586cd07ea0f8c3688f67000a144438d803d002e06f472187331a1214c439f8cfd1ace1cac409403d8aaa14bc3ae92c3027d005e1fa866f000a3d9c38d80ab0d9a441c36486d10d7a154c00b84e900f200f47b58b1714ea2a6c1d08b64807b154c35e851d07ea19bc002871b0d920f8c36686d10a2203540a5811f07820f0c1dc81c721aa34246458d9f0e8608f43bb825f070a3abc7df4017800a3d9c38d86c90d7a11ec00b8f6b14ea1c5c54d4017877214440028f670e36035436885550d9a11ec1f183f5023e052c273866f0156441c36486bd0aa6071c72b90d51b3e005c66f8eaf007a066c259809f04c500f61fa86c9078611a423d83e30d9a1b447b386bd09aa3e1429f803d0c6235f438e8e4304e6395c7578efc81571b343648f6709ae154c00285410b1e02ac8fa82ef26d2245432c83c32116241c2458baa81570ee436691071ece154c05584e900f2415c36486cd0d7a0f0c0db8be51ed506de368852d07c61b341fa83c118ea00140e3872d1b3e097a055c3f50cde12dc29686cd0d920f8c3688f670d7a0ebc23d84e70156069c7b583c30c76296c1808a8d02b22f940db86e28e5b1b241e186d10a5a0fd40a5866f07c61af400282fb10721c745a58ad9162e1e945d040ab88f614b429483f50d920f8c2aa86cd0da2154c00285110786071c72a801704ca1cb41398bf525a21d6c66991e30e3a02aa396c6d10a5a0fd40a5866f0d920f8c36686bd000a0bec41c8b1f03f61cfc824872d18522a2a396c71d18562a6a055c0ab0e5920e61dc81c70a56044c480471da30a0c2c162471b920e122e82288f4874342f467c409d89763fec942809d11b60bd44b342c18c6a18b41608a6a800b0fbc00242c592de25e20dbd1850e360c2c32c896f12f505f60238041198100161d0848b1a5205f47e383a1091603ac02485550aa6020c36686c90d7a02442d081b7000a0f8c0f885270a5e04f423490111f82132c31786a10ec20a1c162900319a2086c596448b8742)) (q (ReplayFast.packedGroup 6 0xa9c61145778282061405b81a5093215f456d87ef04322a94272901b0aed23c62d98de51c0e33ac2808c5a8fdf139455291bb0d3e2b6c0c28791231a1fbc0a3816e909f165447d47ef93ee4dac570457d828247d436e84b709ca0da48b382990af918be31780e501b2329a317cdf501b632322bec185016e2a942bbc79115c10d3e0c4900d263202e4436829308aa073c16484e7271a04a43174141a79611cc72981410392072c6af82ef08ba15f41c4918c82831fbc0c48473069e12e425d80f1096a2b6c2bb903106ba13a4850843f02820fe48c641418532394c0a083ff05fa085c42782d311b60a9439a81a513ae266c4788e3b1da639e4695863d12d923c65f285a90b2a389c673850511e1275e4eb8e450b6636647a08d2f1e7a1536281854c93af34b476a8e3d1cf6054c4b6c0e506960e821a7c7ef1ca606241a7917119420fe4040836912da29bc5cd83330cce0a641b08217060925b623986dd06360a4c4b682171a4e04ac0e782c30c7e198c130496d852611cc36e93150256073c15e82c3044618fc34f84b70aed0d3e3f7818907fe0d3c427c38914dd0da62398adb153a15cca3f434f8fde0ffc7298189028211cc552873523ea0bbc0d2843f08ba0d3c2278adb0aee3e1426a86890c464bb48ee90c506d2213c4b6899b8b5a1694721496d9e9e16a471f48bf917e16b42d28e20917f3ca42d48e1e909f2a0c427947717ca275c6cc83751d4d213e71e8f4d1daa34b46cb8f391d4a32ac775434f83121fbc1ff873523ea11cc36e8573096e12c4880834f081e2a7410f90c921ad1cd60e7873505910d3e3f784b7220212c41528e53031205042398aa50dba47d417781a5057210fc1a7947717ca19ac4b688be869f213c1a78e6f1e02360474c87151a350d3e2d9834f1a86386c67085890a9922ee45d895b1335213e6bf8e971dfe346438a8e6c8fdf11cc5e18aa507be199c23987ef26362b6c26a83e90532113c573843c8fdf0fa41f384b10ae6163c4278bcd154a0f7c333818914de1aac1e38e53028211cc4ee8b8505e6406c32990b11f2a29b41b083330fdd2e165e6817109ae1b7417f828905322a745a5840f085242c45c249dd949a2f943108bfd17e9275e4eb854313b92ff6510854314592fde0178c6497eb19bc62e8cc71c7633e47694be5a86628825c2d07b0dd2209441088270f6e1dfc37b8be5170a1b043508327073e2fd44ff4b85a0f62e125face8d28412e1637488270dee19bc5c2898b0b792f964c585b8970b16cc0ad8b8497a7276c2a189d4979b03d47e54a6f9ca629bc09582ef039d213e239884f178712e4078857706ba0f9c8c6484f88e61b745da831b0cce0a4431f82ff17862f342b984b1058f1b741f3884f058e3e540e7835721912f361f382509787199c18d829105fe11cc36e902916d647d4177844f1f0a163c2b9840f153a09645e14bc7a0f61ba25e1c3c7122a41ec37488230f3a23bc47d88f51eae242a5dacaa507bd2ebe4c886ea973724748b84b999c163bfc2d98f00972f16cc0ad8c6e970b3b6477e8ea9199a00346cd4b7182b200325b5c31b05220b2481493b696cb51f4151822106c12d2e22a844f081d2c7e1b0919d0d3e11dc2be40958c7e0254a3e4b0795223c842da8e1e95cf096417f4ae187be0ffa566c1691f720e1c0954ac5816a03ea55fc27717d92ab6623914119712a6e48d892d1ffa254a548cf291e4616dc7104a8d86562a323bcc473099e10cc21b8083153a0a643bc4a8d9faa503c1cf49759076415a2b3c65927b2159a3d9c7b312e92a2e6a48e2f0a3238ea535c6db1b3925ee26c85891f912406480897a91b7236c5354a839c463cac2d98f2c94f352b41ae490d91d62434469876d117129be03d807f025629f2310d0bd0c423522536d37506c129ae7888e150b5a3c5a4bdcf111c2a16dc786497592f625d42d685af1e8525ee71d8e410b5638d248fcdf7054e37423d9c97b0f65236e48f88da920324042d985b51e15280e2db8c58939b0a4c01649759e9216dc7a647b392ea1ecc71e498b91de162447a497b8b4a16a42d38e3292eb16cc2da8f4492df0364657496792ce36ec663905f1b29259e0ad85b71b6e32bc6624965a0ba1f5432a48c39b22230c516491f8b4a16a470949019c2616c470848db9c2e16cc78948c38b222ff2099cd3f026637a244ac5af0b6a3cb2441c9972086280243dc26d04d2392a424c84905aa0b6463b484998f60b5c6d442a9868e0aa448f448387b207c223ec011090611f4536483b8022104405c8edc8c2b164c2c184ef0c2920e61388e8e8ed330344bb43198ed20c62414cd1b1c424a746c048139bd237c469f8a031bdd1e7e508858514690e6ea1e8583073627ca3c3c7871bee038460d478781ca037c61c477984a60bfa394c45719051b8e008844117811a564418895082a21ea29fc011006a016c56b80430a7d18be11a80828a7f053c08190928a570bfc1ef45298ada1f1a293c58b1689148e024804f0999137e47383cd118512ae4fa898925b62782253d0b90fb5126e2dd86f70ca910b61e083c307721b3424d80030859126e0018a4c885b27fc4e4895708d646848138829085911ae4ff83cb13d110b68009107149110064ff83cd13290f262c18a34875b27fc52289c927a6255a1a7cd431c363864710872919c1098e13184a6862b) (ReplayFast.packedGroup 6 0x220a0dbc66725f210dc54e829904b20c120a0cb07152216c42d98e1c80a702ac3d98575031a163c55286dd07fe014c0a08667205a0b1c0db82f3039e2bc409482ffa05e29b41198239153a020c20d842f08c10bce33383c702e206948af8ebb06be0d8c97c84371f2a0c9c21582ff05120bcc18b88011c8e284a18bc77f073e2802179d46b224220848e489fc836f1b743d985750cce40b40c28901108a06dc179898b04310bce3d9858f078e51ac41287b7234624f2163c6dd0f6615d40a08667205a0ffc1e3818d12020bcca0e8a4d058e06948af8ebb25f210dc215912114910bce0a086dd0f6615d4333902d120206dca0e82c792ae086689283690556280c60d41b78cce1aa48af8fcb25f201ec2ef8fbb087a3e8401582ff0c564732096c1a5016a05bc041405387fe0f1c05587b3030a15cc0c681710b1e24045528053034a4c7c0a0866715e204b409481b70432194c597828905ee27743bc865928d620943db83a106d22f4c2ea881909b2238a10cc0ab0f66014c09686ab034a15cc36e82c906ae1a843608076836f04a41ff81a515e2199c5c887b30ae615d40c6818502e22a94a0e8621224a06dc3298b2f05120bdc3bc82f2836f04a435583ff0cce0b4c0d286dd054a0b241488235062e08bc1ab863f01061d9c54e86a1087e10bc36082c717ee3ab2096c3ff0282014c0d283c701561ecc2b98575031a06242c78901154a1b7410c812d0ca62114597946b05ee0a6441292f9153a090c3db84370256479c0db83a192a638dc49e412d859201dc360812c84330ffc0a0818500a606941e380ab0f6615cc2ba818d031205c455286dd0432194c597828905ee0a6417992f9086e2a7210cc6670b1e0b245b5801b098a432410c4369870e0aac1b4438798ae30642da8c5c836f15f40db8a4f0b6e2b221b4c6711be906de3388dfa80ef29a471c8e430b6238fa029c0ab0f6606142b98575031a2a940e7805322be29f4329807b00ee10a49408ae1165e4be414c8a9d086e52b40db42f38bb22372029c0ab0f66073c1ff81850aea2a9436e805320ca0ae2096c6c704fe455a029c1cf016a0a9405587b307fe06142ba86dd25da0504148863f03ba19040b780530ef21aec26290ba80a70ffc0ee82d3078e1ecc2c78053098a0be461a8219122a052c3d9858f178e20943db812d234e10e4178912909ba136c3b58c950b6a20e2096c65902de0a1c7438083087e0bcc26e8a6905e23824096894285e7052c6798d350cda039455d83a11cb5086610c8bc712290866411879d1422287c5158f571489014e26782ff2566014c0dbca691f7905061ff8185176902ae0a080ab1ee207240e584fb016e06dc0b4812b070e139404141b7a612072c7b884990d221a249cf8aa50daa15ec25b811f25d22b82055c1410dba061405584b901e212d456d91bb2142139425d86890d3e1a4487082990f221b54942864d036e014417c83fe836f177425140ab85e60fe41798189028211b410c81cf06d24c6c56d91bb0d3e463454b845d050604a4212864d036e180c25486330cce457405544258d221a7c6bd8fed263221947ef43698432073c17980f90312050425b84e506d2137c21281b788da1b7432681b70c7e04ac14c8fde89bf0ccc0948361092309ec041442587d211b40c284e5005612dc2c781cf02320c1c0c4817109ae2a94212812b263212a47ef862b060a0964486834f1492407c410877f08d618321b4caa505e608642b98a9d039e1b741b48a970d8e1b040948db886d30bcc5528141043206340c284b10ae62a742988369092211b425b86dd0c7e0a24272858f039e0464183817109ae4dd486484df054629fc094890d069e292446e865d0a55137e144858f060e43842bb84df0bcf231c7c788ea89bf04dc26f8727211d15de2c78915175e20943db860f13222374295c81911cd0866179818d030a050455286dd23ea02e40d2849906d200ac75d821923764634a2692e8843312640d280b923ea0c1c26b858f096e12c48b382990432087497485e70bfa0fa42958883069e137a295cd1f11a10ed64228baf10420e8e3bf83b4869f422c84742f3830a15dc0a0834f08da2a9436e84e509ce0bcc98d88db15b646ec344869f0d221e4436a83ff078e1fbc25486310c5613541d1852a8fdf4ae48ae85c70c060d8497a8f85108a088c123884f02ce2ebc41287f3102e254a179c14109ce13942bb81cf069e06140b8846d09ae2a942c78573096e12c417984a906d218ac320864d0f22046436e83ff078e14ac10b821f21920d844868bc710421dfc21c860d91ba255c4da89fe876b272454689fe85e712c425b85730b1e050427384e50aee0d3c23684d70dba124431f81cf03122b341448411030a073c0c48171154a1b741ff82f307be0a6454e8531076a43b42eac3c717a61764845843917f90ed61ef83c7263e175411282432156434c30687ef076a176484588b90556423c48a48b9987e300c1b98c2e8bb32924526865d103227fa1dac94f12ae25641da85d88bab0f1c98f85d5233a180430687ef0afa255c84584391171183646e908b087227aa2eac3df078e4c7c0958fe100fa4324306892f0fde21142be8bc7076a253c41288190fd624cc2ea8936925f2374497857d1e2924be8458439125d15f62be8c37055a393a3f7cee11d260dcc6bb457d8556))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac04c42ed98c631742d68c1a84331e1c49d8e411df63b5c8598318833723dc0cd8e411e9a318c665808501be04b60ad80be822f014c82b40fb983a16cc62f40a7800a014c2d190a703ca05fc0ef81e3025a05041d180a707f2415c3108117162e381471a8c1b19b638ec6478bef089620bc01786f304de418c03b82ed1ba1029e0a0890107fe03ec0538219071a1e4448b87a70cce10cc84d40a7831a029c1b482ab062d0e8e02981e5000a04b42d181811dda02ba1d0c91f0b6e39d219fce3b198e18f40fd82d911a904b62d181e303be0794853858f179a12c425b812d07f203e425b84b10b4605fc0f28a6f194245c45cd835d26ea46340e9808114da43247ca8c01235d04b61ff838907fe04b4362838d0d9e17e484d82610cd6246c19f8c1b1bee0aac70a433f867e0e1e0ad814d1b290cfe337809903f61cfc8248aad01860aac5f9412d87fe135c3cf86c5071a1b3c74685f921361da4053830b211e211442189ea814f41c449e400580a600143d985a3214e07940ef81e3281a029c9cc9056814f0504152812d01ba0ad41fc8621022e381460d8c8f1a92021c1b783030e12029a08bc62101ba07ec39f9049067e16dc6c78cc5022e3bca19fc387254e331a15ac41b07fd04b60a082a5034a02bc19083f9057a04b4310835f087e04c40c487fd19d235244ad9116831331a42db8d091dee365444e8e78826333cc098417d9dee34ac66a8d94815f0ffc3678076800b014c0be80b9039e062400288db07d202bc0c191d507d20c741fc90e1017211ec15281f508d2139425a84bb14be052409488c3056a0b0c19f8c62856b2c6c7038e3d1a9638c4a018519056a374a19fc5b30586317a057c107017211ec15288f7015e04ac0a4871b1c820b0c63140af8ca2431c55e85d303350016029817d031203e405c81cf020e11ec15285a3097212c40f284ad096e06040ef84e514be0cfc0a48005015e395c66d82c314ea500c6208c25188e32d460240af94be052473283210ca211ec15280af0b66296c31f8293207200b420e84a2815f02bc15f8717191a0b0e38590fc857f30fc626836f18050ad61a1895c815f02bc111cc190e2e3232057c2b503f61cfc3a09041015e2fc41818c02800b0524152822300090ade06f80d917e5088e11185b3183e1c5c64942239c7e088c15ac0df01b22fc2111c1fb0e8241040578c60831302e40e781070ca2403c8068d0b08360a5c14984a907fe00b40f28beb080e4bd20bec05320ae394c0c48ca122e22a5c21f844f04460fe41f4937503a605f40e78107025647541b082b5057e4a140fa83a082fb0fe40e981a5057a0adc1618e4322524a14461817d19963d3406c8b96844706248b8844f1ca62a5c65080530b4612b425b818102fe0fe418d9375231a103c016829303a6500c8648f930445074e342868d0da9062602981d30746394c22e835d05de03c40e78d0b16fe0b2426a8107025608ec1ab8a79086e13f45478627031110960d291f511863b5c7a68efb1a5e3cf415cc3450a062b720e9ce5320ae0a942d184b90962079425684b7250250341ff841b0d8a06948fa82ef0d9e17e421f90d70cd610940e982b917622b645de8ab70a9a2f5a0e9c1d31d0a33f475b8d670e2a39420e9c87b03a5109665f8cc718e631ac2a68cc08837073c08387348747415c4618f50874323dc7a8439f879a3f5219fc1a51aaa3ee218fc4e709ca1e4218ec8bf15050c5e2d885b3182d0bfe22a84a8831b19c4892818d1be50bce18b8912826338d46c78e7502623bca14cc94b0ce216cc74f82d7198506362d88df483131b1c36086a080ab0154a354147a3aa07b2055d07b0dc9014e029857b0156014c0e4927308e6051c0b483891abd051e27c84fb0d221a7c23981c903961ecc2c78aa5231a051c86680b7016600b40c48667023e1904326818d163e04a41128fb52532180414c83ff02820c1c48a831720f60bc47f787fa85330f1c48a8bc7104a1fac48585d711e906366af886523cd06261ef92e707fd051e8c684f909f61a7c0e481cb154a051c1ef82c70281051e23986dd0cce04fc0a386090c0640b421e915f1069051e09f86dd0ca602c415c802d163e4d548f38d5e80a702ac02983e7028206143d98573031a06241f383f9154a1b741c486c50d961a8419d8221043e0b1c8678b2e80a702ac3d98575031a06140c48901154a014c866829907d20504179864d165a4e1c250802b034a107c0a38ebb02de211453f947685e70a6455280ab00a60bcc18f831d030a0fa40a090cd122a240418b82ff1d9a0694094849f1eb201da17fd02505fd0c5e46e83cb11cd0bfe36b88b705fe268c4f889f913de1ac4a2784ed0a86089c41181e7067e397217fc3b111a10a6602980ab0f6606142b9818d03122a941ff82ff0c9a2cb41ef8299165d0bfe1ff83c70156014c86687b3030a163c4808aa505fe24540b888b728d620843bf88250cb223a414689b5073e279433b886e85ff061448841b78746208437486eb0d6219844bf405381561ecc0c2858f12022a9402981b705e60c6c18f82ff108a177c18b891085ff501c17f431786363a34183908f09b223ba179c3e90282061416341b78156014c1f487b30ae615d40c686dd05e60c6c3298b2f05d20a6497c81b7153a10bc7f6807685e702ac02983e90282061455282c7a8ee) (ReplayFast.packedGroup 6 0x112c138800d225a378c38c875125fe00cc6e84099831a0a642da85b1191a0b5c6f0400180a602642728005039602e424c85a327f212dc25684b107b607ac1ec83c703920f9c1f4812301be1884000807d00e62c5c8b3809517da0272039c73303f61cfc824872b00e602fc896800b1b7636d48a88d368003188407a808304ca02bc4fb827f013a1ccc0fd873f0e8641243958073017e44b40008dad1b7625446da41238172124c07a8129010602bc13f83610d3e2e2455740df89ca02e4249847b096e12b4258858f01be04c40a49185058a048c6fe8deb1c26383c7068271061204ca098c49308f603d426b808304ca02bc30389f704fe04c46fe8deb1c26321c7078e0d02ba036c099c4ff0f3104c64228baf104e1bdc2df817d026204cc69f85191be104c606d813118fd05f60be81330a86204a0bec1311b8e31fc69d8dc302ba003206fc4e5017212c425b84ad0b1e16cc31780df029207ec8c282c50e7e41240918daf225a32da091c8450cc21bac41287b70e5a066a06fc49301ea020c13280af0c0e27dc13f80df0066048c0988ee11d2632dc5b88d76826321141538a9a82473b0c7638f791ac9037e6a98e5d1c922dd46d240af8932074c8b38095054608741434099800a072c07a8053096e12c42d183db03d60f9c1f490570c420bbc1ae808103a646349ba8099219235247028a8b04c2411c6f140998e6607ec39f90490e5601cc8968dc080e731f46638c73198201460819150802f077c2d1400580a60014028847b002e236c3d98099015e230c7208f4d02b6037c0d2931f05da076c7e180731995037e0e781dd223a124c24c812307fe06dc6978e411e9a2f8477d8f3d05d20d142818b5f199502be3d988db08f602bc0d282ed02620c740be83f91186188407c8e411b323bec06f836f05863984156826b1cfa3d44753845d05ea474a0bec0590f6504c617683e707d2188418b82ab12760b0c72040af839e02dc057831d0f66236c272805907f218840b7808304ea2a5c1328efd1c8635741c187750e4205f42d68d2f19aa3662057c7b3039e236c1f483e70849026604c81cf23aa026400b8051000a014c05781cf0f66139c272805907f20bd4083871b27463f7c09540af8132073c00b805100a602ba07dced50b6637e2057c47b015e23dc2d485a503c2088a057c0af01f6041c23d8beb0e2e32442d98cc88247058c2684099802e026418e800500a606943d98051016e236c27280590f2204c40db86671186124c061916705ce23c477c8d2d1d4a3ce4282834504d6048a0dbcfdf09a104c618e88db02de02bc10c409983ba0262061cbdb0b662c6a04cc01700a21ecc27283e7000a014c0d280b702de020c0538099015f060c245409987d20f1c8c288db02e2122c1ed82c5118621140db8099061616cc76a40a79eda5104349838a8133230c42281b7061637e200bc05108f6001402985a303ca05fc0ef81e3014e005c66d93970b6e026462c87171989026623d85a30186336c9cb815b056e07ec39f90491cae073c25884e709ca016418f82f5015e0262061cc470e2e32e2057c12b00fa3f7c16982bf01862fcc1568c988133056c1618c0518aa31041b785191255005e2d181e303be06040f290a7034a02dc00b8099015e0fe4140813108a601da098c16f0262020a140d07f03130c94098c28300ed02be0a08901031a0ffc55882a707121e4436786cb067e428c8dc83a08133050423480af07f205bc0a5891720fe199c53f842f087e11342298ebb19762a247c681310312390a00bc0b7034a11a42d181e303be0794853858f02e212c425b84e523ea016404c8d1519723c4470a8f091af203642228519002d029e02985a303c6077c0bf81e500a20014053828122d6362c24f8af925b22ea2140c1cf0b4612c48c2805909ca139c23d830307f20bd41404303860616cc6228717196d0c0e6088717190d0a0623d828085eb04a454b808304f629b2140c12b00fa05247ef82bf0502303c11182f50e2e0ab463f42f597f630546058519068626c2140c5b305021c5c1568c96857f474c22c91ae85032fc460182bf01b20c0c451419b93920ec44ff40a788d2168c0f181df03020794853858f034a02dc0538901028246140cd83f902de086448e907f0cce10ac7d68433085e18ac25e8ebb060a211412385f28433020c53f8281058a21141e783cd13a1066e480818d07fe0a9c1c4838d0d9e1b2c3c890a3048a066c6e785b11b99066e2da85b31ce5029e05b81a508d2168c0ef81e5214e163c0b884d7096212dc27291f500b20c1c1fc809902de2e6454b808314fe09d4544827b058a17f41cd8a21120a33dc1a789ce81330c1c26b83f902de2a5c0418a7f04ea2a2414085fd108a0d3c20083b480b30c7c1ff4051800a014c05388db0f662f340e78107022e0bb40288183031623dc02c80f1095e034c1eb9099239e1a7c0168b4b09d101667208f4d02b6037c3d98ccb0432021c1558a43062e0b4c5cd4051814e00143d98bcd022e0bb40e7810711b6014c04c945317d60bd425a831d03360aac18b805100b22e6a18bced71da616b46fb419b927639047a68d991e82037c28c8947126a0f2c6ac4099814e00143d98bcd022e073c08388db00a6066c8ea8098843324ec7208f4d1996037c0ad8087244207ea04cc2ed03ea0f9c1f486210432)) (q (ReplayFast.packedGroup 6 0x12e40f68991078e41ec1f486ed000a20948c282c50f6e1cb41d64053a0ae457c58a8bd515ea2a64033815b195d01464ba80b1162a2f54529855b00ce48340ad81fb01fa2b5c240873f0ee62eea00bc8ff0b4600365ef8b190b662f62005cb45000300340058001002e07248ea8483120d005e006800127dd003600680010016005c9be9052807b2b3c1b14017801a002c00081c90396005c01e8f171e26385c0ad8051067a04a448381ff0e861ddc0299057016e0e24772838504ca09c48ea80831d72509c48e405380164df2028c0170002026a01ec017001a0724005800101160cf41c4803d1c823d3477d815b03fe1cfc3a1872b0eee0e1413591d51d4e3d447db8050807b002c00681cb002e0004045937d20fa07240939057230a27d4059828d144a28fc5178a3d0d62196403b83930aba1bb44129413277a171451c84bd0c061ab200bc0170002002c006937d039602e482b803d120d005e006800b00020724483937d039602e47e881f1078e0272006c00102e201dc00b800d0172073c09486510172458c27284e714be020c11a87d6801b005c00680730016000482b9053007b0cf47208f4d02b607fc3a183890eee1a5c77d838504d609bc75387511cf9005e006807302e2000402c940d1311002e01e8001012a168c005809303924754a138017018e07ac05789710dbe4cac1dd81910d261a7c0534017812607248ea800b012a168c01e800103da0f6400b805300cb0e2404540539e2238540ad8052802f02542d18093039247540f683e9002d014e70a8cb901b2021a00bc03d012607248ea8621012a168c0f683d9284e072c0058001000a2ac402980870986022c19e801708f6082404880bf03fe1cfc82480c30692019413887471d9d030e6d6912d1961005ea138016817f2ac43108e351c7636847148e05191e37dc5f7844b006a09c486e40938016024a057c4b903d613147918db31e52360478f8519084502765178a25143228fc51e8a0b13c21ae44d7400b812a168c000803d281a002c0e580b90002005a043cdb1197232bc70a4053813a014c71a8e3b1a922a2c2114005a3ea12c40024017947e262433080ae8017168c85381e5002e078c4b88f291c42360465e815b03fe036405f873f0016021c3958c4f22a2069405c8f1f1052346c28193e8815f28bc5128a3f16ce282a04ec0531b4100f601e81c9013a1b7c55290210b4647541ec932b1f160eec0c881ed0d261a7c06380a782560d4403e832507fd027601e81cb0392163c000800d23aa0254a139057017228fc4fa897120fa0b14330828f145e289451e89e10d621c7419789d91ec224fc4128247049e157451d93bd0cc64cec51c409b947e022c4a689f5147a50144f040958b3e003201ec03d01270004853817100ef25344fa828d13ea28fc51e89e10cb2206201ec03d039e01dc094807303ca415c15a8e6508d242fc22a8a5e80ef429c0b8800100e6168ca0682c500b327d44de8a3f06560f3404a403d8126429c0d2805900e6168c0f1817f1f5e00f482b83891b8a029c4dc403d80023ebc0459057007a41fc04d80771431026e8ed85df1f7500f682b80b701160b1450c8077007a198c048c469099e113404885c70f22074a04aca2f127e2892045c08b137902462e3849d23b6025497e408b929a0ec44fa40779a2613fc2808d0e80b306948538001097203d403981e5002e12c449391f520ae139402c8a1900ee0c7c045816f092101de02c84e500ee0c7c0b78a7f12e1022e27f8501063e319c6788d2119c6340c06c8445136501de9a68f1a80e70614006c001120d0016029800c8003000400291d50391014e1c38072801b368471d8d49151638bc714810305d6134c2874001800a014c0e5800111b600341f483f9063a07c447b871b0c4236fc7208d991df60e4c081836f07a2215416980d9248a332a006c005039600043d980f50392003404884b5097601dc0f883ff00b2034c0b4876322be0a4417e827707121b1485b825f004e04aa03bc00107ce00140e5800d0f66014c25a80770906022c18b800107ce188400280530136230c720409b81ca07ec39f872b118601466df8f4d1b3201447a0408b801a00043d984bb096a00140e58053022e11ec24980b91186030c07d91670136022c2d980e51df236f46cb8b751d49022e71e8d4b1c6238ac28c84ff0f4101de3d984bb012203d447b80d305f20bdc03b8dbf1c820c5c6cc8efb02c23a9a03bc7b30186459c82b400d800a00043d9805303de23dc00680590cea36fc7208f4d1996022c655812c801b0f9c0064033806a4062006c1ef091636fc7208ccb0c42022c65580be800300140e580530b4600040f6942509721324260800d006601da04cc0e710a901de0e580eb031100ce05c8d4f20ae10c458b85b717ad003602980050002168c0f6942509721314264800d07fe06340a086c50d9e17e486b803300ee390a019ce3b013200ca03bc80d00ed02666ca83751d4501de2db815b1b1e1e9475040339b2a2d646dd400d83920ffc0b4818d028224040e580eb20ae02e41c486cb0d8a1b3c3c890a30bf20d6c86b812b230a0b1408482a705aa2c8a000c0530b4600140f583db00020f9c1f4818d1562003408b809900663edc03b40999f2e00cc130827900ed00ce04c82c4801b18844b38da11c6a38ec6a48e05191e) (ReplayFast.packedGroup 6 0x3a4090d22528ca2bca056c6370d3a0eac045836c801301940ae807700221a740048921076e0c5c132827f050a038400780ad16222a7c571835123da1124082c85b024102b603b85cb0b9229e423d892104fe09940088035015a0ed425c84b100820f42056c5ad15662de4599874914e1003e032807704f218b431b83b907c60bf41a4400980ca01dc0e18b2507e601940ae801101d209b405683a100122c341a8800e801300442088009244a2bcc1cd921708fe49fc5ae87250e1e360a056c0e906ba22641b4400984da0d74008922515e60e6c004850316f249fc8bc82d080cb0c0c0b4838b015a2cfc3678b1d015a0c0c0de86370d3a0eac367810517260d6c032415b9fa205469088000820b18dc0de922f0c4a4ff2056c303015a06fc36783f916d22d0458e94cb020a05440ad4105820a09d20adc0e102b509d6347869b009647548758a63096a09d20adc011006a0f4a056c303245e05a400884110b92172c2e785cd02b6069c083932d067a475c1ac8edf23f6069434a8b45005a415c0428bc9166a29cc5c78b4908fe02b21acc3030352056e1818011082218d431283c9094a056c8fd901d03960d6417ccfd102a2415c0088b1517922bd4539847f2599056e367839f060648bc1e486cf03822c740338d630c6e1a741d5835d0712532c1fc808b2452056c17c43c98022104436783c91dbe100680e83e1a0ae2f8a1e4c1bf06050e6e59985b716610d6e5f185b317b90c0e3678b1d07f20d6c1cd83c900ce1b3c008803506060e3ca658a9507a7484402183d285ef173c2e6858d05ee2a721e9c48107a30b6480c43c987920fbc0e443c987360d6c1f781c507f2125c2c680f50c6e1a741d5838923de0e34a65838f002200d434d862505962fa48af80bb087e1174543802107ce41a4891909f00b60e1480c8b04876b004455c8bd915ee0ed453b40e180ce2c040708a58876b140c2a5434992e20d221b7c0110b921a545a2896101fa415c1b78bd484e3415c13843ada44e3ec40d680a687370fe41cd43a3802248f492b8aee874349a452c439b86ba03a436794cb24560e6c1cfd22d16390e6e914836884fb004420886250b9e09f487940e980ce2c340748b0087170e2499643878022172443b8881082a222a16cc2d900210e160f680048707004401a86fd20b641045868ae3258229621bac01108222c149c58a65259a2ba217cc011006a081482d874105f241045308b5d107e2b920adcb0502b62e321b7d06115690db60088b8d1552488c574436986b6004401a85f520b61f2c58883510aa10c1657f826b160509b618294c104da2c9a0a8c9c702a105760ae8aed16210106023804115250d76008844708922f121add24724b1004e0088bd517922ad40098a7286a300442089206869300445ce8aab24462baa19fc011006a1bfc3bd838516a2530c7ec4319a07a06248284317892e5242184c92100ed05760ae815b16050c16a608b5082a32c440a88ac0808701140218ac28607532c91542f984da09a459042f780de01a427442f592c625a20a7c2f51606053c56042f5829a056456342ed8ea23ac412d42eb808a01046408c9d0b6e327a174cdff06e6376a173c27917d90b6622084491771091622c8fe304890b5e18d9244843b021c8e9419394ba064c01641ff843a07fa15bc2b71a0a35d41b98e9085ab33ec75583471c990ade682836f06da355a15acddf1aba35c20aac15502b242420aace0502aa33a210ec2d5043908267488eb305ae32ca0edd1330412076a159c4b503e901ce31e80728547470c52e83a9086a4bd214cc02d1502518a140c6830d1214e213bc99120021abc9d0427587c214d2138c011156a2bd49118bd480e71e6c0398151199d097e138825f1e8d09c622584471e75097e2248f3684a715542a98082847b34f46a042239cb233bc1a18d00843b0b6464d42198896153a104c5ad0b5638420ffce81194507ae32885ea83cb113c97241e1844e192c15941dfa17230ea0eec5951ed2513a0edcf0f0b6e385a0e9cf81203d06de35486092145066e2788566832b1ae428b418d8cca4dda0c4d03f110505f633184330c0a4dda0b1c1630221058611d94a082830f3c86841358cc64ce2099c823104243c44c74131832a470c595412d8d46017a091c32f23563e0a08bc6bb0d524692081c1ed097207c207dc3db274503ae1ec83ba81cb1ae4197880a81bf198c99d40d993b23d8c1cf40c3895628fa05fc62d09021352057c25305f501ce31e879b19cd00be0178271055601ca053c0110822421204ec3c9143d026e688906b0591025613e823c8127349477983451e19024644b8e551d75021e816829123e101ce074807309b23f6203bc6870d1e1b52002c00511a101ce07482711f31016614e846e80a722242c4887e80a3132c98084cc802f26ac2a189b0801b2d2c8b7400b84da0f4a002c8b7076223a2000c00b000200442088b47000a003401b81c90396005c0298edf29261204529855b024e016c0458b8d160a2e1c565813515d1005e00880350b96173c05a897501622c545ea8a530ab6019c0ad8449024a2b5c3c992910a3209945dd825f14a2109a006c01111fe168c5ef8bd909fe2862002c001168e002c0088411002e00dc0e481cb00a2014ca498a530ab6049c461800d1186005ca13801108223b7c0eb85c90b96))) (q (q (ReplayFast.packedGroup 6 0x173c02280b904850116004800f003a017492f804480bb00442088f76808b004420880090d0e001c3668c8b10ce0044208924d01d200d458e8d6d17010076022801d000e1b349418f891ece0f8200ec00f0c4a011400386d10d9a004401a84110d3a173c074924d00ba007419e836100d64ee4879922b00da02145a281cb20ae1fd458a8b7b150e35b2042c011006a457c5a28a8720ae2c546b68b7a80d734440d28400803b017400386cd0022104492680e9008a1b4401a868719163f4400e8b4520ae2c549488ad680bb001c366800f008a1b4434e85c906c6017400f8065968a0f8202ec00f000e189402e8045808a001c2c6928305ee3d947c44045800e1b340088411001e1b4431b86250b9e01140d481bf0b1a0b3403290f31eca3dca032c69d0d0e1a6c347938124020044208924d01d200d41b0826d163a3f440a7921320310116007869d000e1b441b1868f0d3617242e785cd0d0e163402282430482007c68880b11ee62a74638852d27010116003800f0b1a189431b82cb008a1d342c6800f00c614a40e2404580d60114031c5cf0b9a163454e81c480bb073c31b82cb008b457c114400f800e10b402e845b00ca003a017c067029e00ba007c00f000e017422d8045085a01ac2ab816500c61eba032c16b0aad018e00884111dba06aca498c7080bb003c02280070022104476f842d00d61eba007c00f17c601160e083f3038603842e585cd000e011421694590d9a1b8c22d800900221044343820119162c74009855702ca484c017404587e6004420880e9001e172c2e680070d0e002421694590402322c58e8045008e2f02022c01300670044208924d0065004e0a98159154d003e366800680131b44003c011082217242e785cd00ca01dc0ae80070012041c3fa800f008a24840098edf23f61a540d28a9d14a6037482b8085162a2f24539921b255d011634e807d04fe0d849964013801206a4003400f8012069c0034009800e019403b801108221894004800f002647ec490845d00da01e458783dd02a1004e032800f00ee1a741b1920924be0024003815d0c6e172431285cb0b9e17340098921076e0c5c036826504f229e416580e108f62a745a3803707fe0f1c0eb805d008a164c45a4045969a29dc55c8b3702ce011410a80631f31017603b892104f209941db84d70b92163c25c84b1150e0b6419f908b00a9004e00483ad000d003e004800700ca01dc00884110c4a06bc00791fa8013001c03280770d3a00241b1920924be218401b88ce8013001c03281af00ee004420886250012003e490845d00f20d4a004c011082217241ae8edf06de1a54009803708fa23b2003c06500ee1a740038009124201b413f800f06c2056c00780070391003e0328077000e002449080110822189403c845d161e003c0de806500ee0024490827f00ba040403b892104fe0edc00885b315662de45998b610a0a0d1c56e405d80ca01dc004892104fe001c0088bd516f62cd455a850315a5003e0088411000e1894004806500ee248403c845d161e06f40328077001224841db800e8013001c80e806500ee004420885c90b9e0d7476f91fb00ba255422980410012072c82b911b162a2dec59a80671365017600885c9000e47ec2088edf0d2a4074032815d01d2002482b8bd5162a2f2410280010e8614443e48218801300241e0800723f600442088edf038e407417c4009800e47ec00884111dbe40740de8270800f01940ae8077002200d434e8007015a002449083b7062e01f4132827904fe03841b08fd10256484402180fd09020b642fa8731005e2b041f88b10805f00cc00840098c6e1a7405683ab000e019403b8011082218d42e486250b9e00bc4aa845300ba48dc08e84a507420414855836107d20b940048b0d15c6531423f83931339002600884110c6a18942528af3073600241c982ad04de485c4984105874200441ae82a5020a2c445868ae31616495c04484030e1a1c4c3d185432555041615283a102ba019c7e283a2808301044508b3c80bb18dc34e80ad0756001c032815d00ee17242e781bf00ba42ac1b0808b06e901760328007015a00bc0df8077102a057492d812714c62284082805d060a0a9431b869d075608143a083e9063641044b883a314cd04160328077005e25542298815000e02b40df925b024e298c4508b3d054a0d740ae8011020a2c3452c80e3246904160328077005e25542298815000e02b40df925b024e298c4508b3d0022057401a8067176d00be1ae86370d3a02b4003806502ba01dc2e486250b9e041491b811d059a0e84855836104da00245868b03298a2bf47d58b01106e00ba004c35d0b823f44004411d837e001a082c065015a03a41ae800702ba01dc00884110c6e1a742e486250b9e3ddc0df82cd21560d841368383107a21e442f94c3298e0d0c9c540ad8382001a004cad10b6e2b52003c06500ee002400383170389001e082806500ee1a741b1920924be18dc1d5800707d202b41729237023a2b8c1a88393133d04760338120800f019403b869d06c6482492f815d054a26f40038101953e0d445818ad315f9001e1ae8011006a019c9128af30736040408e87250e421d3c003826f24c1001e00386fc820b0d7403280770d3a0d8c904925f01d209b4082827510be0da2082cb11153e2b8c1a8810484eb) (ReplayFast.packedGroup 6 0x42635890730b2e13c428f4105852e2732080c75905164cd207ed0c317a103e652b9017005903de9df81f081eb08bc1b040ef8d52180c32785fe81d30f0c5bf40e187720f5c81090c1239e061c0c583151245037640187d5104e51aa067c3e507da0e92003c007048902fe0038162815b001c8e340a7800e044204fc0071fd50216003841680ef001c5b9406f800e218a036c0070ea901ae003940280d3001c9b14067800e0512032c00721fd018e003811280bb001c942405b800e043a022c0070919010e00381088083001c350403f8cb21974524403788e64d7201ad1cf032500ce5898bb30cc22302017d07b1fc9008e2cb819a803f0e440c4401d8a46043200cc6dd1c59004e011909a80231a7c19a400f9316241a004c6a30bb5001e00884110c4a002403780690026006458780130012013400786d10d9a00dc02786e3000e012c037819f203a3fcc292851115ea14fc5bd4019801e00740044013801e0024026804b000e1a742e481b50da21b340dd8363003e497c42c839715bd003e004804f0096001c00882d90026003c0d8819f203a14945ea8bbb15ae153455a400f8026004420880090c6a1894254800e80270024036802f00260c22007c84b009e012c00885c9070e1a5402988f280130024366800f168a001c105809e80130024312800f000e006407b8011082218b431b869d168e004c03b8921076e117413c827f161e0d840d8925f04160fac17e88bb17062d545b7921f18da2aaa007c013000e06d4004869d06c606e492d8b47001e1b3401a8b92801f004c00380190012004431686370d3a01dc4908317076e09e413f8361168e068c0da925f001e0fac17e88bb17062d545b78b9d05722aaa00cc019168a00442088edf00661b341f0401980122d1c003803307fa001c0dc81b50c6e1a742e486250b9e0b3436883630486006401ac00704160012019c009000e004c0178b47168a0ff400884111dbe1894003863707d6415c5cf8bd5171e2f245bd8b6305722ad40d8819d14e60b3457a82ab08fe0e4c498402f80121a740098007036a0d8c0dc80a700ee482492f80110b9226ac4d384151381006634e836324b6029c008841116a62aa45948a6527160aa45b6401387f6001a007c68f0c6a18dc2e7907914a631c454281d503b202fa004c3f5000f002400386cd001e013401b804f0dc600fc025802f1639003e00386cd0012004c0078011082218d434e85c90c4a173c019801906c2446c25480648033003c3128033000e00640b580130022104431b869d24762d1401a845b01f21c7c58781a50756524c403855b07d229fc08180d3070a1c6c5c74035802600cc00c8007168a48ec36680090022104476f924d006a3f4482b805b162a2b5c6b792908067001c00c816b0d9a0024009800f0a82004401a84110d1e1a6c31b869d0b961a1c2c081a9075606fc019836110fa09eca538a63134a2284077924d014e094c5a1858d23aa01049c0805b029e163c1f4831b03ae2e944c889710156209c37b85bb203200de5c0826b169d00ce00c80071fa2004c36693310042003c0df925b0c6e1a740d483ab02d600cc22d80f917260fa453f810301a60e12019c013001221ac021923b000e1b34834814f00b600cc58e40198012004c42b869d06ca003c00c8045039218dc003871f100e2d1c3668b93006e0012022c0090026215c00386cd001e006438f849708b6497c34e8365168e071401b83e9008a155453f88bb1749011600780130012001c36680190e3e125c42b869d06ca497c0e280370b161c8c2d18be6803300240098857001e497c00386cd0022104431b86250b96173c92680191dbe2d140e48afb039e25d41ee82a51f662cd40aa8b4900b6099a00cc011082218d43128045094a00240098857001e001c31686370b16201c00c815f154618d47b98fa701e501160038013001e1a3c34d869d0b9e1734343858d00c62a749c082290b3e0b5c8af401d809208a200cc0b3035a31c2009c00f0d3a0074022800900260d8c1b08011082217242e7883b2926049c11f806d14a5004e00e80450b92173c02e80090026011400e801108223b7c76e80f5000e003c3668be3034a40742e59331097a0064143824707fe0f1ca4b81d68027011400e85c90b9e004c02ec83b0485004e008841100121a1c00386cd1916003c0228be300262a7c5818b050a0a316a009c00f003a011400480110822001c36681d707fe0f1c92f8be31dbe3b7407a85cb002607241ee805d048e0134293949709790176033801108221a1c6458287008601742d4886900ce004401a85cb0b9a149c01b82530b4651645be86e31ad9011600e800f000e0044208862d0c6e1a7431285cf008a125c16680090d9a01ac1b18361035243cc1d5806d024e298c52984b507fe12e423a80cf07bd01ae00386cd001e002400e8045092e11ec58e8b69172601ac7e8814f14f60aac161406b803a011424b800f01c2002400386cd002210443438c8b0b9e18dc31282cd0b92090c92f81c50b162c7400984d70b0215041ff83c703ae219c02e806b13862722035c1d70d1e1a6c2c787230b26526c01b88cc80bb004401a85c91352104c4dd4045803a003c00884110d3a011402e8f7706c50176022801d014e001c369805d017209f202ec00f0022104434e8f7706cd011600e80a70b92)) (q (ReplayFast.packedGroup 6 0x1b2403b427d948e007c51b42238ca206f417f90be826f04dc2f341e191960f2c46941778416241a038c2b500e1046e1118d0c81c7196c32b8992815302e41648b95272a11540e040719d320ad46c083731dd1019622d8ff280bf49cc2d140578a06387a01cc5a108764f7c9908162806b064401a401f8072007c02b806d140100e64ac803900be52e4526405f939625643258039149a265c32d9345220900e600f8a010dbe272c51084ef0ba224a402b85c30db201944ac89eb065200e45259105209e4d0a01cc6df00ca256427785c30db244143f391b7145a4f7c48a401f9396293400f839114421744494805708f621144ac832b09de170c36c80a90efa1c148d0805f0eae1dbc01c837113d5017e054877d234213bc2e1832b0db21c1414682270c860784038927d00be1c443c783d5236e1adc5168a4b122a4f7c4cb40a98fce441200fc0570ca2288427785c30db224544e5832b21c20f0c4cb828f147e160c00f875f0fe602a40b880e30f021e144c787d521f648142c78a2d209e09f452540e3a1c2265c40289ea815328fc526820b0786272c05c85d11252170c0e281190152168451691190f6a46dc4f540a98172082c1e181c51fa243844cb865b0ba203dc0f783c7017a27ac1708fcd060e292c80682c901d21aec14991d0803f288451f858304160f0c02b90e113960cac05c865109de174449487830f721f4c00f81c502323f4488c850d0a1628b420885410b424e6c97792fa803f05c400f920a8113119423386ee80bf02a41d8808908ce0a8202bca1301c6272c35285c30db2118c51084ef091210542c387ad268e3f5c02b87e70fda402c3dd8d07115a022408d805f0a261454202870506560cb445786f080bf28844e580e309de4d1c2c380570d4a118c02f84d908963f5c3f687bb0552153c2cc87c481c7288450984ef13961a942e186d908c6161c3d693471fae015c02f87e70fda112c2d5900b0f76341c45682a90112046c07187cb0e7a153c28a94b302ed038e07187b109c50aa62778587082a22b40ab8506854313bc146832b0eda0e743c187850fd61f547af85050ac90506185814083170a840c583a8853319542c19110852f13cc9e380488517198c3d54287a6a2072a021c04300c60712142cfa30ca90a0679288951c4509fe14084b10a75027e04f8e031c0216ac703425384a6075213ecfff220e4f7c0b1875105ce02d41674279808604aa077c6bb01dd09d60c2811c84e31dc47c142398c1608e497e424382ca090a042c165010909be197839882df010c9c24049809205ba036c04900d90476024811c820b012408240f9809203e2070c04901c100d60248034807b012401e42538092094a136c04905310246024809084d7012418f40018092000200cc0490031099e024848484cb012474a40118092004212ac0491eb509460248b8a848b0124610406f809201ba121c049134908fe0248476840f0124103423d80921862117c049167508ae0248b3884530124436421980922cb210bc049161104fe024813e823f012408f421580921ab2102c04904a108060248abc83bf012455241d980922a720ebc049151d07560248a8483a7012453f41c18092297a0dfc04914ad06f60248a54834b012440f402d809200b2041c0490105035e0248790819f033c6ec82e8819f08f46a1409f813e033c77a405380a63cac2db8f2480a716b4783404f9e462254710404da0ba13643e6404b8cb24232024c04b1136012406b88b109ae14944448fc91155012e027888e8093013448380490096082c0c2859f03dd013645881a50b2a1ac406b804d09ae227c32e88890a8606ac0298f75106506ee3219430834b013c0dd81a5105506ee027859f105506b62c984a70b710696024804b041650b2027c1a50f8e226c027804b034a14dc2a088b101ae135c4498593009a227c29281d283573e04372404d8cc6013c02690ec82ab19240aa419b90ba0ea206bc89b1156148c45886591112066c029887f0c8a13647e4888f01ae167441940d790fe226c02988891162148c2c78049009616344498833198a363ca2584ef090e082c35980d71ab238d20cdc523009e01247cb907f113e214c0cd859f1065066e444819b034b1684419419b912622c42c7901f104e1abc44d888f1ffa044a0c9c3c3221906263268096830f072ca0081ce82df1aac557804082cf3ae475a85ad1bd5058e9d78fff087605f412a8bcf027641b20afc43b2161057612787651d35056e35386b482ab13bc23190ac829f164c3e988250456157a02cc0b300b1008e231802282930d348a3880e81ab0d5402040cf8b6e3be204fc5af0b5a3bc2036c3bd00da403c1f491ce80db403c1de8aa1017219440aa82950dbe44f406a809f02b60c6c0c1818b00da1d2c016841d094a12a40af81a90346033c0a4868902b9052620e8651094a11ec15285e3152e11c425b814911fe40240b7814f189230c46038bf92096310a0a7c14f058632420afc69f02bb12cc298415ba01e0fa47be41558672061c84e41458d6e05120a8cf95042e3f4c9bb414f8e3e11ec38b41458cbe093c2f841278df21a02090c9f312920ec44db40698d7a01a208ec4f308ee3fc2089c5430b060262088c2bf23a609ec9d6410f8b26077a04cc7d50dee1f0c90285bb0b72026480a40f5866603d2086c7511a4d) (ReplayFast.packedGroup 6 0x130409f869f219e371410e8005920e01d448a898b2632237c474803f116e00149f340759e5e0b3c0f088c88027114422d937d098e23fc82b80131e59012631c90872939003e01e81b907f60fac22d845108ae082c92290d9010205f410582612106003a01ec20b122a084410583eb08b611441fa803d014600c40e683fb07fa117c22b80750ad21b0c36486dd008205f4042808100923e7409840a3a042066a024c03107ea07340fc854107f60ff410583eb08be116c22b821100ea00f42b4856b20ee05f42c786dd0b021b243618451010203a41af88bd009241ec078885d01ee028c41380bd0dee16ec4c489e113ea28ec127881a81d301cc65282c9011616ec3ed881d203e042a01ec20b07f60fac1fa83fd0062117c22d8457042201d436e808508a20204117803d08e605f41158037293a0974074800502630adc46f4075839a02042d188ff0b1a06dc1338075201a3b340028f18821727f44e283b112a503de4c880aa81e3300499740e58b26126a06dc4ed09de23ec8d8890281a716340c340c9838a125c0e440b589ca4de2012c025211102be9488378815b170c072408f8cc65262043c67d0cf21fda03dc6470d664342039c04123ba42d42f4407196ca03da035c4ed1409019e1ed89e280b7002c36a403383a602bc09e4031836206d45df80310d9a0fec105931f033a06d40d983eb00661a7c08593311fe60d842288151001f07e40bb800f00e2235c47088dd03ba236202bcbe5147d008600780208067017c2bc88ff0cea3d42018c065093d008676280710cd60bd200dcbbf034d00364ff832f13d1002e1c483ef0dba156436286cb0da21b3c1f383fb07f20e3c1c6800b0036019c23982db000215b42b480ad006201cc0108391239e065c0cc90131efa0ea412d802d216a18cc48381c5001a491455884cf05d64a3412f9129118a09440bd873b0e721c043a081fb1f4900861c780310dba0e3c03382db000215b42c7837d0b1607140198027064e163c1c6837d0042091c7ce91b5031a1314047800511be245404388e8804304d4010924522be0a44168402185f60082019c32706764784110813505a24914010c8c503fe008446f89150066208c3b8934b1f0500c636e82788043001415782c68037167c005c3f907f60f9c36286cb0016061409886dd03e207cc02d80bf00d23fc48d6801b22d2457c07b400b871e0fec1f386dd0d8a1b2c3688067226e0004010869f0ae20e9c005801391be24541e588e880171b741c786cb00ce1b44362913700420fec000857107ce1a7c1d3816f00620b4c4838073038a15bc1c683f90d9e0b2c05a80c922de125c227866702fa3e14009915f055a0a9403582130016015c705400b801639c202bcdcb1a860d2c0a4403187ce0fec48386d100e6071400086cf248a04dc8b78455089e10fc0be892721ae0b1c05a8031019201ec02b941101b503261fc83e70fca3af42d68ec080af01ec02b40b59a3234742d68ce080af34cc02b407b84d23a7202bc0312822054c02b8e1880430fec36886c50dba0e3c3658067071a0fe41f386cf015a02d4064807b226e0004122858b278e034c0788021120e04de16382ca80431b74239844f0042442c84b40f1a16a02ec0028136808702ec02140c9848a0bdc0be94191a8a0764110932e816b1b7405686c50d960e341fc83e701ae02d406486dd05f6087c14d847300420cea05ac0d70dba02b41fd86d10d8a0e3c3658067226e00041c683f90d9e02d410d90b50ea24ad494680f1158a11cc8b7848f16fe460a078d24501e22dfc68584ca816b035c36e83fb0da21b141c786cb00ce0fe41f386cf226e0004122858b02ce02d41648004816b02d40024167826e0bbc0ed8906826f0b2478282f312e204dc459816685ef1b7427c8db885d324042b681da82a7054c38142cf859e33d20f1c1e329990b9e21b802c809b160c2a1859100990b963de87bf0f9e208c40886170a350b86331937682af168407c415382a6055c70f42db8b364dea16bc165014d039627686a301c904fe2398667027d094612882d685171aec14542cd8d5e434214ed4831ffd044ea27882709e21ac432c85930d4e160c613811283771abc88290750ff506061e5930b1ec61f8a065cfd7232e06ea02cc18101960162010c0270042018c0d240e18b1e0382104c2bd01e5064e32880b90786072c0e6820f07fa084405481931a1612a422a8083046a08dc93d411d8d7a04720ffc1ff0411085643e821481ab1aac06a425984b200b20d3c1a7059909464248da705b631e209ec13d0cce0944180852f0a660a740ea42d989ae0dfc2d785ab19cd0afe15f859512f903f607e842885af21246d542d185f612fc17e429b84b63f4c14d42cf9cce397c1a58ee2859b06a4000416982d24cb2140ca3f2976284a027c04f0502169c2d48e1c819f033c6ad85b500e10b2e0298e1f2592388a161c1d307fd0afe4c385911305036e06d8c888573150c35885931f0e04243de861728710ad6186830f0be90ab62b481a485530c6444142238172088a072c6db01c90a5e36e829685471b6c37d41558b0e0552070d10301c1021e359808685430cc419b428b80560a2a0a8c27302a10066355801884ef168415141338bda09da091c4ef0265021e1e5812280d701ac04342938db21852037c1bd00dd06fe0df85f680ef)))) (q (q (q (ReplayFast.packedGroup 6 0x278432386590166279c066900113ca20943ac875f0f6e51a4a1189d30e2e0ac49b940b38d561aec14e81350daa3dcc08640af802a0f1c1ed83d901be022403d91bd104a1edc057872d127102be1e380df237a20943db801507b6022403d80b3015e03ae3968940816746f441287b70e5a2532057c015078e0f6c06f808900f646f4412875f0cb220843bf906f223e4b6c41187bf0f6e1acc19e80af0ab2006439683b3128a1e242ca873702f24012057d1bd104a1edc057872d129102be8de88210f9e1acc2c984ef0b06157c30890d080f7246c03d896a8113037c32c801504160f641ed83c7067a02244b9891b12d625e4426885106260c4414686b3237a4f9c19789891032208c15582a702e21dc43df80eb01da260400c86bd130a164c9ee84ef01ba16843518977131a03c4057810f183a374c2a080b304660752078c4ef0a92136c0d640af9ada02ba076c59521963f2480284db252103ae2c0857b0589022600a83d9061624e41e380df002a0c2c49691bd10421dfc3e788230ee21acc187833d25b60cbc8379417128225341d98789011200644a2897b1eea24f2044d049108225344a086b3129246142c984ef02e6157c89680890496206a06fc01507b6265c05483c7002a0f6450086db12b227ac510832f01d6037c00c8a3709de0a7452585c50d6e049c9b640df81d627ac197864714421b6c51686b909da037c52385c30a3a1c1a075ca210d46291c06fc9eb1ea6091c12780df149503860a28a4a81b74f9c4f040a9a9722562042c0852919008e358854305ca405200ac91511be1acc011800d11d20f2c7f388250f6e241c05488df122a008c47483cb002a234448388f50d7e240c359800d1fce20843bf91a1116e43842c5819327fe231200ac8f50046245446f86b3001a23a41e58fe7104a1edc48380150153468c477401581b6231448a88df0d66008c00688e907963f9c410877f0f9e20943db890701c2242c3269199116e191c4da942102e2135c2348667023e240c840871b09de05d40b9855f08ca005447d8fa7085602a200ac91511be1acc011800d11d20f2c7f388250fe620c4416851102be243ca4b85ef049a005495540e1922a237c3598023001a23a41e58fe71042208c19785c30d4602b499488fb279e240a06dc91511be1acc011800d11d20f2c7f38823104a0cbc36b82d301c23ff448781611216170c35180db1015008e00680eb1206245446f86b3120e008c468832911ea1a9c1494023922a237c0759081200e20943f9802311de1b7c1c890e328ea038414a86511f9a3ea448740eb804608f447740e1918a1edc39688b68047003448384d901c2008c322891511be0ee48118217118a163c1e7805481c3003448a847b1206118c4838675029e03563db91a28047245446f86b302e2063c4818023118a0f3c9d288210f9e341c47a402391be00340b8818f122a240c01188fb0cb21acc47a80e11fe903261ec938304160ee499583270d260ce4074800d01aa0f640c1829f03160ea431986df04ee07540ab80c700ee032494140d593120afc1628985132e25ac4af89790d66048c803401b833a006a066c643059902a62c182b881470f0c054405d8b42017204ec5710559026e351815480eb196480088250f6e1d7c16f861305ba02f41699391026501c635e825280bb4f7c0b1401d81aa026a00cc185023900364888019149a27a407583c707b626543309471104a1fcc41080ed00ea28d451e86550faa1acc006801d143e0274277855f0c364ca43518a4502be028a00cca4d01da11ac00e8a4d1222082c07689ff147a03ac03a8a350caa1f5400c842d0aaa154c3688a1f013a0ffc27790fb0ea60c1c0e9855f02e220944ca861704061d7c05e911e803329340758019122200745268a3d00ea28d432a87d5041603b40758a1f013a43ec3c68171142216847b78ba3063a0b2c00781f309ca09ac24a8497019a0174132807081db244451e8075146a060c4f4902119fe26544e48a4d079e1afc50f40eb80ea50ac526407592224f8400ec9e9149a01d4488910300ea24440c18a2b01da28d42cb84f10dae1ae44ca8661079e1bb441183d901d60ee499589c9064e079c52282a1003a2922076c075122203a61ec82548143002c1ff4075945629344ff83cb00ea284451e8965146a2444050882510461fcc3df85950d72287c7c380ad0856291445390b1132a028e7e68a488143293451e8595205627fa042c0ad104501d651e8a4d145611ec4ff800d00ea287c35c859507961ba441386f710461efc3b888250fe622944548543015a40147c390cb0b722914097842b01ce110c8588a4909c24254124837680eb24447ba809c80c70dfc16c8d230b5a339202fc2151d9901460d48146809305ac5a1403f84f6082201ec57b20ad00de0828b768063291c4ac82271395008635986b113b500760ad8a1e803327a41d783c30772255c0c089fe80274f8c4fa400f827607c2002c16d0aae05f41058907001e068c0cf872907f60fac0d086c90d8607441fe821108b611440408031000a004c43982610041001636486c308a2115c22f8081210e168c00c8573031e01cc6528004802703b40318051006e00748e780a0801f0ff4108845b08a20fac105803107f60fd401e81b9001e1e9c22f84510d8642dc7fc8457097e012400985a300be) (ReplayFast.packedGroup 6 0x115c204939308424acc5df809321863e9c01281fd22ea00fc47240258d3229f41e08db88013000c7c4806920ae163402d80050d861b343648f73004a002434f808900f20fdc07f807306ae416453e4089882a3cfa012c6271762178c20a807880130024001806920ae163402d80050da21b0c36686c91f123dcc83e8541021e13ac0128089012e05c404d807907ee03fc066832528c1026e3ca875b0d62288a04bc09701760f0c0fe82bd039240cc03b40978396071c1e08076811313ac00480031f124a0c034905700b61b0c36686c920fa15040448fa7216e18a483d85e30f2a01e2044cf891ee600144d0840d022a02bca1285a28013000c7c4928300d2415c2c6805b000a1b4436186cd0d923dcc2a0867f064e0224112800900f2024c07f85e30c4e18a408780cd078221f41ff840d1f4e0c92049d0570b1a115c20492b301fa3e9c1548ba081130c9c04492fd07ee189c22b80fc81131b446b7867f1f124a0c02d8541272601e420a80091c863bbc78e8f3501ce0d041b584d9070101a600286dd00d21b2436180150b3e061416b81f080f3289c4bd8a3880d300541e386dd000a15041ed859f273a448c0c283d926fa016c34484eb0d2213e42c082d7084250b405e800d00061b5c32c86cd00d225ec35889f5131227847f2832f104a1e543af8a3928d203fc4a640698dae276c4f88981237a0cbc35988250f2a1d7c513946901fe2512032c0d103ee07b48a480651f4d018e5d682bb005a05fc0e240578b3e0052027c0db1299013627785930b060a12021c9bd019e266200cd07b2315004650d864305e1002e06489728007013402d8a3f00060a0400a8a3708c61364510800b02be0272005ca010c8a292c71b86570b8a1b6c40087ff0ff20a8c058400380064f840058e531eca3f7416d400ba7a228fc001859b27c21af400584f32692027c29a90eb00c611cc2bf93b305d20d144e58435052d000e08e8a3f009a015c2a985550d7a000c02d84d90da21b2400889cb0032034c2c682ef179609e404940198032163c0088a3f0d921b340268a210d7a016c26c84f305ee10840218a47019646c45254043a78e1b7403985e9012e08b431481d9034900660088a3f0d921b340268a2100ae1af4001854100b613642dc87e10fba02243e78803146e1b74279806905ee246421080ff00e617a403c80431a8d004651f86c90d9a013451080570d7a150402d84d9002243a400c85b90fba1f3c4018a3704ea005200cc04d147e163c36885530aaa000c00a807b0032037c1ff858d05521c7c02740119442015c2a0805b09b2291c9c98089082a1a8c065809b0f721f842838a4b146e16e427590f50b1e08fc9e38010813b04b452340898fd63f5c523404d813a03e400a8a2d009a06144f586b914020cbc51f86db00b6015c510854309da1e54523808922460aa44cb80a90d2213e4070817d2162180c7fb9334813b28fc00a8a2d009a04c40c289eb0d72280419786db00b6015c510854309da15ec8918473175a1e54344869f013a291c8bb8d8901de4f6a098c015145a01340c2808881f328b40268015030a28041478089132d013602d8a3f009a28da058c28d132e50344ac404d809a288202dc05b1425029e0c186df0772082c08f932b1ef60f64241917f0d161a4c19c818b075207cc05381bf0c661cbc07c405b80b6282a035ccff0029016e4e9806b001a016c0588a09134e1afc502406b80620f2c4f6405b801a016ca1b805b0d7a274c09d8ffd12ee408c4f683cb224210ac2cd91b280b702c44d38a0700b6283c0988a0480b71aec03586a90c0604ec02d406b9416513c41180b1134e274c36b8a0d00d6065209dc541141602c44d386d7140a04ec507813d140e1654358944f09da208c3df87a90856274c8588195141904f64d38a050d4e282c32c91b120ae28242778593184e274a09dc0b1134e28143538a0b0d5e04c450389d306520a4c504813789e6448c00a41318d5e171450586d7289e13b4410880913a502c61e0838910fa281409b80f502624d3c50680b10d2e0052058c9d30d6625dc3738ffd079e209450790d10fd60c1c2eb828b044a00b405882c8826f0e244e98e8d127a0f04359813312ee438c4f683cb21a20c1c09ad445002904ce3598140826346640b089d312ee3ff4507412f944250144f741278dca407c35989e682170c6c1ed80a080630ee400683c7023a473c0858f7d0776025408f8015019200c449683cf12b1025604a930307fd00c609383c7239e047c0858f7d07760e9c00a80e901920ea4319862b0d261a2c2f281310e9617ec09789eb1496272c52380310d4a1f62098c3c702160ea431583a70d16049c2f2811f023a0eec00a80c901d218cc34983ff157e17ec13e812f879e279c4f0899913be27942c981ba824f047c08e810b078e3df41dd8015017e1b3c1ff40bf9fbe2474744828303da03cc9df40a7814e02fc7ef83fe823f440c00a411d84160052087c6c30d920102086c2310431042e0c1801481ef3dec00a40ed943627bc53589aa81bf0f6c161401d8c760072059c0b31f3d03360398f55256902ce21b8258815f07c400a408981a2199c2cf91d9224611cc4538ff103ca394c27d814303dd01ee00a83c707b60f6406f808907ce01ec1e080af125a2744146864701663fa486886b10d5e276c7ff89e68167)) (q (ReplayFast.packedGroup 6 0x1d7c009820b0cb2017c00e8e2300a61b34798405f8d7a0fa4004895f06f64db427a84f7124a00de05c803680bb082c05b80c709ce50a41f481f280af015c35789e680b3168433188f900b9015e2c185930416048c14989990d460e2400489e507fe07cc007864d036e08e44844051802609bc1cc867b209a00641e085a100123c0a020c0010056196432280410025010e2ac913509de2852020c4630dae164c3c68e6312f227bc1478086805700c41544007a09a001c1cc401d89ae09ac29e866c80131af41f4820b071201ec43e80b90ca2075c5bb81c509ea0072000c0410066004ca0683db023e196400083af07820fcc02b804f08f2502c49c4001808600241c783db281a01042ac80330056045c022807d0026164c02c80d1041619641ff8001060e01441068ecd0272013c35990070096209426b87b720fe467c1734057808200cc00983db023e19641d783c107e611e4144804f1fb604bc4f881131345013e4ed89d502262662024c0130ab216042c19185000227bc73489d4808b15640224043801201f402080330026164ca0685590086011632391850089010e32c8033015620943db804300cd011632c86110c8e42a44a24043860e0bc2004c0410066004c2c9940d0cb2002418381d302fa06dc055908b233500664ed8bd3013100261ed8009010205f44f140098416010402183db275a23f4019801301a2503432c808301ae27dc12b8273288a4bf4004908b09ae00643344043816e139c062403381a2199c1ed820b0b4227ec0fa88f9016a00cc04140418cb2016c02093df1ede004c0b885930ac61bd4093404180b6118ca068e8d023e19640098585215201044f8828d1289010623186d70b26161404390a91cc6276c1e589f0801311a4004907e8033164c00c87fe807b160401e80278172009c2c0807d0102006c19080a3046e0104095811d11c9010632880b90786342c76484a8804f02e41e185810082009c0218045039e041c0e540458ca202e41e1821107fa020c685841f0951010e1078042804f010401380b90786006c2c081eb04820ff40518043824a073a020c0b90786160402083fd0396073c191801b00da19440c38fd1025605a4000807f00862c3c7b3827f28ae01142e9927900e20a1a022c41d0bc2041440340438ca202e41318b9527ee0432020c6510172006c2c08d0b006e522c0f5401b80860f142c08389004a415c07a887d0172194411185d300360efc47281cd040e024200dc3c5071203d443e8223004a194405c81bd095235a43558129014607041ab8235201a020c31d82110082072c35e801a808711cc2c0838900ae0812017c3af07fe02841c481208027003401789f5002a0f641dc8183075218cc67f80130ba23dec99589bf239e047c064820b006227844de894d0d4a089c18587d91c9a28ec05f874b267100be0178a2f1432278451f86b3005e41f4277832f00261a8c2e1880b10465234006402f801a286409b802f002628fc512808513c100be4fa80e9002900a67ba8014804b0e241e0823b21d203041af86090252020c0e0948e802728fc51c8029002608048cc80ef13c200944c44013929a00a41e08a3f13c21acc0358013001a0e24323817700f60ffc18390d0805328fc4f0800d0cb200a44a68647005e047c0998988807f0ee41ec8183054100be51f89f50116013a014c01500520df44de89e10652003451f8f7b281a27d40098989011e523451d8823049e09c2014c9e1147e005434b8989011e00967fe8a3a80133eeca3d4007851a0a3c48d400580d200143688f731f121b34012800900520054015832507fe0f0401f82e10da200147b98f89004a01a40048029002a00ac366832507fe0f0401f804905521b0c36480e3000e116c081817102fe06bc0618043008a0624017827c80872d5c38e8ba0800f1b447b986cd007e01241548f89064a1b0c3648ba700ee001c31182c108ae010c057817f008b102c3f8404388ae13240f687e902fe1fc2003cba704c230d473f846908f6001c9b9806300864cfc6b48db880872e9c61a847b22520b043158043008a017c3708f2680c710fc22b912900be070c021c0431e5e1c7416a405f82962e4462890191f32304c5ad404988d205942ab845708b60b04311883503d2527201fcf730d861b3436482a9007e198c99c825b004e087c2068ba7021d00fe2288ba71efd00ae23486d1000a3dcc7c480250d861b34364866701a20164015803f00ca05fc031804908a202cc97881e3229e0fcc31d805f1efd018e23480051ee63e24015858f0da21b0c3668fa7216e135c22d855702d60164068866721360c1c1f9805f02224dcc1a7827c807f3e247b989a125163e9a015d435134203ea014c0150da200147b98f89004a002432890e1017207f423486c30d9a1b24034803f00521294121810302e201cc01584b7097607d2015c2a90bf23e4c071802b00c501ce25882b2805717e4154802f018500a636880051ee63e24012800921c202e41e184690d9a01a422b8bbf267e476c2ab81cf1e6600a40b2848f02e200ac05284cb135a133a015c02b04820bb4154828b0186038c01780639b0a27aa017c02f0eba208c51189f3146202b44ef403f81724dcc0c49177177e10740314025823e0ee41ff80151ef60c92004cf89250601a42c680050da21b0c36686c90012) (ReplayFast.packedGroup 5 0x2a00cc015281a000408f89f3002a0f6c4ef801714461ac40098d91001e082c32c89490c8e4f9c0258307005d005e00089df002a004c2d0801700b6029c4f9948d01aa209200bc0150002277c0198059130a3ff4519400f8026136402d80151eea004c26c805b09ae0054000800f006600e44c28a331ffa277a007c0130002288ca2788270dee208c3df879d104a1d7c3588d9109b2016c234889109ae005450b91350a863e1c2158fa7130a005c4a48f7b0172194401389f3273616ec14783cd0822003ca36867701b1005e00089850026288ca27882500231edc396400b9f92285a000c01504161964000802b001633fc7bd83d903064cac1dc80c9239e00d41d4818b03221a2c193828b0c66004c2c9946b104a1d7c3db801101ba013402d861100de00740ab804f20f61afc14986a3138100464ea894126da2872005c0010056010402d80130b2651ac41288210ebe1dfc005897913aa27bc837832f075e004435e85a100b228741bd936d049e13d427b894100ea0c1c01b4011800200ac00589ef13aa1acc009859328d620843bf897920de208c0218011067a0ec40768941011e3ff450e4011801600040158a1512f227bc009859328d620843bf89d5100a05c483783af051e1acc4428887104a1edc32a86f7041626ac00b801909b6006c072854701d60a9401283b300220ad43c5401b8056082c2ac858100361c7402481cb00f637b47b980f28033004c2c985bd0b7e006c2a08048802f010c009859328d620943db875f0caa1f0c2ac8659001e005c00d871d008a19b200bc5930cb242a43088054801f137426d85b70a420534023929080170004015804100b6004c2c9946b104a1d7c2c1804d0eba187c0b8800f13a2002c43888750d661afc07889a3002e00644f880231f92053486f804792de0c3496f40198782002c2d08059001205744fe40178782004c10590cb13e216840048e22801f016c009800100561d740b8804d0c22187c2c1859328d620843bf88230ee220943af865504161964028800f00aa137426d80190532432c2a08bd313024f7435f86a3002e289c1c48025022e25149b68a2880331d741ca83af02e20134232858309de19543dd859300b616dc023801900c207ec3a0879700a604640e2946501720ec435f892c80a7142c28486a3083100662db858309de1eec66e80530a1605640a6867306f20062023c04702122232029c1fb0e8a33749678508801f004c000802b0eba164c32a946b10421dfc2c1804d0c3e05c40288395075e184410585a100b2015c9ee86bf0d46017402989c51482002432681b70472003c04140538b4200aca3588250f6e))) (q (q (ReplayFast.packedGroup 4 0xf0c054895907820ebc4cb800f1402291c4f5802b000e00ec3c1810114950046000800f00220e2401580170152211495f40178002003c0018017148d00460008a47001e000c0088017a01a08a45108633146e13bc0008a47004a272c0078a210d4e28044cb86db13d652640468a4a80230ffc1e38001001e28044cb828f12b201ec4f5884504de00443c1400f8002291c03583b90062047c00089cb001e0fa41fe91cf002a3dec0c88fdf012a0fe4095811a801f000408f800f01ee02a2007c0150002047c4cb89eb00620f64995803f0ec23a0c525400b87120f0409a40098d7a0f0c1c480f5004a21f41058bad0b420754016826d0aa61554005847105c600249c9400b8da20992000c015000206140058f650031002e00a80010016005c7ba805b0c8a061400780130cb21ac42ca897b0096221c4428979061a00f40ee85450355006600a80010016005c7ba805b0c8a3dec007865913e2260401091872781005e1e1820b0215002e00080151eea002c00a80010026016c00b80e913e2468c3ff881d291a276a00bc01527c20002005c0150002002c32c8013001e461ca27400b9eea3a32000c00f0026000400b8d9114461ac400c898500162524323830b0095002e0008013002e288ca2788250f6e003c00591a300b5002e0098001004e) (ReplayFast.packedGroup 3 0xffc18380590066292c4cb82a9108d00260048014801f00540008007146e001467f801e801700040018007146e0014035801e800f00049e793b10005001600a8001001e000c0058033000a001c525400b8002003c0018f75146e004c0028a210b0613bc5258657145a16442a187c10856001c0008a37002628b42c8846921c23e9c4ac84d70c8e2eaa003c00113d6001c183800f1402265c015828f02890016000800707d2291c3019107144200141fc8116800f001c000800f00060054523864d00164bf4305933500cd002e00080070022002c4e54011800e0004007800321c20cf400a83db0221001e08e80110002)) (q (ReplayFast.packedGroup 2 0x150c19e85910b0615842dd85b928ce4462005c06b001300040038a2d000a272c0048a370016077c11e89eb0b02016c51080130d720ca426c84ed0a8642bc30e8794801700040048a370052000a004c001003e0012003c0050002001c51b801f002a082c000800f1402002c1c483c113d600244ac807b051a) (ReplayFast.packedGroup 1 0xd0002002c00189eb002a00147ba8a36800b002400285c3000228840058a010d46001c5168013065e13b436d86b90e0a1ed405687df0fa2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27060 : (runProg 6 (evenMask 217) (s27060,get4 s27060 0) p27060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h52 h62 h64 h78 h91 h96 h103 h106 h124 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s27060 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z5586 u62 62) u126 126) u127 127),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1659,Z6758,Z1659,Z1659⟩,⟨Z2665,Z7438,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z173 68),(R Z4556 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1013 68),Z6042,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1939,Z6933,Z1939,Z1939⟩,⟨(R u57 Z2929 57),Z7568,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5030 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1179,Z6302,Z1179,Z1179⟩,⟨Z2149,Z7119,Z2149,Z2149⟩,⟨Z3353,Z7737,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z5283 u62 62) u126 126),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1415 u32 32),(R Z6526 u52 52),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2348,Z7261,Z2348,Z2348⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5788 u62 62) u106 106) u126 126) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u106 106),Z6800,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2736 53),Z7457,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4706 u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1069 117),Z6114,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,Z6967,Z1971,Z1971⟩,⟨(R u121 Z2945 121),Z7619,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z464,(R Z5078 u106 106),Z464,Z464⟩,⟨(R u96 Z1219 96),Z6350,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2212,Z7145,Z2212,Z2212⟩,⟨Z3413,Z7782,Z3413,Z3413⟩⟩,⟨⟨(R u78 Z681 78),Z5331,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1479,Z6588,Z1479,Z1479⟩,⟨(R u103 Z2445 103),Z7303,(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4181 u62 62) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z914,(R (R Z5855 u62 62) u126 126),Z914,Z914⟩,⟨(R u4 Z1822 4),Z6835,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,Z7483,Z2753,Z2753⟩⟩,⟨⟨(R Z304 u39 39),(R Z4932 u15 15),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1116,Z6174,Z1116,Z1116⟩,⟨(R u103 Z2018 103),Z7018,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7657,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z541,(R (R (R Z5155 u62 62) u106 106) u126 126),Z541,Z541⟩,⟨Z1290,Z6414,Z1290,Z1290⟩,⟨Z2242,Z7191,Z2242,Z2242⟩,⟨Z3470,Z7827,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z5406 u62 62) u126 126),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z6646 u52 52),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2507,(R Z7393 u52 52),Z2507,Z2507⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4288 u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z968 u91 91),Z5982,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1865,(R Z6876 u52 52),Z1865,Z1865⟩,⟨(R u53 Z2821 53),(R Z7520 u52 52),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4965 u15 15) u91 91) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1153,(R Z6228 u52 52),Z1153,Z1153⟩,⟨(R Z2053 u39 39),Z7073,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z3230,Z7692,Z3230,Z3230⟩⟩,⟨⟨(R u68 Z577 68),(R Z5207 u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1336,Z6474,Z1336,Z1336⟩,⟨Z2318,Z7227,Z2318,Z2318⟩,Z3543⟩,⟨⟨Z745,(R (R (R (R Z5492 u62 62) u91 91) u112 112) u126 126),Z745,Z745⟩,⟨(R u96 Z1635 96),Z6692,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2602,Z7418,Z2602,Z2602⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u78 Z786 78),(R (R Z5685 u62 62) u126 126),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1692 65),Z6767,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2706 124),(R Z7442 u52 52),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1023,Z6054,Z1023,Z1023⟩,⟨Z1949,Z6937,Z1949,Z1949⟩,⟨(R u121 Z2933 121),Z7578,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5041 u15 15) u112 112) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1185,Z6318,Z1185,Z1185⟩,⟨Z2158,Z7124,Z2158,Z2158⟩,⟨Z3372,Z7750,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5296 u62 62) u112 112) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z6546,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2359,Z7269,Z2359,Z2359⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,(R (R Z5809 u62 62) u126 126),Z885,Z885⟩,⟨(R Z1764 u106 106),Z6806,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2740 117),Z7464,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4715 u62 62) u120 120) u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1088,Z6130,Z1088,Z1088⟩,⟨Z1975,Z6978,Z1975,Z1975⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7628 u52 52),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z478 78),(R Z5088 u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1239 57),Z6362,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,(R Z7161 u52 52),Z2220,Z2220⟩,⟨Z3420,Z7787,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z5375 u106 106) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1497,Z6602,Z1497,Z1497⟩,⟨Z2458,Z7323,Z2458,Z2458⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4188 u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z926,(R (R (R Z5864 u62 62) u120 120) u126 126),Z926,Z926⟩,⟨(R u4 Z1833 4),Z6845,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),Z7496,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4937 u15 15) u91 91),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1123,Z6192,Z1123,Z1123⟩,⟨(R u103 Z2023 103),Z7028,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7669,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z546,(R (R Z5170 u62 62) u126 126),Z546,Z546⟩,⟨Z1304,Z6434,Z1304,Z1304⟩,⟨Z2253,Z7198,Z2253,Z2253⟩,⟨Z3488,Z7837,Z3488,Z3488⟩⟩,⟨⟨(R u78 Z701 78),(R (R (R Z5413 u62 62) u120 120) u126 126),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1564,Z6658,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7401,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4308 u62 62) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z976 4),Z5998,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6895,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7528,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4977 u15 15) u62 62) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1158,Z6254,Z1158,Z1158⟩,⟨(R (R Z2082 u112 112) u120 120),Z7078,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R Z3234 u64 64),Z7701,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5218 u91 91) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1340,(R Z6486 u52 52),Z1340,Z1340⟩,⟨Z2322,Z7235,Z2322,Z2322⟩,Z3548⟩,⟨⟨Z749,(R (R (R (R Z5504 u62 62) u91 91) u120 120) u126 126),Z749,Z749⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6704 u52 52),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2610,Z7423,Z2610,Z2610⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 (R u78 Z798 78) 96),(R (R (R Z5703 u62 62) u120 120) u126 126),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1712,Z6783,Z1712,Z1712⟩,⟨(R u53 Z2724 53),Z7447,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4641 u62 62) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1053 117),Z6070,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1962,Z6943,Z1962,Z1962⟩,⟨(R u121 Z2937 121),Z7588,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5052 u15 15) u62 62) u120 120) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1195,Z6330,Z1195,Z1195⟩,⟨Z2189,Z7131,Z2189,Z2189⟩,⟨Z3378,Z7759,Z3378,Z3378⟩⟩,⟨⟨Z637,(R Z5303 u120 120),Z637,Z637⟩,⟨Z1447,Z6560,Z1447,Z1447⟩,⟨Z2402,Z7280,Z2402,Z2402⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4115 u15 15) u62 62) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z897,(R (R Z5826 u62 62) u126 126),Z897,Z897⟩,⟨(R u103 Z1796 103),Z6815,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2744 117),Z7471,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R (R Z4732 u62 62) u126 126) u127 127),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1099,Z6148,Z1099,Z1099⟩,⟨(R u103 Z2008 103),Z6988,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z3011 57),(R Z7641 u52 52),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z514 u15 15),Z5103,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1268 121),Z6378,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,(R Z7168 u52 52),Z2225,Z2225⟩,⟨Z3427,(R Z7794 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5388 u62 62) u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1505,Z6616,Z1505,Z1505⟩,⟨Z2465,Z7358,Z2465,Z2465⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4247 u62 62) u126 126),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z938,Z5954,Z938,Z938⟩,⟨(R u68 Z1853 68),(R Z6854 u52 52),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2789 117),Z7508,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u103 Z327 103),(R (R (R Z4950 u15 15) u62 62) u126 126),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1128,Z6210,Z1128,Z1128⟩,⟨(R u103 Z2027 103),Z7042,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7676 u52 52),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5183 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1317,Z6450,Z1317,Z1317⟩,⟨(R Z2268 u60 60),Z7209,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3495,(R Z7849 u52 52),Z3495,Z3495⟩⟩,⟨⟨Z732,(R (R (R Z5429 u62 62) u91 91) u126 126),Z732,Z732⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z6666 u52 52),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2560,Z7407,Z2560,Z2560⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4413 u62 62) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z987 4),Z6010,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6911,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7537 u52 52),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5012 u15 15) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1165,Z6272,Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z7087,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,Z7718,Z3323,Z3323⟩⟩,⟨⟨Z599,(R Z5228 u112 112),Z599,Z599⟩,⟨Z1348,Z6502,Z1348,Z1348⟩,⟨Z2328,Z7244,Z2328,Z2328⟩,Z3575⟩,⟨⟨Z754,(R (R Z5557 u62 62) u126 126),Z754,Z754⟩,⟨(R u96 Z1646 96),Z6726,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2635 u52 52),Z7427,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R (R (R Z5772 u62 62) u106 106) u112 112) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z6788,Z1735,Z1735⟩,⟨(R u53 Z2729 53),Z7453,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4667 u62 62) u112 112) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1062 117),Z6086,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,Z6955,Z1966,Z1966⟩,⟨(R u121 Z2941 121),Z7601,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z440,Z5059,Z440,Z440⟩,⟨(R Z1208 u32 32),Z6338,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2198,Z7140,Z2198,Z2198⟩,⟨Z3385,(R Z7766 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z645,(R (R (R Z5325 u62 62) u91 91) u126 126),Z645,Z645⟩,⟨Z1469,Z6578,Z1469,Z1469⟩,⟨(R (R Z2426 u15 15) u39 39),Z7287,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4128,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z905,(R (R (R Z5841 u62 62) u112 112) u126 126),Z905,Z905⟩,⟨Z1805,Z6825,Z1805,Z1805⟩,⟨(R u117 Z2749 117),(R Z7477 u52 52),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4920 u15 15) u127 127),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1108,Z6158,Z1108,Z1108⟩,⟨(R u103 Z2012 103),Z6997,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z3015 57),Z7649,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z520,(R (R Z5113 u62 62) u126 126),Z520,Z520⟩,⟨(R u121 Z1280 121),(R Z6394 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,Z7185,Z2238,Z2238⟩,⟨Z3443,Z7809,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z693 78),(R Z5396 u127 127),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6634,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R Z2475 u64 64),(R Z7386 u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4256 u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z956,Z5970,Z956,Z956⟩,⟨(R u68 Z1860 68),Z6870,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2808 53),Z7513,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4957 u15 15) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1137,Z6220,Z1137,Z1137⟩,⟨Z2044,Z7068,Z2044,Z2044⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7683 u52 52),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5192 u62 62) u126 126) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1326,Z6462,Z1326,Z1326⟩,⟨Z2295,Z7220,Z2295,Z2295⟩,Z3531⟩,⟨⟨Z738,(R (R Z5477 u91 91) u120 120),Z738,Z738⟩,⟨(R u96 Z1582 96),Z6678,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2583 u52 52),Z7412,(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4487 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1006 68),Z6020,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),Z6920,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2921 57),Z7557,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5022 u15 15) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1172,Z6284,Z1172,Z1172⟩,⟨(R u121 Z2126 121),(R Z7105 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,Z7724,Z3339,Z3339⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z5275 u62 62) u106 106) u126 126),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1364,Z6514,Z1364,Z1364⟩,⟨Z2344,Z7253,Z2344,Z2344⟩,Z3585⟩,⟨⟨Z758,(R (R Z5575 u62 62) u126 126),Z758,Z758⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6745,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2660,Z7431,Z2660,Z2660⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z783 u15 15) u32 32),(R Z5663 u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u1 Z1663 1),Z6759,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2694 124),Z7439,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4564 u106 106) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1015 68),Z6044,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1942,Z6934,Z1942,Z1942⟩,⟨(R u121 Z2930 121),Z7569,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5034 u15 15) u62 62) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1180,Z6306,Z1180,Z1180⟩,⟨Z2151,Z7120,Z2151,Z2151⟩,⟨Z3355,Z7738,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z628 78),(R Z5284 u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6534,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2349,Z7262,Z2349,Z2349⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,(R (R Z5794 u62 62) u126 126),Z859,Z859⟩,⟨Z1761,Z6801,Z1761,Z1761⟩,⟨(R u117 Z2737 117),Z7458,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z225,(R Z4708 u127 127),Z225,Z225⟩,⟨Z1070,Z6118,Z1070,Z1070⟩,⟨Z1972,Z6972,Z1972,Z1972⟩,⟨(R u57 Z2954 57),Z7623,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z466 u14 14),Z5080,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 Z1222 96),Z6352,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2216,Z7158,Z2216,Z2216⟩,⟨Z3415,Z7783,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z5338 u62 62) u126 126),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1487,Z6592,Z1487,Z1487⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7305 u52 52),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4182 u62 62) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z915,(R Z5856 u127 127),Z915,Z915⟩,⟨(R u4 Z1825 4),Z6836,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),(R Z7484 u52 52),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4933 u15 15) u120 120),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1118,Z6182,Z1118,Z1118⟩,⟨(R u103 Z2020 103),Z7022,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7662,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R Z543 u91 91),Z5157,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1299,Z6418,Z1299,Z1299⟩,⟨Z2243,Z7193,Z2243,Z2243⟩,⟨Z3471,Z7833,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z698 78),(R Z5407 u127 127),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z6648 u52 52),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7398,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4305 u62 62) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z969 u91 91),Z5986,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),Z6878,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7522,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4967 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1154,Z6234,Z1154,Z1154⟩,⟨(R Z2055 u39 39),Z7074,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z3231,Z7693,Z3231,Z3231⟩⟩,⟨⟨(R u68 Z580 68),(R Z5210 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1337,Z6478,Z1337,Z1337⟩,⟨Z2319,Z7232,Z2319,Z2319⟩,Z3545⟩,⟨⟨Z746,(R (R (R Z5493 u91 91) u112 112) u127 127),Z746,Z746⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z6694 u52 52),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2607,Z7419,Z2607,Z2607⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 (R u78 Z787 78) 96),(R (R (R Z5691 u62 62) u112 112) u126 126),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u65 Z1694 65),Z6779,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2707 124),Z7444,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z186 1),Z4600,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1027 53),Z6056,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,Z6940,Z1954,Z1954⟩,⟨(R u121 Z2934 121),Z7582,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5045 u15 15) u62 62) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1186,Z6322,Z1186,Z1186⟩,⟨Z2159,(R Z7126 u52 52),Z2159,Z2159⟩,⟨Z3373,Z7754,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5297 u112 112) u127 127),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u124 Z1435 124),Z6548,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u78 Z2383 78),Z7275,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4088 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z888,(R (R (R Z5812 u62 62) u120 120) u126 126),Z888,Z888⟩,⟨Z1765,Z6809,Z1765,Z1765⟩,⟨(R u117 Z2741 117),Z7465,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z251,(R (R (R Z4716 u62 62) u120 120) u126 126),Z251,Z251⟩,⟨Z1090,Z6134,Z1090,Z1090⟩,⟨Z1976,Z6979,Z1976,Z1976⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7634,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z490 u106 106),(R Z5093 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1242 57),Z6366,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2221,Z7163,Z2221,Z2221⟩,⟨Z3422,Z7788,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1498,Z6606,Z1498,Z1498⟩,⟨Z2459,Z7334,Z2459,Z2459⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4196 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z928,(R (R (R Z5868 u62 62) u126 126) u127 127),Z928,Z928⟩,⟨(R u4 Z1836 4),Z6850,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),(R Z7499 u52 52),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z321,(R Z4938 u15 15),Z321,Z321⟩,⟨Z1124,Z6194,Z1124,Z1124⟩,⟨(R u103 Z2024 103),Z7031,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7671 u52 52),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5171 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1305,Z6436,Z1305,Z1305⟩,⟨Z2264,Z7199,Z2264,Z2264⟩,⟨Z3489,(R Z7838 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5417 u62 62) u126 126) u127 127),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1566,Z6660,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7402,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4312 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z978 4),Z6002,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),Z6897,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2881 u52 52) u64 64),Z7533,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4978 u15 15) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1161,Z6258,Z1161,Z1161⟩,⟨Z2083,Z7079,Z2083,Z2083⟩,⟨(R Z3235 u64 64),(R Z7703 u52 52),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5220 u62 62) u91 91) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1342,(R Z6488 u52 52),Z1342,Z1342⟩,⟨Z2323,(R Z7236 u52 52),Z2323,Z2323⟩,Z3550⟩,⟨⟨Z751,(R (R (R (R Z5508 u62 62) u91 91) u126 126) u127 127),Z751,Z751⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6716,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2611,Z7424,Z2611,Z2611⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R (R (R Z5707 u62 62) u126 126) u127 127),Z811,Z811⟩,⟨Z1726,Z6784,Z1726,Z1726⟩,⟨(R u53 Z2725 53),Z7448,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4644 u62 62) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1056 117),Z6074,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R Z6944 u52 52),Z1963,Z1963⟩,⟨(R u121 Z2938 121),Z7592,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5053 u15 15) u120 120) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1198,Z6332,Z1198,Z1198⟩,⟨Z2194,Z7132,Z2194,Z2194⟩,⟨Z3380,Z7760,Z3380,Z3380⟩⟩,⟨⟨Z639,(R (R Z5305 u62 62) u126 126),Z639,Z639⟩,⟨Z1450,(R Z6562 u52 52),Z1450,Z1450⟩,⟨Z2404,(R Z7281 u52 52),Z2404,Z2404⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4116 u15 15) u62 62) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z899,(R (R Z5830 u62 62) u126 126),Z899,Z899⟩,⟨(R u103 Z1797 103),Z6820,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2745 117),Z7474,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4906 u15 15) u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1101,Z6150,Z1101,Z1101⟩,⟨(R u103 Z2009 103),Z6992,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z3012 57),Z7643,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z5105 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1270 121),Z6382,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z7179,Z2235,Z2235⟩,⟨Z3428,(R Z7801 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z690 78),(R Z5389 u127 127),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z6618,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2467,Z7366,Z2467,Z2467⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4248 u62 62) u126 126),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z944,Z5958,Z944,Z944⟩,⟨(R u68 Z1854 68),(R Z6861 u52 52),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2805 u120 120) u126 126),Z7509,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨Z328,(R (R Z4951 u15 15) u127 127),Z328,Z328⟩,⟨Z1129,Z6212,Z1129,Z1129⟩,⟨(R u103 Z2028 103),Z7048,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z3098 124),Z7678,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5185 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1319,Z6454,Z1319,Z1319⟩,⟨(R u124 Z2276 124),Z7210,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3501⟩,⟨⟨Z733,(R (R (R Z5452 u62 62) u91 91) u126 126),Z733,Z733⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z6668 u52 52),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2580,Z7408,Z2580,Z2580⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4414 u62 62) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z999 68),Z6014,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6913,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u57 Z2914 57),Z7552,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5014 u15 15) u106 106) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1166,Z6274,Z1166,Z1166⟩,⟨(R u121 Z2121 121),Z7089,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3327,Z7719,Z3327,Z3327⟩⟩,⟨⟨Z618,(R (R Z5233 u62 62) u126 126),Z618,Z618⟩,⟨Z1349,Z6506,Z1349,Z1349⟩,⟨Z2334,(R Z7246 u52 52),Z2334,Z2334⟩,Z3581⟩,⟨⟨Z755,(R (R Z5564 u62 62) u126 126),Z755,Z755⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6727,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2639,Z7428,Z2639,Z2639⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,Z6789,Z1741,Z1741⟩,⟨(R u53 Z2731 53),Z7454,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4668 u62 62) u112 112) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1064 117),Z6088,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1968,Z6961,Z1968,Z1968⟩,⟨(R u121 Z2942 121),Z7602,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z450,(R (R Z5071 u62 62) u126 126),Z450,Z450⟩,⟨(R u96 Z1210 96),Z6340,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2200,Z7141,Z2200,Z2200⟩,⟨Z3386,Z7771,Z3386,Z3386⟩⟩,⟨⟨Z651,(R (R Z5326 u91 91) u127 127),Z651,Z651⟩,⟨Z1471,Z6580,Z1471,Z1471⟩,⟨(R u103 Z2438 103),(R Z7288 u52 52),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4143,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z908,(R (R (R Z5845 u62 62) u112 112) u126 126),Z908,Z908⟩,⟨(R u103 Z1808 103),Z6826,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2750 117),Z7479,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z277,(R Z4921 u15 15),Z277,Z277⟩,⟨Z1113,Z6160,Z1113,Z1113⟩,⟨(R u103 Z2013 103),Z7003,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7654,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z526,(R Z5114 u127 127),Z526,Z526⟩,⟨(R Z1282 u91 91),Z6402,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2239,Z7188,Z2239,Z2239⟩,⟨Z3445,(R Z7810 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z694 78),(R Z5397 u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1532 78),Z6638,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2477 u64 64),Z7388,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4275 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z964 u91 91),Z5972,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),(R Z6872 u52 52),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2810 53),Z7516,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4961 u15 15) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1146,Z6222,Z1146,Z1146⟩,⟨Z2047,Z7070,Z2047,Z2047⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7685 u52 52),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z5194,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1328,Z6466,Z1328,Z1328⟩,⟨Z2299,Z7221,Z2299,Z2299⟩,Z3536⟩,⟨⟨Z742,(R (R (R Z5479 u62 62) u91 91) u126 126),Z742,Z742⟩,⟨(R u96 Z1587 96),Z6680,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2585,Z7414,Z2585,Z2585⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4488 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1008 68),(R Z6022 u52 52),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,Z6923,Z1924,Z1924⟩,⟨(R u57 Z2922 57),Z7558,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z384,(R (R (R Z5027 u15 15) u62 62) u126 126),Z384,Z384⟩,⟨Z1176,(R Z6286 u52 52),Z1176,Z1176⟩,⟨(R u121 Z2128 121),Z7109,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,Z7727,Z3341,Z3341⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z5276 u106 106) u127 127),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1367,Z6518,Z1367,Z1367⟩,⟨Z2345,Z7254,Z2345,Z2345⟩,Z3586⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5576 u127 127),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6749,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2661,(R Z7432 u52 52),Z2661,Z2661⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R (R Z5670 u62 62) u106 106) u126 126),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1680,Z6760,Z1680,Z1680⟩,⟨(R u124 Z2700 124),Z7440,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z175,(R (R (R Z4581 u62 62) u106 106) u126 126),Z175,Z175⟩,⟨(R u68 Z1016 68),Z6046,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,Z6935,Z1945,Z1945⟩,⟨(R u121 Z2931 121),Z7574,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5035 u15 15) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1181,Z6310,Z1181,Z1181⟩,⟨Z2154,Z7122,Z2154,Z2154⟩,⟨Z3357,(R Z7739 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z5290 u62 62) u126 126),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6538,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2350,(R Z7263 u52 52),Z2350,Z2350⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R (R (R Z5800 u62 62) u112 112) u126 126),Z864,Z864⟩,⟨(R Z1762 u106 106),Z6802,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2738 117),(R Z7459 u52 52),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z244,(R (R (R Z4713 u62 62) u120 120) u126 126),Z244,Z244⟩,⟨Z1076,Z6122,Z1076,Z1076⟩,⟨Z1973,Z6976,Z1973,Z1973⟩,⟨(R u57 Z2955 57),Z7624,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z5086 u62 62) u126 126),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1231 u120 120),Z6354,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2217,Z7159,Z2217,Z2217⟩,⟨Z3417,Z7784,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z683 78),(R Z5339 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1495,(R Z6594 u52 52),Z1495,Z1495⟩,⟨Z2455,Z7315,Z2455,Z2455⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4186 u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z916,(R (R (R Z5858 u62 62) u120 120) u126 126),Z916,Z916⟩,⟨(R u4 Z1827 4),Z6843,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),(R Z7486 u52 52),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z315,(R (R (R Z4935 u15 15) u62 62) u126 126),Z315,Z315⟩,⟨Z1119,Z6186,Z1119,Z1119⟩,⟨(R u103 Z2021 103),Z7023,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7665 u52 52),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z5163 u62 62) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1300,Z6422,Z1300,Z1300⟩,⟨Z2247,Z7196,Z2247,Z2247⟩,⟨Z3472,Z7834,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z5410 u62 62) u126 126),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1543 78),Z6654,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7399,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4306 u62 62) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z970,Z5990,Z970,Z970⟩,⟨(R u53 Z1888 53),(R Z6879 u52 52),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2845 117),Z7525,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4971 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1155,Z6246,Z1155,Z1155⟩,⟨(R u103 Z2057 103),Z7076,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z3232 u64 64),Z7694,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5212 u91 91) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1338,Z6480,Z1338,Z1338⟩,⟨Z2320,Z7233,Z2320,Z2320⟩,Z3546⟩,⟨⟨Z747,(R (R (R Z5497 u62 62) u91 91) u126 126),Z747,Z747⟩,⟨(R u96 Z1637 96),(R Z6696 u52 52),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2608,Z7420,Z2608,Z2608⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3839,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z790 96),(R (R Z5696 u62 62) u126 126),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1700 65),Z6781,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2715 u120 120),Z7445,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4615 u62 62) u126 126),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u53 Z1032 53),Z6060,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,Z6941,Z1959,Z1959⟩,⟨(R u121 Z2935 121),Z7584,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5046 u15 15) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1189,Z6326,Z1189,Z1189⟩,⟨Z2161,Z7128,Z2161,Z2161⟩,⟨Z3375,Z7755,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5301 u62 62) u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z6550,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z7276 u52 52),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4113 u15 15) u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z894,(R (R (R Z5816 u62 62) u126 126) u127 127),Z894,Z894⟩,⟨(R Z1787 u39 39),Z6811,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2742 117),(R Z7466 u52 52),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z253 u14 14),(R (R (R Z4730 u62 62) u126 126) u127 127),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1093,Z6138,Z1093,Z1093⟩,⟨(R u103 Z2005 103),(R Z6980 u52 52),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u121 Z2981 121),Z7637,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z493,(R (R (R Z5100 u62 62) u91 91) u126 126),Z493,Z493⟩,⟨(R u57 Z1244 57),Z6370,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2222,Z7164,Z2222,Z2222⟩,⟨Z3424,Z7791,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z687 78),Z5382,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1499,Z6610,Z1499,Z1499⟩,⟨Z2461,Z7349,Z2461,Z2461⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4245 u62 62) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z932,(R (R (R (R Z5871 u62 62) u120 120) u126 126) u127 127),Z932,Z932⟩,⟨(R u68 Z1848 68),Z6851,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2785 117),Z7503,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u103 Z322 103),(R Z4944 u15 15),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1126,Z6202,Z1126,Z1126⟩,⟨(R u103 Z2025 103),(R Z7032 u52 52),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7673,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5176 u62 62) u112 112) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1310,Z6438,Z1310,Z1310⟩,⟨(R Z2266 u60 60),(R Z7200 u52 52),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3491,Z7843,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z5424 u91 91) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1568,Z6662,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7405,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z982 4),Z6006,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),Z6902,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2883 u64 64),Z7534,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4995 u15 15) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1162,Z6262,Z1162,Z1162⟩,⟨(R u57 Z2086 57),(R Z7080 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3237,Z7707,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5221 u91 91) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1346,Z6494,Z1346,Z1346⟩,⟨Z2325,Z7238,Z2325,Z2325⟩,Z3563⟩,⟨⟨Z752,(R (R Z5530 u62 62) u126 126),Z752,Z752⟩,⟨(R u96 Z1643 96),Z6719,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2613,Z7425,Z2613,Z2613⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z6786,Z1729,Z1729⟩,⟨(R u53 Z2726 53),Z7449,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4652 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1058 117),Z6078,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1964,Z6953,Z1964,Z1964⟩,⟨(R u121 Z2939 121),Z7599,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5056 u15 15) u62 62) u126 126) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1203 u32 32),Z6334,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2195,Z7133,Z2195,Z2195⟩,⟨Z3382,(R Z7761 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z641,(R (R (R Z5308 u62 62) u120 120) u126 126),Z641,Z641⟩,⟨Z1453,Z6570,Z1453,Z1453⟩,⟨Z2407,Z7283,Z2407,Z2407⟩,Z3629⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4126,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z901,(R (R (R Z5833 u62 62) u120 120) u126 126),Z901,Z901⟩,⟨(R u103 Z1802 103),Z6823,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2747 117),Z7475,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4913 u15 15),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1103,Z6154,Z1103,Z1103⟩,⟨(R u103 Z2010 103),Z6995,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z3013 57),Z7647,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z517,Z5106,Z517,Z517⟩,⟨(R u121 Z1271 121),Z6386,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z7182,Z2236,Z2236⟩,⟨Z3430,Z7804,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z691 78),(R Z5390 u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1527 96),(R Z6622 u52 52),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2469,Z7379,Z2469,Z2469⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4250 u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z947,Z5962,Z947,Z947⟩,⟨(R u68 Z1857 68),Z6865,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2806,(R Z7510 u52 52),Z2806,Z2806⟩⟩,⟨⟨Z334,(R (R Z4952 u15 15) u91 91),Z334,Z334⟩,⟨Z1134,Z6214,Z1134,Z1134⟩,⟨(R u103 Z2029 103),Z7050,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3102 124),Z7679,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5186 u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1320,Z6458,Z1320,Z1320⟩,⟨(R u124 Z2278 124),Z7212,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3503⟩,⟨⟨Z736,(R (R (R (R Z5471 u62 62) u91 91) u106 106) u126 126),Z736,Z736⟩,⟨(R (R Z1578 u15 15) u32 32),Z6674,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R Z2581 u52 52),(R Z7409 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4415 u62 62) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1002 68),Z6016,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6914,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u57 Z2917 57),Z7553,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R (R Z5019 u15 15) u62 62) u106 106) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1167,Z6278,Z1167,Z1167⟩,⟨(R u121 Z2123 121),Z7091,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3331,Z7720,Z3331,Z3331⟩⟩,⟨⟨Z619,(R Z5234 u127 127),Z619,Z619⟩,⟨Z1358,Z6510,Z1358,Z1358⟩,⟨Z2336,Z7248,Z2336,Z2336⟩,Z3582⟩,⟨⟨Z756,(R (R (R Z5570 u62 62) u112 112) u126 126),Z756,Z756⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6734,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2646,Z7429,Z2646,Z2646⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z6790,Z1744,Z1744⟩,⟨(R u53 Z2733 53),Z7455,(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4686 u62 62) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1065 117),(R Z6094 u52 52),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1969,Z6965,Z1969,Z1969⟩,⟨(R u121 Z2943 121),(R Z7603 u52 52),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z5072 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1213 96),(R Z6342 u52 52),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2207,Z7142,Z2207,Z2207⟩,⟨Z3388,Z7772,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z679 78),Z5328,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1472,Z6582,Z1472,Z1472⟩,⟨Z2440,(R Z7290 u52 52),Z2440,Z2440⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4163 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z911,(R (R (R (R Z5848 u62 62) u112 112) u120 120) u126 126),Z911,Z911⟩,⟨Z1815,(R Z6827 u52 52),Z1815,Z1815⟩,⟨(R u117 Z2751 117),Z7480,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,(R (R Z4922 u15 15) u91 91),Z281,Z281⟩,⟨Z1114,(R Z6162 u52 52),Z1114,Z1114⟩,⟨(R u103 Z2014 103),Z7005,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7655,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z532,(R (R Z5136 u62 62) u126 126),Z532,Z532⟩,⟨Z1288,Z6406,Z1288,Z1288⟩,⟨Z2240,Z7189,Z2240,Z2240⟩,⟨Z3446,Z7812,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5401 u62 62) u112 112) u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1534 78),Z6640,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2478 u64 64),Z7389,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4276 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z966,Z5974,Z966,Z966⟩,⟨(R u68 Z1863 68),Z6874,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2817 53),Z7517,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4962 u15 15) u91 91) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1150,Z6224,Z1150,Z1150⟩,⟨Z2050,Z7071,Z2050,Z2050⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7688,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z5199,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1330,Z6470,Z1330,Z1330⟩,⟨Z2304,Z7223,Z2304,Z2304⟩,Z3539⟩,⟨⟨Z743,(R (R Z5480 u91 91) u127 127),Z743,Z743⟩,⟨Z1593,(R Z6682 u52 52),Z1593,Z1593⟩,⟨Z2598,Z7416,Z2598,Z2598⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4506 u62 62) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1010 68),Z6030,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1935,Z6928,Z1935,Z1935⟩,⟨(R u57 Z2926 57),Z7561,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z387,(R (R Z5028 u15 15) u127 127),Z387,Z387⟩,⟨Z1177,Z6294,Z1177,Z1177⟩,⟨(R Z2131 u106 106),Z7114,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3351,(R Z7728 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5277,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1394,Z6522,Z1394,Z1394⟩,⟨Z2346,Z7259,Z2346,Z2346⟩,Z3589⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5579 u62 62) u126 126),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6752,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2662,Z7434,Z2662,Z2662⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3833,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u78 Z785 78),(R (R Z5678 u62 62) u126 126),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1689 65),Z6761,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2701 124),Z7441,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4583 u62 62) u106 106) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1018,Z6050,Z1018,Z1018⟩,⟨Z1948,Z6936,Z1948,Z1948⟩,⟨(R u121 Z2932 121),(R Z7576 u52 52),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5040 u15 15) u62 62) u112 112) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z6314,Z1182,Z1182⟩,⟨Z2157,Z7123,Z2157,Z2157⟩,⟨Z3359,Z7743,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z631 78),(R Z5291 u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1431 96),Z6542,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2353,Z7265,Z2353,Z2353⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R (R Z5805 u62 62) u126 126),Z882,Z882⟩,⟨(R Z1763 u106 106),Z6803,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2739 117),Z7463,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4714 u62 62) u120 120) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1087,Z6126,Z1087,Z1087⟩,⟨Z1974,Z6977,Z1974,Z1974⟩,⟨(R u57 Z2956 57),Z7627,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z5087 u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1235,Z6358,Z1235,Z1235⟩,⟨Z2219,Z7160,Z2219,Z2219⟩,⟨Z3418,(R Z7785 u52 52),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5361 u62 62) u126 126),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1496,(R Z6596 u52 52),Z1496,Z1496⟩,⟨Z2456,Z7320,Z2456,Z2456⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4187 u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z917,(R (R (R Z5862 u62 62) u126 126) u127 127),Z917,Z917⟩,⟨(R u4 Z1831 4),Z6844,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),Z7491,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u103 Z316 103),(R (R Z4936 u15 15) u127 127),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1121,Z6190,Z1121,Z1121⟩,⟨(R u103 Z2022 103),Z7027,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7668,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z545 u91 91),(R Z5164 u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1302,Z6426,Z1302,Z1302⟩,⟨Z2249,Z7197,Z2249,Z2249⟩,⟨Z3475,(R Z7835 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z700 78),(R Z5411 u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1553,Z6656,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7400,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4307 u62 62) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z973 4),Z5994,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1891 53),Z6893,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7527,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4975 u15 15) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1156,Z6252,Z1156,Z1156⟩,⟨(R u103 Z2060 103),Z7077,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z3233 u64 64),Z7699,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5215 u91 91) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1339,Z6482,Z1339,Z1339⟩,⟨Z2321,Z7234,Z2321,Z2321⟩,Z3547⟩,⟨⟨Z748,(R (R (R Z5501 u62 62) u91 91) u126 126),Z748,Z748⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6702 u52 52),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2609,(R Z7421 u52 52),Z2609,Z2609⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 (R u78 Z796 78) 96),(R (R Z5700 u62 62) u126 126),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1706,Z6782,Z1706,Z1706⟩,⟨(R u53 Z2721 53),Z7446,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4616 u62 62) u126 126),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u53 Z1038 53),Z6062,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,Z6942,Z1961,Z1961⟩,⟨(R u121 Z2936 121),(R Z7586 u52 52),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5049 u15 15) u62 62) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1192,Z6328,Z1192,Z1192⟩,⟨Z2162,Z7129,Z2162,Z2162⟩,⟨Z3376,Z7756,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z635 78),(R Z5302 u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z6554,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2401,Z7279,Z2401,Z2401⟩,Z3611⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4114 u15 15) u62 62) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z895,(R (R (R Z5821 u62 62) u112 112) u126 126),Z895,Z895⟩,⟨(R u103 Z1792 103),Z6813,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u117 Z2743 117),Z7470,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4731 u62 62) u126 126) u127 127),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1098,Z6146,Z1098,Z1098⟩,⟨(R u103 Z2007 103),Z6986,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z3010 57),Z7639,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z503,(R (R Z5101 u91 91) u127 127),Z503,Z503⟩,⟨(R u57 Z1248 57),Z6374,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z7167,Z2224,Z2224⟩,⟨Z3425,(R Z7792 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z688 78),(R Z5383 u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1500,Z6614,Z1500,Z1500⟩,⟨Z2463,Z7357,Z2463,Z2463⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4246 u62 62) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z935,(R Z5947 u52 52),Z935,Z935⟩,⟨(R u68 Z1851 68),Z6852,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2786 117),Z7507,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4945 u15 15) u112 112),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1127,Z6206,Z1127,Z1127⟩,⟨(R u103 Z2026 103),Z7038,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7674,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5181 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1313,(R Z6442 u52 52),Z1313,Z1313⟩,⟨(R Z2267 u60 60),Z7205,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3493,(R Z7844 u52 52),Z3493,Z3493⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z5427 u91 91) u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1571,Z6664,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7406,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4368 u91 91) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z984 4),Z6008,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),Z6910,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7535,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5000 u15 15) u62 62) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1163,Z6270,Z1163,Z1163⟩,⟨(R u57 Z2089 57),Z7086,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,Z7708,Z3317,Z3317⟩⟩,⟨⟨Z595,(R Z5225 u106 106),Z595,Z595⟩,⟨Z1347,Z6498,Z1347,Z1347⟩,⟨Z2326,Z7242,Z2326,Z2326⟩,Z3566⟩,⟨⟨Z753,(R (R (R Z5549 u62 62) u106 106) u126 126),Z753,Z753⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6725,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2634 u52 52),Z7426,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5766 u62 62) u106 106) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z6787,Z1734,Z1734⟩,⟨(R u53 Z2728 53),Z7450,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4666 u62 62) u112 112) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1059 117),Z6082,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1965,Z6954,Z1965,Z1965⟩,⟨(R u121 Z2940 121),Z7600,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,(R Z5058 u91 91),Z436,Z436⟩,⟨(R Z1206 u32 32),Z6336,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2196,Z7139,Z2196,Z2196⟩,⟨Z3384,Z7763,Z3384,Z3384⟩⟩,⟨⟨Z644,(R (R (R Z5312 u62 62) u126 126) u127 127),Z644,Z644⟩,⟨Z1459,Z6576,Z1459,Z1459⟩,⟨Z2413,Z7284,Z2413,Z2413⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4127,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z903,(R (R (R Z5837 u62 62) u126 126) u127 127),Z903,Z903⟩,⟨(R u103 Z1803 103),Z6824,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2748 117),Z7476,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4919 u15 15) u62 62) u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1105,Z6156,Z1105,Z1105⟩,⟨(R u103 Z2011 103),Z6996,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z3014 57),Z7648,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z5111 u120 120),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u121 Z1279 121),Z6390,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,Z7184,Z2237,Z2237⟩,⟨Z3441,(R Z7806 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5395 u62 62) u126 126),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u96 Z1528 96),Z6630,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2472,Z7384,Z2472,Z2472⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4252 u127 127),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z950,Z5966,Z950,Z950⟩,⟨(R u68 Z1859 68),Z6869,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2807 53),Z7512,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4954 u15 15) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1135,Z6218,Z1135,Z1135⟩,⟨Z2030,(R Z7051 u52 52),Z2030,Z2030⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7682,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5188 u62 62) u120 120) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1322,Z6460,Z1322,Z1322⟩,⟨(R (R Z2290 u106 106) u112 112),Z7217,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3530⟩,⟨⟨Z737,(R (R (R Z5472 u91 91) u106 106) u127 127),Z737,Z737⟩,⟨(R u96 Z1581 96),Z6676,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2582 u52 52),Z7411,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4480,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1004 68),Z6018,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),Z6919,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2918 57),(R Z7555 u52 52),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z5021 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1169,Z6282,Z1169,Z1169⟩,⟨(R u121 Z2125 121),Z7097,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3337,Z7723,Z3337,Z3337⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5256 u62 62) u126 126),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1363,Z6512,Z1363,Z1363⟩,⟨Z2342,Z7252,Z2342,Z2342⟩,Z3583⟩,⟨⟨Z757,(R (R Z5571 u112 112) u127 127),Z757,Z757⟩,⟨(R u96 Z1649 96),Z6740,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2649,Z7430,Z2649,Z2649⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5784 u62 62) u106 106) u120 120) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,(R Z6791 u52 52),Z1750,Z1750⟩,⟨(R u53 Z2735 53),Z7456,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4704 u62 62) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1067 117),Z6110,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,Z6966,Z1970,Z1970⟩,⟨(R u121 Z2944 121),Z7618,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z462 u14 14),Z5076,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 Z1216 96),(R Z6344 u52 52),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2210,(R Z7143 u52 52),Z2210,Z2210⟩,⟨Z3412,Z7778,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z680 78),(R Z5330 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1473,Z6586,Z1473,Z1473⟩,⟨(R u103 Z2442 103),Z7301,(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3642⟩⟩,⟨⟨⟨Z88,Z4171,Z88,Z88⟩,⟨Z913,(R (R (R (R Z5852 u62 62) u112 112) u126 126) u127 127),Z913,Z913⟩,⟨Z1818,Z6834,Z1818,Z1818⟩,⟨(R u117 Z2752 117),(R Z7481 u52 52),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4923 u15 15),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1115,(R Z6164 u52 52),Z1115,Z1115⟩,⟨(R u103 Z2016 103),Z7012,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z3039 121),Z7656,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z5148 u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1289,Z6410,Z1289,Z1289⟩,⟨Z2241,Z7190,Z2241,Z2241⟩,⟨Z3469,(R Z7813 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5402 u112 112) u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1537 96),Z6642,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2479 u64 64),Z7392,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4287 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z967 u91 91),Z5978,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1864 68),Z6875,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2819 53),Z7518,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R (R Z4964 u15 15) u62 62) u91 91) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1151,(R Z6226 u52 52),Z1151,Z1151⟩,⟨(R Z2052 u39 39),Z7072,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7691,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5206 u62 62) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1335,Z6472,Z1335,Z1335⟩,⟨Z2316,Z7224,Z2316,Z2316⟩,Z3540⟩,⟨⟨Z744,(R (R (R Z5486 u62 62) u91 91) u126 126),Z744,Z744⟩,⟨(R (R Z1605 u91 91) u127 127),Z6690,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2599,Z7417,Z2599,Z2599⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4508 u62 62) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1012 68),Z6034,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,Z6932,Z1937,Z1937⟩,⟨(R u57 Z2928 57),(R Z7562 u52 52),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5029 u15 15) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1178,Z6298,Z1178,Z1178⟩,⟨Z2147,Z7118,Z2147,Z2147⟩,⟨Z3352,Z7736,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z626 78),(R Z5281 u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1397,Z6524,Z1397,Z1397⟩,⟨Z2347,Z7260,Z2347,Z2347⟩,Z3591⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z5582 u62 62) u120 120) u126 126),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1653 96),Z6757,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2663,Z7435,Z2663,Z2663⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27060 ok27060)
