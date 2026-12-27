import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s31743 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 103915728511147) (lf 1135032459349426276) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928551661581) (lf 1080990369439416422) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194637) (lf 1153002877996924942) (lf 7584194637) (lf 7584194637))) (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1026922980225876026) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 1022418280549646358) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818464106941382832) (lf 7010456384819777716246) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416393367) (lf 123156846125100) (lf 12416393367) (lf 12416393367)) (node (lf 4094124077) (lf 1008923975818592300) (lf 4094124077) (lf 4094124077)) (node (lf 16980386013) (lf 855785090914435128) (lf 16980386013) (lf 16980386013)) (node (lf 136905641107641) (lf 8117360117232259432486) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1026915284316102788) (lf 1116994971095728186) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125907840311491) (lf 1144046255204073524) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 7231790286609372577804) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 1153030368875036732) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3490125) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 1144050653720461432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 9372081023002843512934) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484269) (lf 1153025967741452302) (lf 16980484269) (lf 16980484269))) (node (node (lf 112711552835723) (lf 3408255) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025196665124454420) (lf 1026933975342153806) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134155184308372) (lf 1022425977399590938) (lf 134155184308372) (lf 134155184308372)) (node (lf 1859763) (lf 7010510430214329516058) (lf 1859763) (lf 1859763))) (node (node (lf 837756402512576650) (lf 123156980359214) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16912982202) (lf 123156979679278) (lf 16912982202) (lf 16912982202)) (node (lf 1695903) (lf 936852083230507068) (lf 1695903) (lf 1695903)) (node (lf 14020088513050675347516) (lf 8117396151526836600880) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1035923583015338118) (lf 123159127375877) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 1144039658134208566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 8117261023746805940236) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162391) (lf 8560181070686570725444) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3342681) (lf 1105927) (lf 1105927)) (node (lf 105015240155303) (lf 918829992099020846) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300615) (lf 1044959917515800588) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 1153011674492731412) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842271574514024582) (lf 10603642885) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11511308765289750364200) (lf 139653010407550) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14430036119) (lf 1022435873675477028) (lf 14430036119) (lf 14430036119)) (node (lf 8523817079) (lf 1153024869035114522) (lf 8523817079) (lf 8523817079))) (node (node (lf 6241624085) (lf 15033491508) (lf 6241624085) (lf 6241624085)) (node (lf 140200551866543) (lf 1144037462332391470) (lf 140200551866543) (lf 140200551866543)) (node (lf 1153045214430691536) (lf 1022425980218163268) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 14093884496544902529086) (lf 7674728336952530599984) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879653541) (lf 1080981567239487574) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 1008923977966075980) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803273) (lf 1153018271025725452) (lf 136905372803273) (lf 136905372803273)) (lf 3375405))) (node (node (node (lf 1187975) (lf 3359083) (lf 1187975) (lf 1187975)) (node (lf 7583703085) (lf 138549069316148) (lf 7583703085) (lf 7583703085)) (node (lf 1513254010252525640) (lf 1022401787740766228) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 141303419363505) (lf 7674692292762348781588) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 801725406134829203) (lf 131951999639664) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 103916399583387) (lf 8855220876281263800364) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150593986187843141784) (lf 140752723427366) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 66528306077785) (lf 7231916400593078714404) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013838499) (lf 125353251864630) (lf 12013838499) (lf 12013838499)) (node (lf 499769) (lf 1144016568389681204) (lf 499769) (lf 499769)) (node (lf 134705812644005) (lf 1044959922616074328) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304358904033) (lf 1153025970560024632) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12550774955) (lf 136354475335800) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 1026943874168029262) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 8117423153333391573004) (lf 614443) (lf 614443)) (lf 3424567)))) (node (node (node (node (lf 286731) (lf 3195205) (lf 286731) (lf 286731)) (node (lf 103915460059277) (lf 1080990363332509798) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939107644646129676) (lf 1117024664016584816) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 7674584203072756809742) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (node (lf 12550824099) (lf 1135009371282964538) (lf 12550824099) (lf 12550824099)) (node (lf 5839151171) (lf 1022425977131155478) (lf 5839151171) (lf 5839151171)) (node (lf 958547) (lf 7674593214670058078230) (lf 958547) (lf 958547))) (node (node (lf 14564139161) (lf 1116987274514333740) (lf 14564139161) (lf 14564139161)) (node (lf 499765) (lf 1080987067414872108) (lf 499765) (lf 499765)) (node (lf 1843407) (lf 1022431476971077688) (lf 1843407) (lf 1843407)) (node (lf 136904835801273) (lf 7231952430489609371686) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 56628003266595) (lf 927853682484691020) (lf 56628003266595) (lf 56628003266595)) (node (lf 15369609413) (lf 1144016568389681206) (lf 15369609413) (lf 15369609413)) (node (lf 8781695141208057757862) (lf 8559955859918876213260) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211529) (lf 8560280145480326545468) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 837764099294576684) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 1022401787203895308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 1153040261392826382) (lf 8523751535) (lf 8523751535))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638441930775) (lf 1144027565653999694) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106587159) (lf 1044959918455324698) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131109) (lf 8117360110635189665818) (lf 8121131109) (lf 8121131109))) (node (node (lf 761883) (lf 1116988374025961518) (lf 761883) (lf 761883)) (node (lf 1564735) (lf 123156979695662) (lf 1564735) (lf 1564735)) (node (lf 17114456223) (lf 990895278759051324) (lf 17114456223) (lf 17114456223)) (node (lf 141304224719085) (lf 7231970450385677025328) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825541159) (lf 1026933973664432206) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 1144052852273938486) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 6936714439023520940044) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293463) (lf 1153049061109858372) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (node (lf 105015105904783) (lf 1080959578684653614) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040730831) (lf 1022413881966198798) (lf 16040730831) (lf 16040730831)) (node (lf 17114718415) (lf 7010555462912068419604) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456909) (lf 113260301967438) (lf 11879456909) (lf 11879456909)) (node (lf 136351858360472) (lf 1135032461027147876) (lf 136351858360472) (lf 136351858360472)) (node (lf 1777753) (lf 1022413883576811558) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 1153035864151556122) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014032031887) (lf 131948911951877) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650796044462) (lf 9371972905825460846638) (lf 139650796044462) (lf 139650796044462)) (node (lf 811043) (lf 1044959921273897028) (lf 811043) (lf 811043)) (node (lf 17249067255) (lf 1153035865627951152) (lf 17249067255) (lf 17249067255))) (node (node (lf 15637815465) (lf 1144031962157006934) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 1117015866581385292) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 7305739392490930634764) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522861))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 97318524526737) (lf 113260301500470) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513271052884082760) (lf 1022418280415428628) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507057856689) (lf 7305766418486741418004) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 83572884127876) (lf 138549069389948) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844221082) (lf 123156845461548) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1663131) (lf 1022421580829409328) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466033208) (lf 7674674287159932289060) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351717) (lf 138547391594550) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1117005965339246644) (lf 1597507) (lf 1597507)) (node (lf 8707908163813707907236) (lf 140753059471464) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141303956250849) (lf 7674737348549831868472) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 11745452171) (lf 138553498591356) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 1135030265225117774) (lf 13893198019) (lf 13893198019)) (node (lf 1941707) (lf 8117459182130410602508) (lf 1941707) (lf 1941707)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 130304812916909) (lf 1117019159478976519) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 1144050659827368056) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 8117315068041846112270) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286629) (lf 123158993813580) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443449541) (lf 1022407285701640218) (lf 16443449541) (lf 16443449541)) (node (lf 811091) (lf 7674674279463350894614) (lf 811091) (lf 811091))) (node (node (lf 1270046982567772170) (lf 95666437521454) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1024061) (lf 8855464070661142249516) (lf 1024061) (lf 1024061)) (node (lf 17114603735) (lf 1044959920468590648) (lf 17114603735) (lf 17114603735)) (node (lf 9187586568371679461560) (lf 7231979452087373643814) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88859811084653856798556166) (lf 1026932874152804428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 123159664312374) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 7010438364923710062604) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326217) (lf 8117459209618201296958) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3260753) (lf 106501) (lf 106501)) (node (lf 26941189316623) (lf 1026915283644481580) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1022418279878557708) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 6936669407425293664276) (lf 7449927759) (lf 7449927759))) (node (node (lf 1216014781350232070) (lf 126452897726469) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 93696104730989123407855638) (lf 1117010365936238678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713788998) (lf 1022418281489170468) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852564533) (lf 7674674281662374150170) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241345549) (lf 8925921332) (lf 6241345549) (lf 6241345549)) (node (lf 4228309039) (lf 9371783754641110941742) (lf 4228309039) (lf 4228309039)) (node (lf 17248821469) (lf 140750105632828) (lf 17248821469) (lf 17248821469)) (node (lf 139104127525053) (lf 8117414165925346115632) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7046766629) (lf 1135020364721520718) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 1026943872825851962) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835916005) (lf 6789149493632830849036) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195173) (lf 1153049061915164752) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651726) (lf 10603642932) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040714439) (lf 1022424877082640398) (lf 16040714439) (lf 16040714439)) (node (lf 62129454063665) (lf 6936804515414115024916) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 15033680005) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665770) (lf 1144040759793533030) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 189124053770312) (lf 1022421580158320678) (lf 189124053770312) (lf 189124053770312)) (node (lf 7986798647) (lf 1153049058291286042) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671546511) (lf 138547391594548) (lf 10671546511) (lf 10671546511)) (node (lf 1144019321196232862) (lf 9372080992216517935150) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 1022438074980466758) (lf 1859747) (lf 1859747)) (node (lf 17114783935) (lf 7010609525898806263864) (lf 17114783935) (lf 17114783935))) (node (node (lf 3020251171) (lf 125359359058020) (lf 3020251171) (lf 3020251171)) (node (lf 14027399365) (lf 8855464088253328293964) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 8560117989505461846028) (lf 909421) (lf 909421)) (lf 3211569))) (node (node (node (lf 1253521) (lf 3457393) (lf 1253521) (lf 1253521)) (node (lf 132503030833321) (lf 126454441230390) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 1022424877485293588) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314385) (lf 7674728321559367811092) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1252047976952643590) (lf 139648581034110) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1548349) (lf 1144008871808237612) (lf 1548349) (lf 1548349)) (node (lf 191323345494092) (lf 1022431476434206768) (lf 191323345494092) (lf 191323345494092)) (node (lf 141303956299961) (lf 7674692301558441803812) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88255274378863047984037892) (lf 139647037456438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 131956428636212) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 7674485122781442850828) (lf 57731273252903) (lf 57731273252903)) (node (lf 1157564759124345056) (lf 1153049060304551992) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 26941055131685) (lf 139653010219134) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663115) (lf 1117015867252473942) (lf 1663115) (lf 1663115)) (node (lf 1958059) (lf 1153035863212032012) (lf 1958059) (lf 1958059)) (lf 3506491)))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 1135039056419192944) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 9372063007504822370404) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484325) (lf 8117360104038119899150) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 1135019266887614540) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482261) (lf 1022418280818081818) (lf 16443482261) (lf 16443482261)) (node (lf 2007267) (lf 1153042460952985622) (lf 2007267) (lf 2007267))) (node (node (lf 10671579275) (lf 927837189676056622) (lf 10671579275) (lf 10671579275)) (node (lf 8389107757) (lf 9372026947921477763116) (lf 8389107757) (lf 8389107757)) (node (lf 1761487) (lf 882808887701962812) (lf 1761487) (lf 1761487)) (node (lf 1040507) (lf 7674728331454972461094) (lf 1040507) (lf 1040507))) (node (node (lf 783718705347707014) (lf 1117004865827602439) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630151012419) (lf 131956428636214) (lf 56630151012419) (lf 56630151012419)) (node (lf 66528037642343) (lf 6789095450437302304780) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244303) (lf 1153035866567475262) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155205) (lf 3211609) (lf 1155205) (lf 1155205)) (node (lf 34637770711055) (lf 1144008873956327468) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364581849158054887438) (lf 1022425976460066828) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449731119) (lf 1153006176934510612) (lf 7449731119) (lf 7449731119))) (node (node (lf 6420178585566483398790) (lf 95668115906606) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 66524279136309) (lf 126458870874214) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384919) (lf 1022424878559035428) (lf 14564384919) (lf 14564384919)) (node (lf 16980549861) (lf 7305757414586021543962) (lf 16980549861) (lf 16980549861))) (node (node (lf 499725) (lf 117656670355508) (lf 499725) (lf 499725)) (node (lf 69823216705591) (lf 1026943872020545582) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961617) (lf 1022435875420307518) (lf 123709890961617) (lf 123709890961617)) (node (lf 1153060608667254972) (lf 7674701315354766327856) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 11342766245) (lf 123159664697430) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 1135030263882940474) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803301) (lf 6789194529629104635916) (lf 136905372803301) (lf 136905372803301)) (lf 3227943))) (node (node (node (lf 598021) (lf 3211625) (lf 598021) (lf 598021)) (node (lf 3288719405) (lf 15033679924) (lf 3288719405) (lf 3288719405)) (node (lf 8781587041621250719886) (lf 1022438071222370318) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419363561) (lf 8117396136133673811988) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013707411) (lf 126454441230341) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559979) (lf 1135043456143425656) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711950553) (lf 1022431475763118118) (lf 16711950553) (lf 16711950553)) (node (lf 16712130775) (lf 1153012775078117412) (lf 16712130775) (lf 16712130775))) (node (node (lf 2617548835) (lf 112159112134710) (lf 2617548835) (lf 2617548835)) (node (lf 4228325425) (lf 138546787041332) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280644) (lf 1022438075651555408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304359002353) (lf 1153024871048380472) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3959775267) (lf 131956428636165) (lf 3959775267) (lf 3959775267)) (node (lf 15638077641) (lf 8855473095452583051340) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 7674692288364302270476) (lf 892971) (lf 892971)) (lf 3424565))) (node (node (node (lf 1646745) (lf 3424627) (lf 1646745) (lf 1646745)) (node (lf 8855234388183685070992) (lf 139648580960310) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353737) (lf 1022438071625023508) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107210014928) (lf 8560280123490093989908) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 963853893275631750) (lf 94566925910060) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107771) (lf 1008908582655574060) (lf 8389107771) (lf 8389107771)) (node (lf 1810637) (lf 140749300326448) (lf 1810637) (lf 1810637)) (node (lf 141303956283625) (lf 7674728330355460833316) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 774711505958748292) (lf 1026922976333217797) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681079912863791333380) (lf 1080989262411497524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 6493920523659648335884) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195139) (lf 8560145037491505184828) (lf 3195139) (lf 3195139))) (node (node (lf 90673421238059478307651620) (lf 1080989263955099748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 1080989269927788644) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986468854513834) (lf 1153049057351761932) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3408193))))) (node (node (node (node (node (lf 286725) (lf 3391811) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 1144039658604183652) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 1117019166458445926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194605) (lf 6936651389728249266190) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 1035930179480633402) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906966672) (lf 846759199962005526) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818463007429755056) (lf 8117261029244364079126) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563877015) (lf 1026915281966759980) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860077) (lf 8855401020266358947884) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218701) (lf 1022421581366280248) (lf 139103322218701) (lf 139103322218701)) (node (lf 141303956185305) (lf 8560081975002093977638) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1368103) (lf 1135009369605242938) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 1144050653250650164) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 7305577262904345001996) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 8117504244514963456060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3359055) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486540) (lf 1144052852743716988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 1022395190134030348) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906480301) (lf 7674728318260832927758) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 1080977170870698062) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134154915709076) (lf 1022431474957811738) (lf 134154915709076) (lf 134154915709076)) (node (lf 135256306630834) (lf 8117315074638915878938) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 221205) (lf 1026916381478387758) (lf 221205) (lf 221205)) (node (lf 138551150198956) (lf 1026916379263402030) (lf 138551150198956) (lf 138551150198956)) (node (lf 2089119) (lf 1022431477239513148) (lf 2089119) (lf 2089119)) (node (lf 14020088513050675216444) (lf 8560118009296671146032) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1384489) (lf 123159127826510) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1144040757645852726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 1153006176397639692) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211543) (lf 8560226106682844512324) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3277149) (lf 122887) (lf 122887)) (node (lf 97318524477583) (lf 927837191353778222) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 140752723214348) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718439) (lf 6789149498030877360148) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 10604290102) (lf 9731956877) (lf 9731956877)) (node (lf 12416516248) (lf 1035953269224816740) (lf 12416516248) (lf 12416516248)) (node (lf 16577650839) (lf 1022438072698765348) (lf 16577650839) (lf 16577650839)) (node (lf 8121147495) (lf 8117450182627737239578) (lf 8121147495) (lf 8121147495))) (node (node (lf 6241624077) (lf 125353251864628) (lf 6241624077) (lf 6241624077)) (node (lf 140200551866527) (lf 8486529190285791756334) (lf 140200551866527) (lf 140200551866527)) (node (lf 827491) (lf 1022431477776384068) (lf 827491) (lf 827491)) (node (lf 1720444884832141374) (lf 1153029268558086192) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12416524453) (lf 1080981567373705302) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 1026943874033811532) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803241) (lf 6936804511016068513804) (lf 136905372803241) (lf 136905372803241)) (lf 3391789))) (node (node (node (lf 1253511) (lf 3391851) (lf 1253511) (lf 1253511)) (node (lf 7583703081) (lf 139648580960308) (lf 7583703081) (lf 7583703081)) (node (lf 12396716465226540220488) (lf 1022407285298987028) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507191877809) (lf 8117414150532183326740) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 136350046134392) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 9371729710346070769708) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810635) (lf 1022418282294476848) (lf 1810635) (lf 1810635)) (node (lf 66527500640313) (lf 7674638258362913259556) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476983971) (lf 126452763508790) (lf 11476983971) (lf 11476983971)) (node (lf 499761) (lf 123158993141812) (lf 499761) (lf 499761)) (node (lf 128108474179749) (lf 140752723837016) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304224751857) (lf 7674728341350577111096) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11611234443) (lf 138553498501125) (lf 11611234443) (lf 11611234443)) (node (lf 13758980291) (lf 1035951073422786638) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 1153025967607234572) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473719)))) (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 1080990363466727526) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 1135039062526099568) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 1153011674090078222) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 1144016570537721914) (lf 12550824083) (lf 12550824083)) (node (lf 14832836805) (lf 1022431474689376278) (lf 14832836805) (lf 14832836805)) (node (lf 958515) (lf 6936768487716607623190) (lf 958515) (lf 958515))) (node (node (lf 1269787) (lf 1135001673023848492) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 1117015864433901612) (lf 8389107765) (lf 8389107765)) (node (lf 2089185) (lf 1022435875017654328) (lf 2089185) (lf 2089185)) (node (lf 9445854497302812360920) (lf 7674674288259443916838) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 56628540137507) (lf 963882479369502796) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412634141899923931268) (lf 123158993141814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 1153002877862707212) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227913) (lf 1153042463503122492) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3490127) (lf 1597603) (lf 1597603)) (node (lf 26941189349415) (lf 918828892587393068) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 1022407284762116108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211023) (lf 1153049057485979662) (lf 7584211023) (lf 7584211023))) (node (node (lf 918828891648401540) (lf 113258757996549) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772698647) (lf 123159664902230) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 140752723329050) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121131061) (lf 1153018271965249562) (lf 8121131061) (lf 8121131061))) (node (node (lf 1812111373) (lf 1135002772535476270) (lf 1812111373) (lf 1812111373)) (node (lf 4228341815) (lf 1144009971319881774) (lf 4228341815) (lf 4228341815)) (node (lf 1144037465017401502) (lf 1022438074309378108) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 141304224719037) (lf 7305757426680649449520) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7046766631) (lf 1080977169192976462) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 1008918479199895610) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 7674584201973245181964) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326231) (lf 1153042464174211142) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1171591) (lf 3391845) (lf 1171591) (lf 1171591)) (node (lf 7010555477762724118670) (lf 1116988375703683118) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448463) (lf 1022418280012775438) (lf 14027448463) (lf 14027448463)) (node (lf 17114718383) (lf 7674638249566820237332) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 117658348462166) (lf 14026940557) (lf 14026940557)) (node (lf 136351858360472) (lf 1144039660281905252) (lf 136351858360472) (lf 136351858360472)) (node (lf 189121973370952) (lf 1022418281623388198) (lf 189121973370952) (lf 189121973370952)) (node (lf 8523800663) (lf 8117540254620284813338) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671579279) (lf 131950321729588) (lf 10671579279) (lf 10671579279)) (node (lf 139650796044446) (lf 8855473078959908634670) (lf 139650796044446) (lf 139650796044446)) (node (lf 1876195) (lf 140752723673156) (lf 1876195) (lf 1876195)) (node (lf 141304358953151) (lf 1153040263674527792) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15637881001) (lf 125359358771205) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 1135030265090900044) (lf 14027399367) (lf 14027399367)) (node (lf 9150634525732254580904) (lf 7674674273965792755724) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359023))) (node (node (node (lf 1253509) (lf 3375473) (lf 1253509) (lf 1253509)) (node (lf 132503030849709) (lf 117658348077110) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085573325) (lf 846758100450377748) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419347153) (lf 7674701299961603538964) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1237015) (lf 138549069316103) (lf 1237015) (lf 1237015)) (node (lf 855787295844155546) (lf 1080958476085526572) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14765605018) (lf 1022424879364341808) (lf 14765605018) (lf 14765605018)) (node (lf 13872496542763149099064) (lf 8560118002699601379364) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 55528894308389) (lf 139646432886789) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294659) (lf 123159664312372) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 5460875833932270125068) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 9482770506747171700960) (lf 1153035866164822072) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 12550758563) (lf 139653010145285) (lf 12550758563) (lf 12550758563)) (node (lf 1695947) (lf 1144037464479875150) (lf 1695947) (lf 1695947)) (node (lf 1941675) (lf 1153030365653811212) (lf 1941675) (lf 1941675)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 1135033558861054054) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 1144052858850623612) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980517101) (lf 1153012773601722382) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286613) (lf 1026932875830526028) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564237461) (lf 1022408385213284378) (lf 14564237461) (lf 14564237461)) (node (lf 811059) (lf 7010609507207108591638) (lf 811059) (lf 811059))) (node (node (lf 102815008776339) (lf 95666437537838) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094074925) (lf 9371972904725949218860) (lf 4094074925) (lf 4094074925)) (node (lf 15101255839) (lf 140752723574840) (lf 15101255839) (lf 15101255839)) (node (lf 9445854497302006923448) (lf 7674701309857208188966) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 88859811120682653817520134) (lf 1035940073541779532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630151028807) (lf 1026938369496236086) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 8117243009348296425484) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195149) (lf 1153030369009254462) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3342673) (lf 172037) (lf 172037)) (node (lf 34637904994319) (lf 1080958479173025836) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523139599) (lf 846753702403866636) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449927727) (lf 7010456383720266088468) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961593105863866925062) (lf 131950455947269) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93696104730988573316399126) (lf 1135024764445753430) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104419557713788950) (lf 846766896543399972) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980582645) (lf 8117396139432208695322) (lf 16980582645) (lf 16980582645))) (node (node (lf 172045) (lf 102263507337268) (lf 172045) (lf 172045)) (node (lf 8523341879) (lf 1008918478394589230) (lf 8523341879) (lf 8523341879)) (node (lf 15101272273) (lf 140752723607612) (lf 15101272273) (lf 15101272273)) (node (lf 1153060609204256988) (lf 8560136023695180660784) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3825606697) (lf 1144027563976278094) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 1035951072080609338) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 7010510422517748121612) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 1153042465382170712) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335879) (lf 3424615) (lf 335879) (lf 335879)) (node (lf 8781505959783715618958) (lf 102265185058868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893165199) (lf 1022425976594284558) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510992464) (lf 7010591491709087449108) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812127763) (lf 15033680007) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665754) (lf 1117024659587399792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272279) (lf 1022424878693253158) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 6789149506826970382372) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819095703) (lf 139646903238708) (lf 12819095703) (lf 12819095703)) (node (lf 4228358201) (lf 113254932594740) (lf 4228358201) (lf 4228358201)) (node (lf 1876069) (lf 1044959921408114758) (lf 1876069) (lf 1876069)) (node (lf 17114718399) (lf 7674692312553558081592) (lf 17114718399) (lf 17114718399))) (node (node (lf 3959791659) (lf 126458870415365) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 9150611993433217990732) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 1153022669072302092) (lf 893027) (lf 893027)) (lf 3244337))) (node (node (node (lf 1384593) (lf 3482023) (lf 1384593) (lf 1384593)) (node (lf 132503030833297) (lf 131951999451190) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579145) (lf 1022425976996937748) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314353) (lf 8117459186528457113620) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1252047979033059334) (lf 783720902088310828) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 4094124085) (lf 123156845477932) (lf 4094124085) (lf 4094124085)) (node (lf 1843421) (lf 936845487771353136) (lf 1843421) (lf 1843421)) (node (lf 136905775456473) (lf 1153024869706203172) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88255274414891845003001860) (lf 918836587491065914) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1017924579749298371) (lf 136354475212852) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 108203214782563847118798918) (lf 8117206980551277395980) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 1157564758855909600) (lf 7231979464182001549372) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 24741897609229) (lf 1035953267547095140) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1135030265761988694) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 8117540246923703418892) (lf 1859787) (lf 1859787)) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 1144046255673950320) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 9372081021903331885156) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 1153022669206519822) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 1144026466142371916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443285653) (lf 846761398985261082) (lf 16443285653) (lf 16443285653)) (node (lf 2007219) (lf 6936714446720102334490) (lf 2007219) (lf 2007219))) (node (node (lf 12550660251) (lf 963865986695086126) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021037) (lf 9372062976718496792620) (lf 139100906021037) (lf 139100906021037)) (node (lf 2089175) (lf 1022424880169648188) (lf 2089175) (lf 2089175)) (node (lf 1007675) (lf 1153029267886997542) (lf 1007675) (lf 1007675))) (node (node (lf 8486285992611741450374) (lf 1135019265209892940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687883331) (lf 136354475212854) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243913) (lf 6936669403027247153164) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293455) (lf 1153042463637340222) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1220741) (lf 3227993) (lf 1220741) (lf 1220741)) (node (lf 91277957943850287122169894) (lf 95668115243054) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920481182758551566) (lf 1022431474018287628) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194343) (lf 6789140490831622602772) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600770206283894702214) (lf 95668115922990) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825655849) (lf 131956429013104) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 1022425978070679588) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072821) (lf 7674692296060883664922) (lf 2072821) (lf 2072821))) (node (node (lf 761869) (lf 15032811525) (lf 761869) (lf 761869)) (node (lf 69823216705583) (lf 1080987067549089838) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345474265) (lf 1044959920871243838) (lf 141302345474265) (lf 141302345474265)) (node (lf 1139544861982818492) (lf 8117423173124600873008) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 11879653543) (lf 123159664312327) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 1144037463137697850) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388489) (lf 6936768482219049484300) (lf 132506789388489) (lf 132506789388489)) (lf 3260711))) (node (node (node (lf 598057) (lf 3260777) (lf 598057) (lf 598057)) (node (lf 62125695688749) (lf 125354929586228) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 1044959917650018318) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 8560117993903508357140) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403111059) (lf 126454441484390) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 1144050655398183032) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272217) (lf 1022435873809694758) (lf 15101272217) (lf 15101272217)) (node (lf 17114783975) (lf 6789194542823244169252) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422871587) (lf 117656670355510) (lf 3422871587) (lf 3422871587)) (node (lf 516153) (lf 139646432886836) (lf 516153) (lf 516153)) (node (lf 107598678076773038304280612) (lf 1044959922079203408) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304359002337) (lf 7674701319752812838968) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3959775243) (lf 131956428808304) (lf 3959775243) (lf 3959775243)) (node (lf 15638143177) (lf 9150621000632472748108) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 8117414146134136815628) (lf 909411) (lf 909411)) (lf 3473717))) (node (node (node (lf 1646761) (lf 3539315) (lf 1646761) (lf 1646761)) (node (lf 1080961229026328720) (lf 918836589168787514) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353681) (lf 1044959918052671508) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107210014896) (lf 1153042460818767892) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 963857191877664902) (lf 837764097616855084) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33539064504365) (lf 9371783753541599313964) (lf 33539064504365) (lf 33539064504365)) (node (lf 2072797) (lf 140752723509296) (lf 2072797) (lf 2072797)) (node (lf 141303956283577) (lf 1153049058962374692) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8412490009117514285188) (lf 1026922978548154426) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 1144039658134208564) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805324288199) (lf 6789068428839538032652) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227907) (lf 1153025970828460092) (lf 3227907) (lf 3227907))) (node (node (lf 90673421238059478307651596) (lf 1117018059967332357) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59929625501773) (lf 1117018066946818148) (lf 59929625501773) (lf 59929625501773)) (node (lf 1941613) (lf 7010429358823966933006) (lf 1941613) (lf 1941613)) (lf 3440961))))) (node (node (node (node (node (lf 548869) (lf 3490115) (lf 548869) (lf 548869)) (node (lf 103915460059301) (lf 1144039658134208519) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827885064449117683724) (lf 1135033564967960678) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501029) (lf 7305586271203111387150) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812062219) (lf 3449251) (lf 1812062219) (lf 1812062219)) (node (lf 3959857203) (lf 1080966175754420282) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906933904) (lf 1022420479572934678) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974965) (lf 6936723451720333836310) (lf 974965) (lf 974965))) (node (node (lf 12416393365) (lf 1035922481221517356) (lf 12416393365) (lf 12416393365)) (node (lf 8389107771) (lf 1026943871886327852) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 1022424879901212728) (lf 16980353229) (lf 16980353229)) (node (lf 141303956185273) (lf 6936804525309719674918) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 30239724216359) (lf 1144016568860000314) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 1144052852273938484) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394310) (lf 7674512144379207122956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3383707) (lf 1153035866433257532) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3408207) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 94568603615276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1022398488668962828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1153029266276384782) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 3473791) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772796967) (lf 1117005967889727566) (lf 31339772796967) (lf 31339772796967)) (node (lf 134155184144532) (lf 1022435873004388378) (lf 134155184144532) (lf 134155184144532)) (node (lf 2007157) (lf 6789194537325686030362) (lf 2007157) (lf 2007157))) (node (node (lf 221197) (lf 1035923580733145134) (lf 221197) (lf 221197)) (node (lf 138551150198956) (lf 1080959575597154350) (lf 138551150198956) (lf 138551150198956)) (node (lf 14430101663) (lf 972880880249536572) (lf 14430101663) (lf 14430101663)) (node (lf 14020088513050138345532) (lf 1153022671488221232) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2751782949) (lf 123159127842894) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 1144046255204073526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227529) (lf 6493992581253686394892) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227927) (lf 1153035866970128452) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 105015240155279) (lf 123156980547630) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448519) (lf 1022398488803180558) (lf 14027448519) (lf 14027448519)) (node (lf 16040911055) (lf 6789194534027151147028) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456911) (lf 10604306486) (lf 11879456911) (lf 11879456911)) (node (lf 16644513960) (lf 1080989265498603620) (lf 16644513960) (lf 16644513960)) (node (lf 135804116066455) (lf 1044959919126413348) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 8117459189826991996954) (lf 8121147479) (lf 8121147479))) (node (node (lf 105014032031895) (lf 125351036878855) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551768223) (lf 8855464071760653877294) (lf 140200551768223) (lf 140200551768223)) (node (lf 843875) (lf 1022435875822960708) (lf 843875) (lf 843875)) (node (lf 1720444884832075838) (lf 1153030368069730352) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 15637749925) (lf 1117010364258517078) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 1035951073288568908) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063176) (lf 7010591487311040937996) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440941))) (node (node (node (lf 1384583) (lf 3457387) (lf 1384583) (lf 1384583)) (node (lf 11216124826914795126824) (lf 102265185058870) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1513271052884099148) (lf 1022408384810631188) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 141303419347177) (lf 8560136008302017871892) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1243022085866012676) (lf 136350046150776) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105015911211163) (lf 94561624293420) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810587) (lf 846773493613166640) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164312) (lf 1153018272636338212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013854883) (lf 131950321729590) (lf 12013854883) (lf 12013854883)) (node (lf 466993) (lf 123159127375924) (lf 466993) (lf 466993)) (node (lf 9003074085041039229124) (lf 1044959922884509788) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304224751841) (lf 8560172056890246201400) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11745452195) (lf 138553498574972) (lf 11745452195) (lf 11745452195)) (node (lf 1679563) (lf 1080987069696573518) (lf 1679563) (lf 1679563)) (node (lf 1958125) (lf 8117450174931155845132) (lf 1958125) (lf 1958125)) (lf 3522871)))) (node (node (node (node (lf 548883) (lf 3260741) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 1117019159478976517) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 1144046261780856944) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389500973) (lf 6936723447322287325198) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 102266595197074) (lf 927853684028194892) (lf 102266595197074) (lf 102266595197074)) (node (lf 16443482329) (lf 1022438071759241238) (lf 16443482329) (lf 16443482329)) (node (lf 974947) (lf 1153018271696814102) (lf 974947) (lf 974947))) (node (node (lf 3959644179) (lf 1144008872278605868) (lf 3959644179) (lf 3959644179)) (node (lf 499757) (lf 1135030262943416364) (lf 499757) (lf 499757)) (node (lf 1843359) (lf 990893079735795768) (lf 1843359) (lf 1843359)) (node (lf 9445854497302812360888) (lf 8560118003799113007142) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 56628540203047) (lf 123158993608780) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 123159127375926) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 6124994649384040972300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260681) (lf 1153049060572987452) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 963864888861179948) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 1022408384273760268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 6493947549655459119124) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 15033475079) (lf 1171471) (lf 1171471)) (node (lf 34638307581975) (lf 1026938373388664918) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1022408385884373028) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 6936804518712649908250) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093861909) (lf 1144009971790233646) (lf 4093861909) (lf 4093861909)) (node (lf 4228341807) (lf 7896044228741662457902) (lf 4228341807) (lf 4228341807)) (node (lf 15101305049) (lf 1044938474623098940) (lf 15101305049) (lf 15101305049)) (node (lf 141304224653501) (lf 7674692308155511570480) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3288670245) (lf 1080977169327194190) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1008919578711539770) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 8117306059743079727116) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195163) (lf 1153049061244076102) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 1135002774213197870) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 846754801915494414) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 8117360107336654782484) (lf 16040714415) (lf 16040714415))) (node (node (lf 14027202705) (lf 117658348478550) (lf 14027202705) (lf 14027202705)) (node (lf 136351858360472) (lf 1117019162029260902) (lf 136351858360472) (lf 136351858360472)) (node (lf 1549304248486510664) (lf 846767996055027750) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8523800631) (lf 8560280126788628873242) (lf 8523800631) (lf 8523800631))) (node (node (lf 12819095707) (lf 136348368306228) (lf 12819095707) (lf 12819095707)) (node (lf 1144019321196232862) (lf 9150620984139798331438) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892579) (lf 1022431477910601798) (lf 1892579) (lf 1892579)) (node (lf 17249067247) (lf 1153042462697816112) (lf 17249067247) (lf 17249067247))) (node (node (lf 1400875) (lf 125359359041636) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 1144037464345657420) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579047833768) (lf 7969822179145682452492) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440943))) (node (node (node (lf 1384581) (lf 3408241) (lf 1384581) (lf 1384581)) (node (lf 132503030849705) (lf 15033679926) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178595533) (lf 1022420479438716948) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347121) (lf 8117423157731438084116) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 47832446984211) (lf 138549069406332) (lf 47832446984211) (lf 47832446984211)) (node (lf 846779546229620890) (lf 1116987273641361452) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810525) (lf 1022425978875985968) (lf 1810525) (lf 1810525)) (node (lf 141303956300009) (lf 1153022670682914852) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 55528894341157) (lf 139646903238710) (lf 55528894341157) (lf 55528894341157)) (node (lf 97322144410151951708749891) (lf 125359358771252) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074083391570215076) (lf 6124958620587021942796) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1157564759124410608) (lf 8560280143281303289912) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 12550758539) (lf 139653010202750) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 1035951073959657558) (lf 13893197963) (lf 13893197963)) (node (lf 1958115) (lf 8117504218126684389388) (lf 1958115) (lf 1958115)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 1144040758115811430) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 9371981942711529554020) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177933) (lf 6936768483318561112078) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 1080976071359070284) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449493) (lf 1022413882771505178) (lf 16443449493) (lf 16443449493)) (node (lf 111830139851395718072385586) (lf 1153024868766679062) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671579283) (lf 837765197128482862) (lf 10671579283) (lf 10671579283)) (node (lf 68723570810925) (lf 8855473077860397006892) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114603727) (lf 855787289937690684) (lf 17114603727) (lf 17114603727)) (node (lf 9445854496202495295672) (lf 8117423167627042734118) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 127005338443943) (lf 1080976069681348684) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687899719) (lf 125359358771254) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 1153003977374351372) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162383) (lf 8117504245614475083838) (lf 3162383) (lf 3162383)))) (node (node (node (lf 303109) (lf 3424599) (lf 303109) (lf 303109)) (node (lf 25841409253391) (lf 1116987276192055340) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 1022420478901846028) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 7674539170375017906196) (lf 8523735119) (lf 8523735119))) (node (node (lf 1216014783430647814) (lf 139646903238663) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1515577) (lf 1144031963700510806) (lf 1515577) (lf 1515577)) (node (lf 14564384967) (lf 1022420480512458788) (lf 14564384967) (lf 14564384967)) (node (lf 16712114405) (lf 1153022670011826202) (lf 16712114405) (lf 16712114405))) (node (node (lf 499733) (lf 112159112134708) (lf 499733) (lf 499733)) (node (lf 8523341871) (lf 1008919577906233390) (lf 8523341871) (lf 8523341871)) (node (lf 17248821465) (lf 140750105829436) (lf 17248821465) (lf 17248821465)) (node (lf 1153060609204256956) (lf 1153024870511509552) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 7046832169) (lf 1144027564110495822) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 1080987068354396218) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 7674593209172499939340) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309861) (lf 1153049062720471132) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598023) (lf 3457383) (lf 598023) (lf 598023)) (node (lf 8781505959233624260750) (lf 112160789856308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 936826794463068174) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992432) (lf 7231952420594004721684) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10134659219) (lf 125354929856612) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 1135039058096914544) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885015) (lf 1022425978204897318) (lf 16711885015) (lf 16711885015)) (node (lf 17114800375) (lf 7010510435711887654948) (lf 17114800375) (lf 17114800375))) (node (node (lf 12819095695) (lf 139647037456436) (lf 12819095695) (lf 12819095695)) (node (lf 4228358193) (lf 15032827956) (lf 4228358193) (lf 4228358193)) (node (lf 64328477483045) (lf 140752723689542) (lf 64328477483045) (lf 64328477483045)) (node (lf 1153061708850118846) (lf 8117414170323392626744) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 3020251147) (lf 126458870415367) (lf 3020251147) (lf 3020251147)) (node (lf 15638012101) (lf 9298185946023162839116) (lf 15638012101) (lf 15638012101)) (node (lf 1007725) (lf 7010609501709550452748) (lf 1007725) (lf 1007725)) (lf 3309873))) (node (node (node (lf 1646737) (lf 3506545) (lf 1646737) (lf 1646737)) (node (lf 797232803100295312) (lf 136350046027830) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132506252353741) (lf 1022431474555158548) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506789224625) (lf 8117504222524730900500) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 711652314142883974) (lf 783720902222528556) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094124077) (lf 1080958476085542956) (lf 4094124077) (lf 4094124077)) (node (lf 15101305037) (lf 1022438073504071728) (lf 15101305037) (lf 15101305037)) (node (lf 136905775456441) (lf 7674701308757696561188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 125905692565667) (lf 123157785649210) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 138553498501172) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 5682263784414951669772) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1157563659344281824) (lf 7969849227131725791292) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 26941055082509) (lf 1035953267681312868) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1144037465016746070) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 8560280119092047478796) (lf 1859755) (lf 1859755)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 6936768500368374268044) (lf 1135043454465704056) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 9372026979807314968678) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 1153024868229808142) (lf 15906676909) (lf 15906676909))) (node (node (lf 5167751181) (lf 3359103) (lf 5167751181) (lf 5167751181)) (node (lf 93091568025198314593337380) (lf 963883580558852174) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134155184308420) (lf 1022420479841370138) (lf 134155184308420) (lf 134155184308420)) (node (lf 2023651) (lf 8117306067439661121562) (lf 2023651) (lf 2023651))) (node (node (lf 12550627475) (lf 123156979630085) (lf 12550627475) (lf 12550627475)) (node (lf 12685099180) (lf 9372080991117006307372) (lf 12685099180) (lf 12685099180)) (node (lf 1761439) (lf 891816086956720188) (lf 1761439) (lf 1761439)) (node (lf 2072701) (lf 6936804530807277813808) (lf 2072701) (lf 2072701))) (node (node (lf 1035920284480454790) (lf 1144026464464650316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 138553498501174) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 7010456379322219577356) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326223) (lf 1153049060707205182) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1351813) (lf 3277145) (lf 1351813) (lf 1351813)) (node (lf 97318524510375) (lf 95668115259438) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920481182758518798) (lf 1022435872064864268) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 17114734831) (lf 7231862348601457147924) (lf 17114734831) (lf 17114734831))) (node (node (lf 7600842263877932630150) (lf 10604290100) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639543) (lf 136354475524216) (lf 8120639543) (lf 8120639543)) (node (lf 119311441649815) (lf 936838889090973732) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007269) (lf 8117414153830718210074) (lf 2007269) (lf 2007269))) (node (node (lf 761917) (lf 15033475124) (lf 761917) (lf 761917)) (node (lf 69823216672815) (lf 1117015864568119342) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345474257) (lf 140750239850558) (lf 141302345474257) (lf 141302345474257)) (node (lf 2089087) (lf 8560145030894435418160) (lf 2089087) (lf 2089087))) (node (node (lf 12416524455) (lf 123159664713814) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 9371972912422530613306) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 7674638245168773726220) (lf 136904835899593) (lf 136904835899593)) (lf 3309863))) (node (node (node (lf 1188989886728814596) (lf 3309929) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 3288719401) (lf 131951999451188) (lf 3288719401) (lf 3288719401)) (node (lf 44535523156041) (lf 140752723230734) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192074417) (lf 1153022669609173012) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 126454441500774) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 1144052854421438588) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885001) (lf 1022438072832983078) (lf 16711885001) (lf 16711885001)) (node (lf 16577781975) (lf 6936768495413189017636) (lf 16577781975) (lf 16577781975))) (node (node (lf 11208532131) (lf 15033475126) (lf 11208532131) (lf 11208532131)) (node (lf 516145) (lf 123157785034804) (lf 516145) (lf 516145)) (node (lf 107598678076771388835266596) (lf 140752723771472) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304358969585) (lf 8117423177522647384120) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11745468587) (lf 131956428636167) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 9371981929517390020684) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 8560136003903971360780) (lf 909355) (lf 909355)) (lf 3522869))) (node (node (node (lf 7379454317793767374980) (lf 3252619) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1080961229026295952) (lf 963872585442574394) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855446076609906966728) (lf 140752723279892) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8892402629997261095088) (lf 1153049057888632852) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963857191810515078) (lf 918828890909671468) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094124085) (lf 1008918478260371500) (lf 4094124085) (lf 4094124085)) (node (lf 16980353229) (lf 846777891659677752) (lf 16980353229) (lf 16980353229)) (node (lf 136905641238745) (lf 6789194543922755797030) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1026913085091496068) (lf 1035930177802911802) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11953940561512800755716) (lf 1080990361923141684) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805324288167) (lf 6936642381429482881036) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293443) (lf 1153029269363392572) (lf 3293443) (lf 3293443))) (node (node (lf 90673421238057828838834188) (lf 1117018060839911524) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140365) (lf 1135032465456332900) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194661) (lf 7674512145478718750734) (lf 7584194661) (lf 7584194661)) (lf 3473729))))) (node (node (node (node (node (lf 155659) (lf 3178821) (lf 155659) (lf 155659)) (node (lf 95119232770189) (lf 1144039658738401380) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 1144040764222718054) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 1153003977508569102) (lf 7315693645) (lf 7315693645))) (node (node (lf 9597722763) (lf 3473785) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 1116994972773449786) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609772716176) (lf 1022424877619511318) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958563) (lf 7305658333195195957270) (lf 958563) (lf 958563))) (node (node (lf 14563877013) (lf 1080958477495304236) (lf 14563877013) (lf 14563877013)) (node (lf 4094074925) (lf 1035951071141085228) (lf 4094074925) (lf 4094074925)) (node (lf 1843415) (lf 1022425979412856888) (lf 1843415) (lf 1843415)) (node (lf 141303956054201) (lf 7010591501604692099110) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 56628540153895) (lf 927853682350473292) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369576645) (lf 123157785034806) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394278) (lf 8117234002149041668108) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178761) (lf 1153040264479834172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3440975) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 94568603631660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 1022399588180606988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211047) (lf 1153030365788028942) (lf 7584211047) (lf 7584211047))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638441930791) (lf 1135020366399242318) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 1022438072027676698) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 6936768489915630878746) (lf 8389599349) (lf 8389599349))) (node (node (lf 499739) (lf 1080959577006932014) (lf 499739) (lf 499739)) (node (lf 16912982188) (lf 1144009971319865390) (lf 16912982188) (lf 16912982188)) (node (lf 17114521759) (lf 1022435875286089788) (lf 17114521759) (lf 17114521759)) (node (lf 114852565098911132447113276) (lf 7010609521500759752752) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3288670247) (lf 1026933971449659397) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 1144050653250650166) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 6789140486433576091660) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277079) (lf 1153042464039993412) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 131403519221903) (lf 1026916383156109358) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 1022401787338113038) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 6936768486617095995412) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940559) (lf 112160790339660) (lf 14026940559) (lf 14026940559)) (node (lf 16644513944) (lf 1117018062517633124) (lf 16644513944) (lf 16644513944)) (node (lf 1108004270018969750) (lf 140752723410980) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147447) (lf 8117504225823265783834) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671579287) (lf 126452763508788) (lf 10671579287) (lf 10671579287)) (node (lf 105015844126878) (lf 9150611976940543574062) (lf 105015844126878) (lf 105015844126878)) (node (lf 811075) (lf 1022438074846249028) (lf 811075) (lf 811075)) (node (lf 14093884496544902529086) (lf 8560226095687728234544) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416589993) (lf 1144031962022789206) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 1080987069562355788) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063144) (lf 7231952416195958210572) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457325))) (node (node (node (lf 1646727) (lf 3539307) (lf 1646727) (lf 1646727)) (node (lf 97318524526761) (lf 112160789856310) (lf 97318524526761) (lf 97318524526761)) (node (lf 1513271052884099144) (lf 1022413882368851988) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 132507057856721) (lf 1153024868632461332) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268876947) (lf 138549069316101) (lf 10268876947) (lf 10268876947)) (node (lf 855787295844221098) (lf 837764092583641132) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832722075) (lf 1022420481317765168) (lf 14832722075) (lf 14832722075)) (node (lf 13872496543863466164280) (lf 7305739405685070168100) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8338730055520019054755) (lf 136348368306230) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441185969646010416) (lf 1080977167783411764) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074085041039229092) (lf 140752723869788) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224686305) (lf 1153029269094957112) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12550791339) (lf 138553498501127) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 1117015866715603022) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 1153029266142167052) (lf 1941731) (lf 1941731)) (lf 3178809)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 1117019160351539302) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 1135043460572610680) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 7674593210272011567118) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (node (lf 31339638579237) (lf 963882481047224396) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832836757) (lf 1044959918186889238) (lf 14832836757) (lf 14832836757)) (node (lf 974899) (lf 6936804516513626652694) (lf 974899) (lf 974899))) (node (node (lf 3959644171) (lf 1144008872412823596) (lf 3959644171) (lf 3959644171)) (node (lf 8389107757) (lf 1144037462198173740) (lf 8389107757) (lf 8389107757)) (node (lf 15101255887) (lf 1022438074040942648) (lf 15101255887) (lf 15101255887)) (node (lf 9445854497302812229816) (lf 7010609516003201613862) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88858040197222780681601030) (lf 1026932871938015237) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 43435608825923) (lf 1117005965339246646) (lf 43435608825923) (lf 43435608825923)) (node (lf 1908841) (lf 6789077436038792790028) (lf 1908841) (lf 1908841)) (node (lf 3293449) (lf 1153029269497610302) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 34637904994343) (lf 123156846329900) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898083468) (lf 1022413881831981068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 6789095454835348815892) (lf 8523735143) (lf 8523735143))) (node (node (lf 1215997189164187654) (lf 125353386082309) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93696104730989123407855654) (lf 1035945572643422294) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 1022413883442593828) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566517) (lf 7010591495007622332442) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241345557) (lf 1144009971924451374) (lf 6241345557) (lf 6241345557)) (node (lf 8523341883) (lf 1008908582789791790) (lf 8523341883) (lf 8523341883)) (node (lf 15101305041) (lf 1044959920737026108) (lf 15101305041) (lf 15101305041)) (node (lf 141304224522429) (lf 7969840213335401267248) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3825541157) (lf 1117005966212005966) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 1008923976758116410) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404901) (lf 1153011673955860492) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178789) (lf 1153042464845299792) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 8781442908838841073806) (lf 1144009973467955246) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893197967) (lf 1022420479036063758) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 1153018271562596372) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 15033679877) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1135033560538775654) (lf 1531963) (lf 1531963)) (node (lf 1549304248486510664) (lf 1022420480646676518) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 7986798679) (lf 1153042461221421082) (lf 7986798679) (lf 7986798679))) (node (node (lf 105014031999119) (lf 136347495333895) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650795946142) (lf 9372062977818008420398) (lf 139650795946142) (lf 139650795946142)) (node (lf 1859779) (lf 1022435875957178438) (lf 1859779) (lf 1859779)) (node (lf 17249067199) (lf 1153049059767681072) (lf 17249067199) (lf 17249067199))) (node (node (lf 3154485291) (lf 125359358771207) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 8486529206778466173004) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052578913616040) (lf 8117396131735627300876) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457327))) (node (node (node (lf 1646725) (lf 3441009) (lf 1646725) (lf 1646725)) (node (lf 132503030849681) (lf 125354929586230) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353743) (lf 1022421578950361108) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057660081) (lf 1153025968144105492) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1252030384766599174) (lf 139648581017726) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 855786745484361882) (lf 1135001672419278892) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389369933) (lf 936845486160740400) (lf 8389369933) (lf 8389369933)) (node (lf 141303956299993) (lf 7010609514903689986084) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88253503491431971867082756) (lf 139646432886791) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 126458870415412) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 7010402336126691033100) (lf 1892455) (lf 1892455)) (node (lf 1157564759124410592) (lf 1153042463234687032) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1417261) (lf 139653010145287) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 1080987070233444438) (lf 1663171) (lf 1663171)) (node (lf 1958091) (lf 8560226075896518934540) (lf 1958091) (lf 1958091)) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 1144040758250029158) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 9372026978707803340900) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177901) (lf 7674638246268285353998) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624369291) (lf 3473789) (lf 13624369291) (lf 13624369291)) (node (lf 33538661720085) (lf 1117004868378099788) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832672917) (lf 828747000475746330) (lf 14832672917) (lf 14832672917)) (node (lf 2023669) (lf 7674701301061115166742) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776331) (lf 918829990421299246) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107765) (lf 9371981911925203976236) (lf 8389107765) (lf 8389107765)) (node (lf 17114603679) (lf 1022421581634715708) (lf 17114603679) (lf 17114603679)) (node (lf 1024123) (lf 1153025969352065062) (lf 1024123) (lf 1024123))) (node (node (lf 127005338427555) (lf 1117004866700378188) (lf 127005338427555) (lf 127005338427555)) (node (lf 47834057990211) (lf 126458870415414) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273498665) (lf 6493947545257412608012) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211535) (lf 8560226103384309628990) (lf 3211535) (lf 3211535)))) (node (node (node (lf 565253) (lf 3178841) (lf 565253) (lf 565253)) (node (lf 34637770743823) (lf 1135001674701570092) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920481182758551622) (lf 1022424876948422668) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735087) (lf 8117261028144852451348) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198828687) (lf 94568604295212) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655861) (lf 125359359246436) (lf 3825655861) (lf 3825655861)) (node (lf 16577667287) (lf 1022421580024102948) (lf 16577667287) (lf 16577667287)) (node (lf 2040053) (lf 7231970438291049119770) (lf 2040053) (lf 2040053))) (node (node (lf 761877) (lf 113258623778868) (lf 761877) (lf 761877)) (node (lf 34638576148527) (lf 1008923975952810030) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248821457) (lf 1022424880303865918) (lf 17248821457) (lf 17248821457)) (node (lf 1153060609204125884) (lf 7231979457584931782704) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 7046897705) (lf 123159664312325) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 1117015865373425722) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 8117315066942334484492) (lf 136904835915945) (lf 136904835915945)) (lf 3162407))) (node (node (node (lf 335877) (lf 3539303) (lf 335877) (lf 335877)) (node (lf 1450033) (lf 117658348077108) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 1022435872199081998) (lf 16040714383) (lf 16040714383)) (node (lf 13577312605488510795824) (lf 7674674278363839266836) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 125354929872996) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559987) (lf 1144046257351671920) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272265) (lf 936839988602601510) (lf 15101272265) (lf 15101272265)) (node (lf 16712130791) (lf 7674593222366639472676) (lf 16712130791) (lf 16712130791))) (node (node (lf 855771350710796430) (lf 102263507337270) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516157) (lf 131948911968308) (lf 516157) (lf 516157)) (node (lf 57731139018789) (lf 1022435876628267088) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304359002361) (lf 8560136028093227171896) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3959808043) (lf 126458870685798) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 9371972922318135263308) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 7305757406889440149516) (lf 893003) (lf 893003)) (lf 3375413))) (node (node (node (lf 1384601) (lf 3359091) (lf 1384601) (lf 1384601)) (node (lf 1080961229026328744) (lf 138549069316150) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178579089) (lf 1022435872601735188) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419117745) (lf 1153035863748902932) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7895918115861830975622) (lf 94566925893676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499771) (lf 1144008871808253996) (lf 499771) (lf 499771)) (node (lf 16980386013) (lf 1044959919931719728) (lf 16980386013) (lf 16980386013)) (node (lf 136905775325369) (lf 1153025969217847332) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 125905692598437) (lf 123157785665594) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953832472922519257092) (lf 139653010145332) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563297027211302) (lf 6051198665889813790732) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162371) (lf 8117423179721670639676) (lf 3162371) (lf 3162371))) (node (node (lf 90671650296583557193433100) (lf 1080989263820882020) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132727140421) (lf 1035953273654001764) (lf 51132727140421) (lf 51132727140421)) (node (lf 1663147) (lf 1153042460281896972) (lf 1663147) (lf 1663147)) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486564) (lf 1135043453861691399) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 9372063008604333998182) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 8117423154432903200782) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568025198314593337364) (lf 123159128031310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120960776175764) (lf 1022424877887946778) (lf 120960776175764) (lf 120960776175764)) (node (lf 2023603) (lf 6789149501329412243482) (lf 2023603) (lf 2023603))) (node (node (lf 12550627467) (lf 123156980342830) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198956) (lf 918829986595897390) (lf 138551150198956) (lf 138551150198956)) (node (lf 2089167) (lf 1022425979681292348) (lf 2089167) (lf 2089167)) (node (lf 14020088513050675347548) (lf 7674674293757002055728) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1035923583082487942) (lf 963883579015348302) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98530627489893313900199942) (lf 139653010145334) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 7674539165976971395084) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277077) (lf 7674737355146901635140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3293529) (lf 1613957) (lf 1613957)) (node (lf 97318524510351) (lf 837765198806204462) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920480632667160590) (lf 1022438071088152588) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194319) (lf 7674584206371291693076) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842271574581174406) (lf 10604306484) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8120639541) (lf 138553498779772) (lf 8120639541) (lf 8120639541)) (node (lf 16577650887) (lf 936838890701586468) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 8560136011600552755226) (lf 2023543) (lf 2023543))) (node (node (lf 6241296397) (lf 15032811527) (lf 6241296397) (lf 6241296397)) (node (lf 105015911243935) (lf 1135030263077634094) (lf 105015911243935) (lf 105015911243935)) (node (lf 141302345441489) (lf 140752723623998) (lf 141302345441489) (lf 141302345441489)) (node (lf 1720444884832141422) (lf 1153025970023153712) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 15637749927) (lf 1026938371710943318) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 9372080998813587701818) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899561) (lf 8117360102938608271372) (lf 136904835899561) (lf 136904835899561)) (lf 3326247))) (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 7583703087) (lf 136350046027828) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434573) (lf 1022399588717477908) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363537) (lf 7010609506107596963860) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013756563) (lf 131951999623280) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 1008901985585709100) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711884953) (lf 1044959919260631078) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 7010555471708161441828) (lf 2039929) (lf 2039929))) (node (node (lf 11476967587) (lf 15033491510) (lf 11476967587) (lf 11476967587)) (node (lf 4094107697) (lf 1135009369000722484) (lf 4094107697) (lf 4094107697)) (node (lf 130307766132933) (lf 1022438076188426328) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358969569) (lf 8560145035292481929272) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11611234467) (lf 136354475319416) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 1008923978100293710) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 1153024868095590412) (lf 811051) (lf 811051)) (lf 3408183))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 1080961228892078224) (lf 123157785854010) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8265082710607389065360) (lf 1022408384944848918) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445818464107209818288) (lf 6125012669280108625942) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268893333) (lf 927836090164428844) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 1008919577772015660) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305037) (lf 1022420481854636088) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238713) (lf 6936768496512700645414) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026915284114751620) (lf 1080966174076698682) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758931139) (lf 1144040757645852724) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 7010429357724455305228) (lf 128108608413863) (lf 128108608413863)) (node (lf 3416479) (lf 8117459208518689669180) (lf 3416479) (lf 3416479))) (node (node (lf 90673421238059478307602444) (lf 1117018059967332359) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458639373) (lf 1144039664711090276) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389533805) (lf 8117234003248553295886) (lf 8389533805) (lf 8389533805)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p31743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213e14e87db909e21cc3ed5131864e0b9a897d11d2252242c01f8853140205b44a8512d89da1292895c1d305ea4302894c039007a09ac0ee8220a24f1ac42a1860904b2073c183855b03f2213444287c4a23b3d9c2d98a13125618cc2c7803f10a628042a1911d12d21b440c6857510aa21cc3f1912512a1445612c9114a24b0a0c15b82aea24717c433f511d866a447436a8a228f97227c3e5512182da32d288fc1a519bd447619483351446446e31e8754a23300ec01c803f1b12155c6c04f6792d200fc4298f6714013c2601e803f1da63c342ab8f08a22f18ec2c34f6792a201ac01e803f00da0adc1618f711ddb3bb42ab8f669e37120c3fb4ed98a8600f401f8ed90aea155c78d5115839e08ea429c54b2229209e4298885104d445635a85b90ac9444e439884ea2231364251510f8c5e15ca3c5c87d0f160172875d0eb00b9443642688851129442e080807ca21309040cd5107906e1e8644587a0a20b03440785103820603d2880c47b00f92d66142828716b143fe15888a30fc322143f04aef86120c3457750fd8d6221e644288790d2920ee43e883a8f2b222c3ca50fb8d9218bc263838d0e8e41742b950f9a19a1fba3c9c88d0f2543de2e1867aa1eb27344e8807ca1e701740b887b10f1143c6268878d80ba1e3441e50eba1d61e2a877c3c309a211a4876c83b21d721f441750e9809609523d9c87d0f65281e5018a0700f93efe7df8366a1cf042403e50e584d6438e3208250a1c30dbc24e50df85160a241f1506d8c9641b286ec6db0c861d5286dc71b0672420a86cc4fb2059425e84b8754906b221441a50d7908e20aa86ac109038e434e066807ca1a320043f950cf8fc643364398854a0631c6c19c9030a19722743f490c98e321d0434782d0a18f227c44e873ea18b0c143f550c38906223a860c71b065640c285fc07b04fd42f639a869b05cd42ee82d85f89047223c44f8822a06b151481a50b98d9218bc39f50b7818a02ea85ac5f309d542ce1ce8572a1630e242128533093942be34d8289093a0dfc01650ad8ece40ba855c72f09d542a60e382cca14f18dc3a250a588da1162851c3d500f9427684e8a5ea1430f9427c84ea87cf426417684eb05120f9a84fc6130ee542762868b72a1371e3402e50998bee13aa3c2c7850f81425e34f82e6a12b18a439f486590ca178a849c61721230fac1f648918e2e1b2c3a1477f8efe2242847c45f0cad42363c2888f0e41422e0f385f8a1130e2421247458e321d12843c6350e89421631f9014a1071b343a1508181b603f283fc62920fb1b3439f507b8d76128213dc1c904e909de13d807304ed41e630b8326a0ef18dc38c86cd067a1d021f6c63f0bf10fa61f683e9005941d638c871f20e740ec838c7190d9218bc3a045778a8a15da837c7590ea941b61a08754a0d706fc0dc8566a0d315342a8819a90c31e1443085e2a0cf1c9c832c5e3111e227c43043e785160fc41f35063812e04741f3c3ef00590f8e1f383e30059418618d8621043d417e1308654a0bb40e4451505b8a9e154401650598d961cfa40fc873103d415e301845f07be027420350558226045c01650538caa4146448889310d9413e7de886aa09b188c80a504b8c52412638c8740a08f098432b50458a961ae430c8566a08739bc0998de2a08305940d0503f83ce094281ec54b0c3a405281dd02b113940e64428852a06f075c11d42c7858e178a81ac39d0aed40ce064827ca0630a1c168473f8e321cfa817c501205b1aec399502b913e223a3e7c8730f9d40a60cc864703391e36434878ca04f0dbc1d55025807a06e40ae817ca047013c0dd82410331029601c820f0149408606c86a283d3190405580a50c2a02340f485f8896f12dc351501f8076041403e501d8afe0f3c80045818a9a16042fc501b80a20dc41f083a8a033152c2a7838aa02f06ec0dc821ea02b07842fc501382120f6c8085001809e4002808c04f037a01f2807c0d701d1403609082e5201713a42fc500981ae041407450079fea029c802c1dd0c46400e1f285f8a003067401583ac897f12fc3514fff8ce2121a7fec74f06960d3c1728647049d3fee02883cf00f93fe616d81209fef1c1433982cb00f217327fac03901491ec644687b09fe706e4027815d0339204e44588129fe30784112821f05da022406480a69fdf186435c87349fdb0f6403e4feb8ba61c9c43bc88f0f0a1fa443b82d10bbe1a522e9c5d30bb21a541688879110a1fb27f4cfd10bc210227f3c115023200b2241c89f0fd111f623e807509053f961ef84069fa3183c7e84fe38e320cec31b81d70e8a3f5c16a4fc98a861ac43048fc89fc3152c2b24fdf8f4a21f43cc47ff87ca13aa3c1c7830ffd3f761e9870a9fb71c942ec82d09fb3152c1c4856c9fa71abc30683150e413f1e38c8fd88fd71c647e98785111e3f1c3f5877f11423f663a187450d0a17443904fc785a61a2c7e34fd791423f5644987ea9fa71c643f4889d05a61a3c3a14fd1813a07f27e7c28505a13f3627d87329f9713ec39d4fc982da15727e3c2d50bb21c82431c3d50b990b1e4498862858b0b1c03b82c49f8b1a9c30587209f871aac15f86e89f83096431b833506ce1d047dfc7f71f7b227c44e4fbb8c1a0c643924fb98d761cea3c0c781114d3ede1ef839d086d171e038807704fd17162e2807b0b8d) (ReplayFast.packedGroup 6 0x40760df901ca01f00ec8074199809e06620cdc04f03350676027819c8343013c0d043ad80a20eb21d8c05107610eae02883aa875301441d443af80a20eba0cfc04f033d05ee01e817aa23b13f43ff40a9807202a2053c039014d059e2a8816686e7153c1b940e9807603a205ec04b0179030602580c08b1b15342c640f7809a03da07cc04d01f103f602680fc81f7013407d40bf809602fa05cc04b017102ee02580ba815700e405540f5809a03d22b3c54b0acd15ae2a5856a8b1715342c545898a9a16222c3c54d0b0d16162a6858482f300f40bc4181807a06020bec03d02f905fe01e817e871700fc1c54fd38e2e3f4a2b4c54b0ad115b62a5856c8887012c221401d807a0072429c61110a5444630b9128a0d3013c8345019807e40623bbc777001d43e604985f8a11b0eb42a786a281331a8c07085f50be6026482d4ee79dfe3c741558e8a9da73d641b28f3490570adc899816d1dce15c476947818c5e15d23a3c7190c6a10ec3a387811055110e06384431f1d3f760ee80c70196093c7f982209f3b1a6434e870a9f1f024c05d4f798096013c1274f678d6a152c2b3870d038639aa78bc6b50b721c2a0fcc60902da07e2788c5510bea05f41104f079c4208c478b45658d6a3f742b24ef79d5604946e04e5d9cba048c75a47158d6e4442389c7130d2e1c52736cde1026639b2779c1230266368276ac10302021c3a74fc69f0d3639ae385870d02120b0a734c6b70d450076032801d02f937ee6fd8e6b086a39a2721c63f08da19fa6d8c6b709ba1c2a4bec7f31002447247dc03b007e44b2424cfbd1091236e2a286330da206342ba48b98e2e3de23f4c03b007e22e23c2c7850fd1230e35686050e431c5c390489f8a9a390a44ec1e104411d0636a911a80bf017c89486411ece1c5c01f8853113a236c461889f12f6240c0e9832f12c21b3481887f3100222a4838874113e618d42a685b30dae161c81589a90cf2161411e84410b01227e7b388c300be44a444e803f10a61814356897d113e0ccc1978956913f236c38b86050d5a1c84447889f0fd200f401f90731dee23ec2d98f8e92fb44a446d87170e42223c44f87e9007e214c194907311f6153436b8db091f7236c8a08905225625f246dc30f05f223ea461cf6700be44a444e88c30daa446c1a288d18a162342461c717007e214c4c28a03121a25b417c86050d5a4234895489d9ece017c46d8e9f12a6079c461803f10a6250c30286ad113a1b5c4a39145126122767b3805f11b63a7c4a981e711861c5c01f885312861ab43028721111e227c44e91291daa44c4035806d0d3624c416183330e1a41c42d989469dab0ca483889470a9a36c274fc6d520d91f1e43987c691b7017c035806d05863d9c1859129064e236a6d8c6410b66161c120902a91b700ec01e8ef31cce0a547ac48b989b2127a42ac039007e11d4217405f9ece00fc4298f0700be1a742a6885522363b5489c8d3e90ab3c441a4405f9e0e1a742a6803f10a636c442a895322360d0c02f88b8918700e401e82f1061e3a7a02fc54d10aa254c1a1805f00da41a42a688c319c2063446d4e9f844a23da6d8cf070a9a3d9c01f885322861a7434c806b00da0b0c386858f0a9a00fc4298db1227a1a74035806d058600fc429854d1f3a446c1a1830b21f20b6c02f906900d601b41618e9ea1f300ec01e8c6d196a0a5467f4f079ece3c1c87c803f10a6017c00a806d0332390c42ac8551db30ccc19a891290ab017c0368015033224444a386370d9241c4452887310aa250c498818d1db145064b086ad228143e68a3805f00da00540cc8e43007e214c76a86d522363c4629183469dab017c0368015033200f401f896d125a280c50a8349130a0cc42a186330da206347888ed505f2075c2ab90c121f215d28a3c9530daa446c1a188bc9e0f3d9c01f885300be005403681991c863c1c8a1c06b00da0b0c357830b2286248c48989250c0a45161999072a2870c2c357803b00720cd48a082b71cba04cc6e9514192c2258c30290729f3b01ac03682c300be00540cc896d125a280c784ca1510af0cc414182b70a8618cc368818d1e120abc2c787e50aea200442b4f0780be01b400a81991c8601ac1618f671f3a45044b68349125a28541988f06a2831b5488d83470a2e0534185806b00da0b0c01d80390642257415b91371ca144fe0eb90c08e471c5c3914fcf83ae3f3a7cec05f00da00540cc8e4300d60b0c01f885300d2004c0088db104ea3e7436a863d223619ec1a1858f201a3a7c89ec923122644cc4794f9d9f3a280a6d8c05f00da00540cc8039007a07841128db10daa446c1a182db11723a7e46188db00760adc0c68e9e9b63017c0368015033225b44968a15056e06346d84e438b661b5c88b4db1807600e472181331b613a7e74f81231c8544ee10085f8a197060c12b823a88df18fc237867ea05716cc31d867a9f3b01a40368275007a24b4486825902da3b927bcc7212056432a7b9cf731ef13e3e7ce85571f1d20a64398828a2730cd419789149ee7155c7b95137824604cc6cd508da11a1fa289ac89b0f060d9a839c71720e61c82899c16d2265449e0b69126a25f0a343514f07831a0adc783511d915241c2867d0cf22493d9e01f885314024474894890b1ece163c897896912a244ce30485430d620c1c14182b70ab6)) (q (ReplayFast.packedGroup 6 0x49460d78035008a426a927c4e10d6e1b5c351524d89221a8a925c3e5085549268a484a4a48f037c351524582c205f2921c1c5004e4084920c56102f948fe0dc8198a47b158c2e7523b897a03e23c9c7090591027e3c9809ea473022405347938f261e5a91bc61d0bf2081c2b340b3810202ca91ac4b5075148ce1da83bd087148c604380c3017543267de8483219148be3fc87f71faa3ef4864522d8e3648ac42687ef114a4322915c68d0d2648a682492279fae0b42912c0cb014d488e0e0817ca0a7414c38f5221838605ea90fc283056e0a7290ed21101a61e643d280f0a14700fc851521b90821b9a90ccaf9061e2ee290bd10d0ab1485634782d0a42704141665211810a02c271ec033006e00d471e520f8c6e075c45c520d8786356a905cd4f19b615c46b052098f12200c2d652079822164c5ff520580e601c4165520380f20b2a7edc3c91fb54806364907122a647fe42088a282df05640b751fd841a05ea8fdc30f05f20c2c57351f9807e00e421451f78c1a1c928fac1e123e247628f9c1e105d547c634d82eca3df067412751eda0761c8a8f5c6450bf147a631b9048a3cf1f6414f51e58362426a8f1c6a70e45478614282f305a5477e038827ca3bb18dc59d51db8d821d0a8ecc62106361cd28ebc60b0e49475606d80f6a3a70adc8e8c28305610e9e32286dd074e16128e7c16d0d62156a8e6c28310f1472e17f8868a393077411151c783ba09428e2c1dd0bf1470e0b6829ca3831dfc39351bf857a1ba28dec2df0d450fa61f485f8a377182c5e351b98c1a1c7a8dbc6d70b1945ae357916aa36b03fc07a4fdd8c723f720f6c1ed05d546ce18b86af0e4546c642086e8a35f1e2c3cc51ad850e0b4a8d5c10301f546a62c78566a34f1a5c34d87550be20b9a85dc11f023a0b9485d51a580ea0e2a8d1c6bd071546861bf849ca33f01c4243519d8c3a15b28cdc2f503a60b527ddd0a109f2047c7dd519983c20b9a231d0eb08c5465e30286ad0e3d46560458ff4a32712a443c4ffd8b623ff28c8c60d061e1c828c7c801105d46362e8873ea317163c1c68584a3130c5c39050b187ca186c858518789f612728c2c4c90dc9460e30286ad06221c828c0d03b0e4145fe1408e68a2fb191c2c2517b82c205e28bcc36f075145de27c91471ffa0e241ed84e1020e12928bac72121860b4a896c503225945ce32186db079a0f6c2c251718c861b6c2c68585037e173a8b7c38b093945b60df8198a2d70c5c393516986ee1fd402e51678c321ae439951658d5215628b1c4ff0849458618887248acb16f42b243858c360e147f051418c3245028afc08f01714576359908307b61c3a833c3df20cd456e06d9159820203d28abc60b09de1c7a8aac1cb0b91454e35485930dcd45460e382c2a29f094412981e50339453608280e8a297079c1734ffd8c363ff28a4d02101d1451e27c9145871212728a1c7a10ef9450635c8fe0a27b13fc1c484d321131af424e446b88d60f8430d84ff211144e627b8732a263186c844512d8c3e1cca887c08f0175442626c8712a20b182c38f50078c36401a87dc619205d42ce30f85050e6542be25a84e0a0cf1c5c0eb830520cd420e359870ca01b07242e450078d7a3ff61c48fe09ff318143934ff7839217327f5c0c5017d3f760e7884c9fb70dbc1d64fcf8eee1df27e0c71921f53eee14590ae9e2305347fe4ef3829a4032449c7171fd5223638b8fda911709a47ee48858a963c420f4c03903d1175601c90068ba717542e948838e323f022b2c54b0ac921f636790b290f7071c7fb47818a8a1e02439c1371de521c609a913690d31c6c7e74867808a4412432c545221d217e027910890bb1c5c7dd485b8e32420a425c0891ff10b5638d82d48ab3150c2ac45738a8a15ca0b8c03502e105ce01a817282df00d40b74379806e0de21bbc03706ed0dee01b837a813f00c404f40f1808a03c2079c04501e503be02280ee81cb00cc07240af808602ba059c043016502c602180b0816b010c05a4191808e06420c9c0470325063e023818e86fb00dc1be43a180920e821d1c04907450e7e024839e874b01241d247438e321d0a2bac5450ae90db6449836c8f87224c3e148479126212a406c86910191eee43487ba906321a442d481990d220c240bc86910311dee43e877a901721f440547b990fa1ee23d2c87d0f49200643e88168fcb20043f247dd90021f723e4c8010f911e3e423878e9043211c410484d90e62192422c87310e1210644288828fb322143ec4811910a21323fac7f5102120ce3fa885e90371fd442048098fea20ca402c7f51035200e422885c8fab21143ea47bd908a1ef23dac8450f691de644687788f6f223440447ad911a1eb23bbc88b0eed1e4644587b68d2b21ec34a45e390ce178a1b6c80306d91e3e402836c80bb1e4402e47898f1e01723c3c78900b91df63c3805c801f1df4007477b8ef6003a3bcc779001d1fce3f9880111524122843c719210d0b4638d82d085a71c6c169471f8e2e1c7a393c7170e4d1c9638b87249f8b1c5c7e2455b8a86156a2aec5430ab93e3e0258f8ea207013488150b7809642da88bc54d222d390e30a8e4290ab185442a50e583ba4392820c04f208140a60279028814b0324052506b8a9641aa813c051204d41860f09060a103013484051298c6a4162804c03b2011) (ReplayFast.packedGroup 6 0x4c1e97f807d202242aa982c69d0a96153434c80730b9239aa981c73d06360d22980c0cb08fd4bfe34e807900f60b0c8ae52f982324be297ec1c302f94be608a905a853b1ac42ab829ca1571a748418fcd83923896689836519f5026618d80991a7e25d61998b8681330c6c53f854d176618bc3648b5d0e7a0ca40a98155029a412445187d90fc20ca42a58bb10d6225dc4ba82f10d3a17b42fa86a10d322e1c1a48283056e0abc14f818301c6093c107809897e317cc3108bf1021642ac34c8fcc97e3149c34e85ed17e238943ab8755029a32aa978c1cb05853896293854b0a9a1a6431089ed13e2301c5ff8e250e661d8c606859125061c143818e2725e2403c64c849d06ca0f548068c94a5e31a6425052839952359409b813b18f6310491dc0d71c53022482d4e278a96153403c80770b9138963978e078c4243625f8cac10a4e1a6431087570e661394655452786360bc43108b73176e149c6048e0717e2386e6088e0b8a462af25f8c54d180617b4364832f0c5e412445288a1219a3f544348b3d157a09ac28e85210cf62fc45f3858f10f9381e2a68c030be61cbc3ac8c110d920cbc31790491c0322847ea91e118bb042c27545278a962fec2a68c030c9e16442e28abd0a4e15342a5864f0b8a300c5fd85910ee635a2293c54d1806153c294852717ce0ec45f8839d1aa5253e0668484928b1ae439d48058c521b048244053808a014c70344cd8f1a132a262d18f08c101562f285eb04a1014e62e8049008e389c70984c50afe160c4a280530e161c3425e928280a731740238e130092389c2628583128a0374029923b1c51014e4a78553008e384c4028e1b18ba012471384c50b06251406e857f1c5615bc02a80530dc616ac418883d099a4be407c494f808e384c4028e1b18ba012471384c50b06251406e857f1c5640947058e251c521b8c4a792f1052a03a470052f782ca0a32712c0471c2631740248e27098a160c4a280dd247525160248e27008e384c262857f1c56160c62e869b0d6e1af440290251c36382c97b8e29249a125471289451c01400630e8fe0898b011c70980491c4e317497e819d004e059497f84c5200203e297fc0491c4e011c70992fd033a009c91d8e291fe6382c35b86bd100a386c97b8e2b079e172a97bc6bd0d6e4bdc3718e25129e126c14a8e00a477040c91d52fd808e384c7f98e0b0092389c03d807725fa38a425e83ad005203e297ec0471c2606f470d81bf1c5601dc26486e30e26253c14a8e0125f7035407452f980aa040c2688e28899b01247138055094e12f42668e28a5ef1b8c2ab89fe901b203441e4945852a155c4a244c5898a1a8a800c07900ee400297ac1bd03394bce06a80ff01f14bc607f81011c020a5470d52ef82ba05e2976c6bb21654bae0648ff49c1b383411982391dfd3836706822f02963852706c14b1c194ba614481eb05cd45b62c6916d0b094b9e2b681c51fc14b9607a851d01f14b8e85084f925c507b608f81eca5c7005c34d8fbb06fe1294970c107201d211e3548846a5bf1bc437d86a28cc719bc33185f8a3630ccc42d82bd2362228a96ec6cd2091431e863887ea583227c81592db03764b028ecc6b323b14b6e31d85b30cf14b66251841f09411a0e8c0873e8d031a0c2f28680a5af185423a867890fb151443e52d5a322414482f479183621e42969c10101f54b4644b88450ca54b3e2d186e4a59b14147dc52cb81120baa964c4fb1f714b1e7de90b89fb31af47ec52958c120afc0b69294a58b0ccc82452c39f7a4a822dfc5bf0dc94b060668274a57f41242ee82d0a57b1b9c95dc84110dd4ae636e8584a0bf180c82f52b78b5e18ec33c52b5a3fe41220c0c1c503014ace1ea838aa56318a4197922ca55f0e7489488a5105210da956c51f08f93c6e78d836690eb208443a52ab83a60b42954c58f04ae1952953c38910a54a962c79006a547434445491daa54318a494fc6c10e7d4a761f2929b87de0e2a58fd183163d45862c7904904c22c8e94888a4963f17fc8b084ed09de0c4439086af16422c8c58f86bd216145862ff9160a533486c45152978b464a562ad85bf0dcd211e2d185588b7f211c44045bd8c3610942168fe1019616fc2de807ca52716442ac5291908a1952947c2ed02360d3a946c6af05fe1c82945c11b21414a26827873ea50f0e2425252858dfa1bcc35151eb875a0ea480d91eaa507040438086f7250303e406ec0dd0d4549fe04380c31fea029c91880b924fb0f8432690f2a4f7191c12651b781a20392217c5c9236e173a213c42f0bd2109a93cc423082617e293bc28903d60bb293ac61d0acd201608081bd05911efe2b88191074a20143df52738f4203ba333c0310ef915ee2af8417071512ee2bd84bb0759196e333865b0bf149c638282cc8f5720143d5526f86d60dda5c4c071014d1f563c487d504c91ebe19a832d06622e223c8c047006a05642cd81910f221ebc3be85a502e149b62e6926b80ee1382934c07b24cf01e4161526580e21382931c41b090d49860658484a3bf01dc8ef400b81de002c0c7409f810a027c908525f879e0eba92ec6970941496e2f285ef085543ce31191c48b3700d42cd859121e5496603d80730909440e06d9102a0a717fc829525787761e2a92ac07b04f946262ff86af2311494e2f485f7043d1076207841d0bf1))) (q (q (ReplayFast.packedGroup 6 0x2f29a9c3c908a645e27f6c0cd1fd94d4601b83bf21354d3e04280ae90e321c46ba81271af94cd699a8139024e30a29a6c35706b6345a9a5c21f044a032405353498bea152c2a8933f014e01cc064817d043d323e2568c8e86af0d841ab8d02a68f023c82d4e29a60e38a299fc5f5267d4d16025806104aa09f29a1c62908be4aba9a0cfbd0e854cfe112922304454cf606880eea65b16445ed5323a64635241de8d5aa23f4cb488f8cc4a6770a5c0b753398ce6171299bc0c3010e02e299acc9d024a30d2999c03d00720892998d33119fe0d8c671533186c20d9467352238a9615449114fcb8a0a0e2a04cc6210d3202647e5532f8836029a996c1b1035632b2991c3c50782350a990d321026a049c630532198da048c64e53138d32128a983c01900c2029a982c08701794bee80b819ca4c7498c67b81a719bd498e0da81ab1991480e1e69306a2bb048c64f51078246328a856c67522a9317e63984ad18bd2ce603c807b059925063288cf48133250404c8b390eca0b127e6c0f11a73441c26549419282344c3978d0f027604dc0948c3118d2358c64c494192820d9469c872f2606083c633813713a934e663e8e25041e4c8a4a0c9cf128206dc04c8b390e5e34e47e68365215a165c8ae8031027632346af8045078e43c28aed0ad139e30f46138c2f078e082c61592510a4942b61078d6319293f3693186e31ac614d46524d63a01e018c91d4d398252049461f820f13a92ce604c8621205d27460928c42928325046b489410e5e4c8401d842e939f03fc97d49418132152c2a689410eca1d9c2e24941928202642a5854d0d32188439989cf1f9a172a4e7c69d0d3214b4387494181321a744a0876522b9250604c854b0a9a188485685c48b3f0af45aa41718a9615340e592030b95026604c86df058a05c20c4c54b0aa24bf20b8c099128227442a692630e5e358c712848f041605c45b782bf186204cc63441718a9615342a881ef0b26167c2d08d3916da273c4e5878704e209ac15f87b103362ce465881710312332a931c59724c604ec61e86e31861498e68786e31abd25064e892630132188462093052626344415f8d69128224f4995c72f21ed4c4e36f81c7242604cc63d53058bea152c2a8822125fa169a4e8d26301321b7c3108215041e0b144e850199a722fdc2d18c009a73164c2cc8bf893a317b42a68e250b4e1cbc4ea89d10b26168c5b78c01057e34e433e8e0100f240624e8c54b16da274415f8137025231a491d8c98a4c7026436f85ed0be6152c2a686210b8a498c2e5807907b20f5416693050e5e19fc107842926564c4c5b1532b9aba352c1fc8c42a60b1b7c2a6854b0b8a1a6439986731a71498e93180990dbe15342a59304a4c707240e580771a73275469c9262a65300840535263a4c62752982c5c50e5e4c12648cc9919220a546305327888e0eaa992c34902ad4c8e0998c42a64331ec98fc1371ac93226024804519114c761b28c66a033106480c531b814e008407453198d3a15342a784c7262f11141d553159ad2358e6b186e31a254c4e15f8d1299e30d9467853118e9e1dca987c54b0aa207140be530d84e619fa985d2ed20314c262a5854d22aa403471253078a9a153c25a83aca19f1b4419888db031a433a982c2710396389297fc41507a20e2a941c4eb247700ec91d4bf187a2032c20c848692fb22847ea82d28b4b152c2a6806700ca1722293c33b12fa21a2217cd65025204dc87b8ca918f6018c80740998636149c5f880990e5e1d8c21785a525fe4a0c34e854b0a9a1a642cb8711201a0f5424e5303a60630fc0998c78a60704dc09d8c24a5ff10bc2d2820f250525d61978974a507169c38185a71c4e275434c84a11a73403c0948d391931498e09b92628b4f34441b28cf68b4b1a7434c858f0b4a1c4419785a70b2e085410789d5026e4a0c7008d3906ca041c6335283826e137c249926398d234e6094813706ca34e2700ccb10aae341269ccc67201e32524eacd0f06ca33d22cbc597187e04cc0928c7925c2329a2cbc13b025204dc61492e1184910be17887050e0e165c4ea85a5065e10ba4eacd65027631022d2c54b0a9a2ecc5d885911769165e1788039042a083c69c89d5085e498a2cac12f053d10be2d3842f056a15342d289d9176a2dc460082850d6241c42ca85972136228c450883d0fb23f54268829f23c204bc6af45a78be6152c2a68bb116da2fdc70090708b4b15342c885a50b4e274c84d883d09a2357c0948137194a402463b52639aca04a487b88d3029a32a287bcd6502524a0a69cc54b0a9a0cbc5d98bb1176a16441ae8cf693ab32dc6748d3b1a7200d40d683c7085e43c2292c83d09a110be2a5854d139e27542c889dc813302642178524a157032c9314525865e34fa217c69d0bea152c2a685510d32188497f842f260642ac0be822104d64034735442f8e7a0c6c1a4820f085e4bfc34c86210e661cf418d85ed0be617d42a685510a4a4c1405b8459049e032c93190f703394c1639e831b069514962a6854f075a14941a5442fa606153497f854f07561a64310873309fa4c1421790ab8bea1884855826703860882217c54b0d3a17b42fa854d0aa21a640be822110be09ac2178e6aa60b4c0c97f869d0bda17d434c86210072083c7bc93010cfe4c140538087049e4c1c71380771cd5) (ReplayFast.packedGroup 6 0x1143be82271e561e8407884a70042339c0948453014e3fd479883b1260a108c0ee84130c8e17e2113c0b501aa3a2c06780d71d4e1e84077879510261e4c799802901b212ec0928dbb0036004c013838d03fe089c79781071e223854061807d07a63ca41b583a1086248c40aa8f2705520ab478e8eff205206742c286f705953c46042936e8f2700a405a80d90976035474580451712033c6738f110efa1e843c980f11e56129c0ff8f2f020e0f6c94293a49e23009c01b80351e52490476e4793879e033c05a80d71d4e03547458029024a36ec00d80270f2a1e8407780f1094e4ea41d48ee70862407c90880c31c2912ee1d983c5076e3ccc7958ce7077a0f0c7948f2f092212ec351456fa42203c421884a707510df637b8701204102d62b080b486f30f2c22383a8844f15bc2b8939a816b3a2c022822706f23cbc72380b51e5612b41be46458832029a1becf331e5e0f1c32240b59d16008405a807507960f247968f29273a0de47978e47008a089c79983c700662e2401387870f6e0df42a9855702fa3b7205ace8b008a089c79983791e5e0f1c72380b5094e19160198b89099902d674580b5008a089c79983791e5e0f1c72380331712450a05ac029075a0ea42188e8b008a089c79983791e5e0f1c72380331712033c01380ef26be38543be8795242202d4753822903323bfc1568f271e223cd21bcc2271e66391c0198b89019e009c0148ce706f23cac1e6915f1e5a0f143c981331d1636ec022877d0f2a1e8407880ef094e0ea41d684310c8a46dc0cc8229016a385405b927ea36f3b9c2c381090dee4e928afc3791e5600a491a43799c8e00841bc8f2d1c1b04cc09b8dbb1e62199e065932e896b112c06380ba86f30de41138f331c8e00cc5c492570f32009c0918ea70296053470a8f27086a02d411481991c190de672384b500e20de4794813709163cc21bcce47006601241138f3307762e243c387b700420de225ace47006601241138f3307762e243c387b7004212d49c283d31e520de61b5939d06f201245c482271e660eec72380330efa204c010802719ce154c2ab8edd02f604cc09b8dbb1e6249fc9d78e15086a40a48af8efe896b391c03a84b5026e14b479844b59c8e46dc72381231d4e037c72382271e660eec024803317121df43d084b501d60e340138ce705863b9c814819d2572493a25ac0cf01dd089e25a8edd1c8e008433387931d16048c09981371d4e36ec79880df044e3cbc92183c3077e3cb479484152449490e02280331712033c84d879f107a039414a8f1d09a21b7c1624227808a00cc5c480cf0042339c942848b1e52089c79583b52486029c038909b271a1e9c27084a701e1490e1da83f326f1089e673802909761234351421d843a17ac11346678cce46de745879381b64eca333c3db1e5e0f3c79583b3019e199c3d081fe896b12d4745856181b63a9c0918e46896b00a49d88f2b24863ca425a83bf077a3cbc91a8f2c896b4ec47958e47008a00cc5c48561236e01c43be87a10f2612d28dbc04500662e240098ffb2286042425ac3cf01d6033c01484b5075a15fc77380ee8ac3490c7948e471e5e4ed42b08f1d008a00cc5c480cf0efa017484d87a110361e7c8db80ef057213422b0c5610aa601140198b8900ba1fd41be83f3276e01c409193ad01be3a9a9d6cce7275a1a8a9dbc021014e04cc6dd53b5804e05f29d8ce47004e4ec49da92411e514ed602280331712009c1b5817d0aa601743fa837aa7630ed49218f28a6c314d433f5243804e49062b1817c8ccf01145c4802107aa3ca433393611b752e265c48f1d036e3ccc0d78edd03523bfc0d1802719ce49049d892429fbf3f7c0775241804e391c5c48f1d036e3ccc0d78edd03523bfc0d19241033a2e2478e81b71e6606a477f8ce70afa4ed29d7c20724f2029a5c4d3af1e6606c476e8027034605e40be861d03563bfc0cc81dd0446401c0108b8905854ebe0d18ce7275e4edc72353af820a4ebc35b82c8a76f339c16286b70dea4ed635180df2767048c75353b18afa06729d7c10520424eb637a82c8901b203426553ab82121e4a40ac3a3102a0dea9d4c57f03394e9e1e783aca74b4e3427053a382f240040be53a18e0e3cd29cfc41f014d4e761f983f9014e36ea9cdc19d1dfd4e6620c847ea72f072c03e5395837a0b0a9c9c08101614e462dc86110cf51d063ae8740a71f0f341d4538d8a6a3cd29c5c14b24fd4e2604380c3014d4e1e918833f260923c647888ef00f9495e0249256a70b004c00d807ca707058414653818022006403e537f828e440a91ac3d7088a48d29bec0e90d6e40829bdc6d90dae0eb29bcc04906d645a27ffc3d90a7a3ffa9bbc1cb0b954dd63228586a6e7022c04685f8a6e3158c1c552ef83724bba9b7c4350161457e1b58571074105260a4915ea61b185c986536d8d761cda9b5c0c31fe94da61eb853f090d20563db8814a6cf0bcc1968868868b0d140cc53658d4e1c829b1c32f03a6432222ac6cd06660adc7df9048889b113422a85f8a6c30ecc03a880724de0fcc05351d5828e47520ffc4ad01e107de0fb85d903fd48f61ea923ca3cb00d402283c723c93e3e2278f8ea6bf114c1d4535d834a05640b9535b8396070c2b3535989aa1adc2514817902e426c002839ea6af121423f93558c2a10b211fc091047e)) (q (ReplayFast.packedGroup 6 0xc1c1308454a7870c1c12c81cf03f14f0615b83311ea14efe17c81d71186430c86053bd85f21c844478483065e1b3486085dd23014eee32081dd04d6185c1269025043d4de644785dd26f14ee60ee86170bf14b2e1e783a8a57b1ac42d1859ca10b185c1f590849b534af432a4313813a0c4c6d4408b8152022c96553b7867a16748ff8804a76b0c540e7825b1fa64aae0fc87c98f92226a8c0d1812091440623c9100a3974a3486191ca85f70a1417d92aa8b3b0ae436386e68b3716742cd45bd8d6a16f2927c54d249d3f062a28fc0a75b17fc9d6480d877e20329a2c0652689205e0248816a3631b048d852958d624a5291bc54b246d4236028908c8fe71b343f9539d85e64e72794c5ff1e513b9e2ff8ee6a6c70bd49b145838d82160a9a4c5e7269146d606a91b4a55f18d4957526d87b649b2915c5db245542c627f90b0a2ef1af48bb48858bce22129d9c28727654b7631492dca36f0f1c8db479387de1e4a99dc1a5267538a601c8e28a69b0ad49a651538d86454a3c7c5470f1d0db62a3836c841b0324106523f879e48fa920c1c5248115ee1ec857aa70f030c9c3523d838a48f29d5c1cb27554dc61ea9370a75306fc9d4416f834a05ba423c5fd108d4cfe2f3933e90fb18c443e52b78c224ada8fac31b23e947f60e091fc9ffb1ad47fe51478d7a451a3c0c6c90f012196364886490bf06ec42f506f8c7a41ba921c0c324853a2e3b28e8a97131d9c5c4536b810e4daa029c04300a54b3630f92cca2f30f248bc50278792409a3f9c3390fe640c29d9c1d306720b429d8c2f304be4e729d7c30b04be44d48c453ada3024b729d2c2bd0dcd4e863ac8feea73b0cb478d9366a73709ac8e4538da1a2226c391537989060b429bac5bb07094cbe2e885d92451439e0e390e6841b0704106827ea60b0f0c3be52b9819602aa949c6bd0ad549ce30f873aa4cb1edc42c4831906220f2928c3cb088a0eba921c0872462193405c50f98d6a159a11fc0c5017a08fc87c523f8afe0eaa2bec1bf0afa1bb42e5444b818e112c91ac14b221d489630b867ca36f1b8c268515f8192162a8a1c0cb083648e2879d1710b8941462f285f1043d3fb60e48fec812f025c04a85f88c8b032c322502f82ba48fa7efc0c708fd3f6631f83e11e6718542fc480d901a0dda797c3df08053ca613091911dff414432b4ee784be1952745c6b322593836807849e9713184c8174945a422034c7ef425380ea4992125c2530be2092a3f3c619128915862b084248f7f225c889855c8f3f17f49494793804a00a409084ea8b1702247fa45838d4e1a0a2b0c6231fea109a160c63b0b09089e0b68edc816b02d474580d50ac106e6308856681cb02ec05c843104521efa05ac227016a01ec25380770b063cbc9d280e50dde3cd2072ce0d1e3a089c25380b500f601dc2c18f2f274a1b7c0758b89019e339c07281bf038a1bf47738edd2042391c14a82c124e61f9a072c0b5005201ec11384a701ca1e4c0dc8edd006a0ea42188f330b063cbc0228b89246a4d7c77f8f2d1c2a3a9c1e291af242103967998e0d1e3a02d40678ce71e560eec2c581b91dba3ca48108e47052a0394928879e9e53089c25380b500f601dc2c18f2f0d6e4e9277fc0b500f601dc9d28ce71e51162e795858b1dfd3ca635b92469dff3ccc77f85711c1a02d40758ee7044e129c03d80770b063cbc9d286b7044e383425380b500f601dc2c18f2f274a1c3429a8b969c1b089c25380b500f601dc2c18f2f27424e923c9c3a926ea0eb22c1c227094e02d403d8029095a3cac1d48451075a160c0de81cb0b0e4dec16245839e3a089c2568f2b005202d403d84a70752111479683c3171201143c98ea701ae391c019909b0f4e037c1d680eb019e339c0778ee7055206e40df85831e4e3b7479986a3029a0a5437186b714bd1e4e11384ad1e5600a405a807b094e0ea42228f2d07864d7c70a8431008a03ac5c480cf24221e643d2878b01de00d476e81c303723b9a2b7c5c50977186c7ec4227808a2e2401482271d4e037c06b8e47006615bc79684bb21361e9c433456f844e3a9c06b8e4700423832113c045019e03c411387a6888f05640c74413883a029a207c037077a426a113c0b500e62e240108029024604940948e471b763cc406c9143014e3ca420d80371e5a12ec84d40b5816a035c75382271e5a103c797915f019604946dd440f8826103c70a80b501aa3a2c06b8ea7008a2e240678029088e3cac0948f31092e3ca401b83bf26a21df43d387950add111e05a80d51d1601145c480cf03fe1e9c9a887928827089c79680b501aa3a2c0228b89019e0f2c1eb83d11e563cbc79481ff26a21e9a207c2271e5a02d467380c708263ca48af8f2f236e36ec91287a30f6e103c795836b27120efc1f98376881f031c01080290796111c9c483ab260a103c32390f31fe9489605a82271e5a031c8af8f2f01aa3a2c067802901e207fc25383791e5546de05a80d7024a3a9a8afc01b0026041c1eb807ca28704a49cf8f30844f089c01b87939e52104e05a80d71d4e125c0948f30844f00a405a80d90976035474580d71d4e01145c480cf004e1df43ca87a101de03c425382271e56104c70a9211269e10c411483a9033201e41618ee688470f3403e4413819e2e2405a80d71d4e0354745802901b212ec0928dbb0186) (ReplayFast.packedGroup 6 0x1f8449f893b057a46fc9d282b1055e0f1c0d584a90999545617893b321a222a486d551385e21b1c19c82870d2a48ac42087e10fb20ae42ce829f0dd20ac406883c709523f32a88c8370f4203c22ead3730ba92d9e40290490c6a2d9aa56c287067252b2a87cdc3024a3ab2a86c1dd049d542e2f485ef0cf51b7636e86470b0d54261f880a6aa0f18ec2c451d185724742a82c1e104e9540e9979180aa0313a485d54ff8c761b742d78584a9fb0b448618726a9b318eca6c53ad8c524eb28fcc61523f153ee57c8fd316b947e601f8039290247e2a7cc5ff0e3d53de0e3901ea9eb18a431a8be4a9e700fc01c842ca9e3479c44a54efa93e1cfaa76c301276541be34b906ea9d7074c3f954e9804e04828c5c3df0ca6462c21b54e7a07644a20cbc1e5032d53969c48220a9b31844a6c45bf8b4616fc42354e38fae0a7aa70c71b03a650561ef9414a4530cec31b81d72451537e04b8120851f156c14786e6a9bb180c3008afca9b74ee458654d98b5e19eaa6bc63907be2182a6ac6111fc1534e7de8483257d534630b8222a99f18bc2bb54cd867647a25fbc5a317ed532e5e58be908be302aa64d4c916c51fae19787ea9f1b3e1c7c686e31eb153265b8845f16c9531e0549273011a13aaa62d2b927fe19faa61c26126c61f04a0d54c1a6c61f02a5fc6130eb21ccaa53c2bf0d82529aa52c2bd294952f62908b8ca45b18d41ef922ca97709645a040d581fe035284fc33523d11cde39b909f0e7551f6a3e8b0904b22ceaa49c31105ee2ee290cd493243152e6451885aa96f3d843978f5ca96b0c441848b74a967422c1a754b18c6a4122a57cfbd23b51a5638c8694a95b4cbc9de5207a40e301aa4fc637293d52ae31485ff23014f2e18681cf279552a63209004a937526c53f54a7860e220a726c72f1c9948ae3f694a68d2b48ac34a887921a2529e45192bea457177c91554a5861a220aa51c335165d52863148582a93f18d459a549da93a2dd41838b0ca93b0c2c1878ae8a9370cbc56051ed8c6e0cd418891ed2091422e320908aa93318341879180a77319049dc5497865e52561968b40a9270be417a8b0ca923192c845548f850a2d5208ec11f023a416a92ac07524a952363259004a91739ec0998df6a91321a459f5465a8ca0bbaa43c2e10bf14e360eb938d218152162d7867ca9070cb452251f980de00fc01c806926ae47e2a0fc61508da507aa40c46d07c210a2a3fc60b178551de32591c5063651daa3ec26104be2b7aa3bd0df28ed51ee3a78156a8f30c6c8cc4b119622164c58a468f857e1a3aa3bc341229551d63218584a38b188404c91c4a7ef097c9fb547184be51c2a39c2bf276151c63168656a8df00fc01e856c8d1f0c1c347459f857e167a8dfc6c7237d51b627a924a909f18348c88259039e213c44b47dd8fba226aa35c641069d51a61b28eac87330e647e75467839e0964a0d4877a6e602a22e9c2f90e2e0cac14386d30ba621dc390546583c20c9a954d21f06ce05a412b8220832f065c9545463866225b2a30c32705d5517ea248f20a8bb163c1ba8fe0a8b7079c19f82eaa8b32c4c2c88b16a8af1b5c2c25455a1864642a29c3df1099419e305863920cd514615b829ea89f074c130919b024a4f72a26c04f00a21632a25c5f70441511ea2389228f77063c3dd87a6a817189ca05544986b63ceaa23c61d0ad151162cc86c30dcd510e30d8568a8571514a15400f8f7a003a973d2e7243d44be014802b225d510622f8f2ea87f0cb40eb82d4a87b18242ac543b865646b2973c7db0ab90e06015838125cd50e63159430a86f19341f585f8a86b01e403b85ce909f1f1c0fd468f8c0605b42d192970ab61a3c42754339e624ffc6ed543188be194a78dc2f51e360beaa17d38902ad50b6286834aa8571b3c43c542983ae097c78d82d0a84f190c36d8586a84b17a42fb8224a84700f401c821ca8430094014812097ab18042fe8bd4a83f0f8421550038c2a400a8e6c6c72399507636e9116a837027430781faa83301dc0388274a82f398c0998ddaa82b183c426541395aa097c526541183064492a07c30914c15036141829ea11f18ac847540b8b321952a04cacf14ee06345265407882210842fc4eb19d6204946e554059d6604946e752978bfa4a5aa01d373014d50069a5808904494ffe06480aaa7fb17942f78424a7f73d5409b8e50a7f30f542e753f3861a0c2457853efa7de04dc9f953f78c5a19529fac6d70b0d39b67368137027635fa9f9c1291c594fc62c781690acd4fbe72681231d514fa69f48b83056e2e9a113c307044d4fb6065858aa7d7072413f41818b3230520b3c647032e059c0c08586a7d30afc15e8b5aa7cf088c9c491c6a7cb0b7c27553e3849a42dc12a53e1949e0cc453c53dfa0d6066a9eec60303f54aee82f92bb2749218e2b388630ad93fde30e820b0ace15b41ea8ff6a7b70954062827ea5cf15b49738178a7b3079c19f82eea4e7022405445038a0649ca9ebc6170cfd1f8e157823b0f9e1f8a865c63b0cfa432c88b52a98c8e09349548586a7ab163c32a40f784be2c8a06ac0d501ed4f4e2d18ee6a7a31b347de84832092177486053cf8c0a1ab42ad53cd8b464e929e5c60904b204940fd4ee78c5a3b9a9d2c6c727494f261f2904ca78f168c94cd29910092c8e31485fd100a168c59153c58c52)))) (q (q (q (ReplayFast.packedGroup 6 0x55b63048fdcaad7000c53b427b819209ea8ffc6c1254247fc4f15569866a1d12ab3c33310b5559681d874483e717840f950a7967a0cd485352158e8a1d0c2ee9214aac7172c34055618c2e414433f4f739ee63bbaaafc339173555762c88accaab741fc53a55598c521d12aabc59110f9419e2779066aaab1b34a56555385f250fc8619364aaa3190480154818092011ca40554f89ea1ffa963d2c7111d1a5619986949dcf225c4228ee6aa9b136435b870e8acb1ad42b241f383e610222b2c63d0daa1592aa5c3cd07592ece12f908e95072ecc54155498db21c4286ac3750939159630885b927223c5c2b2867921aa1c32aa3c60b2a8b13bc39255438d5a46429cbc3d9272d550615f86ab0dcd2ece2868bb2aa7f0984847553d8d964252a9dc6b30ec642ca3dcc0e305451e963bf8724847b19f434086130edd058e0dd8163047a0662005c7a50f72002aa9cc081015d54de107915eaa6b082c97755338d661cca9f8c6ab0fb2210490f93f10b3954ae18d9528a9cb049475a54cf86ba3d82a16c0a9015649cc9ff802100e203a49f7542b8c2a19f433d84750edd34366868b7690ab0f9442a510d8a9645dc25b9146992f00844f7c07101d122260f080990636184c830934b044a19849b947fba79e44348cb47e58ede3d6239bc1690b1e4112158cc970562000c17b94cf18250ac664b86df05621aec16784fb063a1cda158cc9700060ac43558b76856719040ee826b29c90ac631086bb192e0af41958003050e1c6c36386df0fca1fb43f0884105660ac415791bf274a060c264858f03560f1c0008ac1094e12a4a1584fb21b2148460387732a5612723f2d42d03de325c15e832b00060a1c363913f2a66193c5a0953503060abc3f087e50ff622241b391bf274a06d41e389eb13de1f52a9ad42d2a6643040e682cf04d61904127893f02aa0d2aa99c6df192e54c6310952d8ee64362a16c62105e24b2264bc2bd06560b3c36f82c505ee325c190942d1ea1325e0018c970d5634362868a62992f140436f82c5057a0cac143871b059e1b1ca9687ed0fc2210415982b1055e46fc9d281ab078e000425488791a0234341a5814d0252325aa96c2f7057a140436f82c506560b3ca1d850d069604a47ae54cf8d4e0af419582870d8e533ca5887df0ff2220415982b1055e0d9c9d281a7078e54b4000552f89de2a6a000cfcd00021332a72d4e5049d54b625485d2aa471854a9154b185f252c2a2ad455225554ae8bc9506a99f1a9c8df888129633f543bf90c10bb21c82a33c30d28cd0e0630d838081ef0cd407b52e3803e4b8a8bbd0b122ed4b3e30892cea1631af485851f98d9652c242ac85523f1520636494cea5fb1854a404bd58bfe2f528e7c609239d05860b092fc81cb06ac07255298c423ee2a93c593182d54961eb847ea8eb1b6ca3a552388ea19faa90c45b0855545603c9514aa3f147c23f551d8c9e1dd2a8dc61928dd54662d78568aa2f01c423f551580e21202a89c3750b1e4502a2ec1d705a1423e300908ea1b70f1c26640038006436a7aac7e12455279e886871e8007000c27d8f5480073d5400195130e7617a436f873d0e6e140c4508fd528ba0ce439e8287059e13ac286810b24e60d2c4f382d2aa271aec7aa54858b1e116c912545d9eaa188400192c8a4f3077c0cc4f5591521e0c4508fd511461f8400183390e7a1b1c36f8287059e0b1415e82af03060bdc81891ad1eb23d4467f8367039a1db41a482570c8204941278dc302524e2493c8f54a8a70dbc1c553e78d7a40029f1c26b0cf94f463148652a00b15343239004a59f18eca4251858d7a401c1c4858f230a12721f4c63f07d10ace023804505654a8e329945d080948ce305945290b31ec442c455d86ea15722cec6ab0b393f960c186dd1605279e09e81391bc1278e35492ce92930f4c25247f783ba4f9a3e9c37509491dee35486070ab51a5615e8f6088bb19348e3400380060bc419c86c7050e48a4915877b0fc2252459f82bd27a20abc3fb818306ce095c0d3845d17d219343e98b0d03ba1a5455f445d85e20ce49e8881d13ce278c143932f245218d43f990490bc2074c4508fd5235a042c092812921422f2c203845d08be1f525b3c2bd0561252627982cf00060c8c1788339050e1b1c91587e10ef648a439e86df0a1a436c1a588a1057a3f541578a4d235a060c49f81290eda3e6a49fc1dd0c8209ac126493b813a183c7f247d386720bc495193b28ef71b1c35394ac86db166443e400380061aac1b685090a4229621b6c6df06da000c35582f106720a1c363922b0fc248a439e82cf16ce22847ea91ad2062042c0e682bd055e060c27d84eb0bd217bc1f890d90ee614341a593e314750db6a8a80030d560bc419c82870d8e48ac3f0922917120db431f86c7050e2ba459081dd04d60af4157818314b21a5605b824e871f0554127436d9712545432780030d561a241788339050e1b1c91587e124522ba4590893b16ca24fc04c81dd277209ac15e93d10c8218d41ee82af0fee1fcc824818306ce076c0ec88a51142093c0d388291faa02b43ea8265235a48cc3e9810d0ef60e3c1b64003aa260ce41439517057a0bc4363922b0fc20abc42091bf05621a542548045274a06ac1e392290996133441f800312921ef4a228190aa2f2e2417886c706720a1c34a922b1082) (ReplayFast.packedGroup 6 0x164460f41818a9615340c08c18a747194467d53a18d3a1a6438687110a6a1dc29b8c69d0d32136438853478a96154410592cb838205ea58cc16d16314afe61b8125193d4a7e38783db20194a4606d9346a493164c6b452418e1e0f6c2e4522d9a060d94674522787ae121290dc3d9173547c627c90a107ca1854212842d08ee162a8d4c5eb0be219ea853c1290276368a852c1370276362a832d21b1129390630693649c370cd412f8f3e9c173d341ae8f9a85d351941744daf807600e401e8e41026636ba703c13b1bbd36d630e85b121f1304612c8261124d303ea788726981317042e1807c98070e747d54be78c7e014402583e121492f261ef92ae86ab18d494f4235846a0b1a1a9c6a70bfe18a43608bc917ce0d4c1aa8da897cf2f2435385ff0c521b044029299114a0d7c9484bc98bfe1a9cabb9364976f16cca2b4b73862e3aba150c31723661f741504b3d9b6a372c0de819896171b34199912495a70c3c306833523d209640e790a6935b26b44d5802c957b1cbc3ba49e1814e02ac30b937283270aac0c9442380a2108a45cc5f70bd653ca44cc6bb0e9246f2444c6210e75208619782fa8f0b4d9c3c293c28b7716ec07347818c6e22e2338c621063607848f8873a8b771434569457d862e1a0a175c3150d050ace0998dd481cf2224073417785d62edcaaf80e781ce40c460784fd1c1630441758bb70ffe2dcc085828505fa0b4c86888a91c35039e1758bb716e60a1417e80e705a243444548e0b1c363042073cb732062303c55e80991c0e30243098bc91c16304444c882105d62edc4f089df039a17642ee85e103ae2cf432091c504d650dc5f386bb21b213ec07382b30442060c2ea807500e2032c33e858f02ee4b3c601907120ba1e020bbd29b0afa4922073c4fb0d7619048e283f107de09ac0739025127e093c0bb823d02aa110a0bbc1c526e205f4252849d004e041c07440e789f6184c86c86bb013205d40bb802d0ce219f42dd9241094a127407380d9096e1382338c16905fa0a1422d867127460dd47978405026204fc16987ed21a21f6445482a10d0a412255ecbc91c1630441758bb71616074c180860f245a2f9c2908abc9c0f382c608862917920bac5db82f71c0e2c2c0e994c29c0f382c32787732062381c60746cf8d161c822cac6cf0b2940c670585d09127150c302906511851a4634886870d1a1a4c4494b9b8a9a152c2e545d185d62edc81885d90ba2304417c87f3173540c61758bb7060a40c281ed575111d40c660882eb176e557c60882eb176e40f42ee8b9b2062434444d88a91f8d42f635693bca07b304481e888f1f7a5624824503d85d62edc9468b72a06b0cbc45cc8b9206a1a2c9135035a0921a1445c48999c1630441758bb72abe382c60888991812229cac4904a9d5f17fc390489991322dca3f8c8a70fe20a1c36692be91330bac5db82f71132303c45387f1050a3abc3ac8c11065e562495f4eaf9132303c757861721b12fee14292be91332dcc1758bb705f222644618bfb0a963abc3f8936727822cf4a548bc89d5f1fc458582eb176e44ac5cd45878b1a161c1b892ca870f07140bd41eb851207ac17742eb91122af481a833f2b160b145cd8b73056e3abc0f382eb070e0c9c09494b6a06b0e1c5858b3d04b240d47058c110c6e40f45cd50a7914a22843e3877f03f604ec42e503d88aa2dca81ac387061a2c2a1c1c38309493fbe09b829e9c37216c5cd488997360ccc70d45958c6240d2294c72d235219521c3c595181e0c6c1c38b9b217a2fec5b989e113be0b14444830906660cc455e8c11167a4e84294947718122f9c23e958f17910e1e1c3888996e60adc5cd43878b2a303c18d8b73070e0b141848f50870f1654607831b070e4b345e4438787e60b1485e8bfb0b2a303c18d8fef0c3a2dcc0f08309157a0d0c19f8b9b18221dcc59e90a7111218dc31d85af205e115481e9141283a541c12b838707060ea4220823c8b2b165455e53c189de182c8b550a7967a2e6c601818d2b063c122cacb73062e1abc38e8b9b0506148c60886cd02360b143b782b706663d8475a833f214e2cf445191ed0fb2165285ed0bd06364f04705876ea14f0cfc85353c1a17a0c6c607860505e22dcc3588abd0a4630445cd82c50d9a0adc19993ad2302344c6048635278142f685e8abca78342145f350bda782154c5b981e117360b1415b95930c42524459e833f27761dcc85e5593981e1dbc1858f58a9234f045b994910d622e6c6088b730612564c08d91f4ab271dcc83b8889114605a4ac8c7d9243d4f065cd94911792154c5b982c5056e0c2455e834327822cf429493bb17ce11f4604958f88be3d4aa48d49116e64b3460783170ede2e6c16282b71eb152465b992cd181e0c5c0f089e113be2e6c16282b719fe524486f82e706862af2a48cb73056e188c82694910c7a2cf460493af86624ebaac6c0890059562e08d8abcab131b345cd5503865e4de6997950326f21c82ac3c2f706222efaac2c2f7061a28a2ac1d017033d56062c9887ca86318aca18557f879e0eaaab6c5432ad94e6e30b939aaafb185423a916387ca458aabdc6790cf6033423f4eed857a3bb2abccf430aae3b92abbc6290d82225c44a888f108a21047de86550dce0d6440255759f7a41daab9c4ef232d50c62d19430aae3223cab7cfbd2acd)) (q (ReplayFast.packedGroup 6 0x43bc5ebcc3b026631d24f5c1c70be6179c34c842b0942032480f44638a96153c1c583f31982336c6ab8035008e118a4dac9b5078e0f146ab49b5a41a35823c6c78d0a9a301a3c6c76f0dbe4a3c237920b136a4a3c2378189223e0ee402484d113d61e3250bc54b0a9e4bfa4e4cd5b0ae233624dac189197600d42378d53078e1dbc36f928f223e4a3c66a804721e121660c0928f08de1a742f685f50a9615342a7806700ca01340258051142e0e2c3df88590ee2131c5f389c9136a0e7466a892f0a5642840a682548f7f35546b4453d8c0a1ab43df9196830306240c0846f0bda152c2f3853d24ce42b416281c70cf61da45ff45ad87820f1c6a2453d8a7a42b42d6853d215a1a64251885982121c1c165453d986a4a3caba8bd710b215c42a68ba308de179c0c085ed038e19ec29e82f1186a0ad434c8cfb261e3084aaf84ed0c0a1ab438384a316fe038c8084bd78bda179c2378181038e19f433d807b0a7a15342a78bd724ce0eb44e79318a51f15342a892f4a4cf1a6423781810a7a16b45eb84a29fe315342a783ad0a320eaa5ebc707265233ec3b74b1d8756350242ccd410aae32ea2d6c53d08de179c0c085ed0cf64d1c33c80cd038e49a42a593130212222c503453d986a11bc34e86991fe214f42d6870b240d16b661a81810c9e17d4350854b0bce2f5c36f8763251e04140c482c30346071c0de9009043e0bb49338b1d1a3632d42d686af0aae2e845899455177916b668d8cb5199e0f042ab935d10b216b2947cff126252f5e61a92070a7b3fc40c0846f0bda179c34c8bd70ed2128c24e81050a7a4a3a5ebcff1030211bc34e85ed0bce1a6433d870b17ae42a2994c1090bda179c383853f251f42a433e4ff1830211bc2f685e7251e3fc41eb8678a64f04242f685e709b242a433d853f0cf93fc60848c35030211bc2f685e70a9a15442a78699251e19e433d8735038e0334854819d270a4e0402f802d0846285c6aacce10ae2355261ac46f1ad24a3c61a4cfb8e5e4c3a673c11727b130d661a846f038e33dc67383631a5d339e2378d6919ce1a6424e872f064d339e2f685e708de06040e3867d038617d434c8221094612748a680210ccd30d6856931297af0414251492f92e2285c0c6892e830306240c042259a6604d463e418199f6060434c932918321c1c993849d094600ec9c387710a7a13fc11293bd04c22f5a112c5f50d42179c2a6855103de087c1128ff1038e0324ac3819d04fa32d466782290f212f5e2a593bd061a32d468d8ce70aae4ffc61a8bd6a70f06049938cfb265230642a580990eca4ef41868cb51a36155c5ff53298302179c99392c908de06049938d2f0bea1a842f386990eda1dc4ac3870705da127427f940124e604e462053278bea179c987872f0eda1dc438a810505860c9c03981c717020882987c699093a4a3e38382c4a0230a0c6074cfb981a060416286990e0e305e298849c830311bc2a58181182e222e6b48d4b0aae331a0c0c1810a9a15440e3819d08de152c6b48d4b198e338460c85571f3a30542b892031aa9060623785ed0bea152c2f3854d0a9e35a46a58cc719f6155c5018c17182a0604328826104be3e746ae8b1316920424934888b202233841278571264e355208bc113022e416a933c2f123f62c72237c1cb08de56725c0d14d09fe4ca258ccc1716322e02237c46f2267072c856c1050585390e2fa86a1251e0d22237ce4308de42b40b887090e0a15042e0854b0a9e530c38a446f82e2170472187050e1215342a881cb033a17b42a585e70a9e19fca91846f08f60e2ca2c9267226615340268971142e24bc98c818d1392336c63f84ad19a9499e2a5854f02e217043828e430bda548c1c581cb0bce19fc23d85f51ef244ce80f87149c8705c4382854d0aa2072c0ce858f0bda17d42a585e72b362ffc5cf92672b3e4c3c5bb9133161e0264135821f0442093c9c483211c864e1aacfc1cb2b3b389c161486f90de1952933c1cb24ce566c2a68551039606745cf854b17fe163c8aa893f161e44cc5bb50ad8a9615341ec90aca2b304049c29158a0ab17d435085510a9e24b4595892f06562cc482a82eeab37163c2a68b77180e2d048678b9eab334e047fa559787b6564aacac133024a3182ac9c1c917352c6e2a5854d16362c4a903c54b0a9a481a965c54b0aa24b2aac7c2bf27394b662a5854d0396563a691d2d9071530d661a8d1b07f2348aac7c3d50b95562e888890c992b32541b28c98ab1306fc0cd55838ce6344a60dc06d00d209d258ec54b163a2e145df82f5183632d265bcce3196207d46184c6f996e340c14a8c6e989f312c1b08c4eaaff332c2b88d06aaef10641c544bd8a9a153c25e83acaaeb32b42ab8cd2a9e3179c2f6867b0cfa152c2a78699285653c43b7555f8b1e179c2f6867b0cfa152c2a7869928561dbc23c94f0a9e70c548904b1b9636164c58b54f18a7a14fc8b754c389fe0e2a89ad1351185306e60d816d163923ee34c853b1aca23ec87b49e793ce1562437c86d0efe21bc40886990d5a465c2ac84ed21a952469b5824e928325046b25477998e33ec0fa8c429ff7331c689829518f922d66588d0b1a1200d41e184d1107a426c0248047116a341c66581bf1ff551962a5854d00ea01cc2e454598a9a153cabf4c198a9a30629dec54b0a9a516260cc1810b46) (ReplayFast.packedGroup 6 0x152c2a685a70b8a11b22d3c69d0a96153434c929f0e1915de1c78b1902de4d1c23782a50302152c2a685a70aee255458d8b311a0632c4665833f034a2d243b68b170b921b7ca328e270e060f6445a4b4983021da43398d110a96153456d8ad10b262b2a598c54b054a05bc237838f0b4e15dc15b8953164f27ac5314b1b839209b458b4b198a9a15440dd819c93d72c6402789ea92ab152c152816f08de0e3c2d38577164e0adc4aa8b1a964f152c152816f08de0e3c2d3857703022dec68149eb8bda17d419f90e9163115de12b82f10aed169e1c782a50302152c2a685a713d62cc41588b4f0ed24dc492a900c93d7169c1c7846f0a96153434c89eb0eda2c5c806870307aa305a58bcb830ed927ae0b7838f08de27aa2d3c16f071e11bc152854b0b4e1dc2589c6ad28a927ae13583228b4f095c178831f04d615de5a48b51164e0adc89a438f8bda17d42bb8b1713d62c4c1a5838f030211dc2d34b8383024e82589c16f0aee2c5c4f582db162606045bfd0b50a62389258dc95315822c663508ce6962f11bc58b8b1b16322c4e2bb8b1316f70cfc5604b1b8b1e06049b84b1982de11bc1904b178b1e2bc2589c18124592bc657185ed0bce1dbc3b6867d08f253c2571c1810d3a17b42f386990e1a19ec2364a1585de0c82502c03b0aa2153c04780d7005927ae2f685f5049a11dc69d48db83a653f242ccae30a962d240c0855102fe1f3459345778aee0a942378b510a962d2430286ad02de0bc40c08b2705060adc68182db19321ece0948123181d15de0c08349245911be04c818108de15dc3d988591c4a1d9c58748598132152c589854d162e06042a8817f19622c642c88d110b8a344c04c8765161d1ece04c854b1626153458b81810aa205fc65887b3163216442aa8d108f670604ac1809903021a746888b1b0ec6420a2bbc54b013206042a8817f08de32c41528d0d0aee340c0b787cd0f66236c4f5825710b20cfc78d8bbc93d7060404c85ed0be6179c65b867b0cfa032c397858b09d5236e2a58551013205fc0c085ed0bea11dc46d9491196d24be0a780e091b70604ac148598a962b2a3d9c54b013206042a8817f19622c641308ce30aaa0604681854d0aa20984671885f0a96305434e86991a2255fc60c92030e2115de5a4816d15c51556a3293ea88df155415b82bd170611bc69f4555854a155415b8b27067e298a2aac16f01320c7223bc54d0aa206fc0ce416f8d32179c15284631a2e05bc39a818119fe0adc9f4846f8eca2dda0b7c18119fe05bc15b81810d4217d41768cff08de17b42f985e712a642ea0b7c4770aaa32140c0854b0a9a15441a58145029e32749988c4f010a217c66780af0f321ecc5bd8b8516c2488c3568cb528aa05ba2aac477030233fc2fa854b0bce15342a882ab199e06747f981bf202e32d46978af116f62e145b0855528a911de0c082b719fd11be026804f08dd118e231809927e5118e1888309170910be3138654854b15342a88229034211dc1a48cd1031a118c1528d1705f20bd46108099162d0a962a685510452068423b834919a206340c08d03057a10bc23182a505e251743f787c70aee308404c8b1704b2519c6748bdd2a7609da2bbc54d0aa208a40d08477069233442a5818d182a4efc2314477830217d4350854b0a9a11dc42c82ed05e215dc0c68c1511b602641078c2116fe1ab43028283056e326461881310256303a46dc85908ee1a842fa82ed268e15dc0c6854d0a9630540c08b1716fe1f3615b816d196115de2a685510452068442c8c930d4217d417684770aee083c0928c2c8aef11dc35085f510b20bb49a3854d0aa208a40d08cad006a060466582bb057a152c13b864f125e281460a8b130c661b4488a87cd2072236c2bb83bb241124be13b854d0aa206846498123025233846328cdd092e55d43398cde90b315342a882290342060442c8ccb19a20b6c1b08cce90b308a42a6892f031a285408b8ad088ef08a40c0854d08ee24bc0c68a1510b2045c1a7922c90b315340c68229030217d435082ef069e216467182b716fd216635085f505de15340c6818104622dfc15b8155189511de2a6855104520684664854d0aa208a40d0818106ca332a237cc850556333a231ca83031a2cc2217cc1f174e06345a7418188de17b42a5854f030210bc231885908da4b5c993847700f20e2a42cc4d91f3911b62368d6888c710bc0c0854b0a9e1a64162870724d20e2c27f84a1020a403caa7442f88c602640c0846f0d3a152c2a68699085e01d403c807b07a60b2c385876304fe301c5ff8b0f181a16441308cf6885f118c0c0803f08de152c2a7930b1f96216416287630a9610bc4e4cbff0b22303242cc1810a96153c1c592cd05e202641ba854d1746305458b860916fe1ac40b692e68f1b27246a644778bda179c7ce90a90cf5118e23785ed0bce118c23b878d0cf21c1c3b7478d8302118c1e9928f08de1a74350854d0d321dc46b4846d09aa42343df8c0688ef152c2a7818108c60f4c1c584930916216401f846f083211dc3b88d6718fa04fc62144778bda179c23b90e70cf61c1ca15446388de118c6b48f9d240d11b660c854b0a9a16eca938c1c88c72164947846f0312447c0c085ed0a96179c2a6854f0ee21dbc32786df0f1a0f24813838b08620fcc236867d136a118c4f58497083e))) (q (q (ReplayFast.packedGroup 6 0xec46a0846d014a31c406a8c870a9612b41ce8d451542041c270859307b63522236cacd15620e7455244638a96153480c438f8ede352a1c3c72f0ee10d5e05289cf18e10a9620d92b8831f012c50240a5814a34140c7836519d509962988d4a831f09948ae81352a6e346a0a4c5510a9e00e4ac6412d8376090c83440a5a2ba02940998137186e450c6a340b3848a0522052c0e300661a842a8854f251e334c02380a519d6069c1ae8d37016608a41188c51009604b40c780390186021c016892f0171063e95f812d814a33ac9478cd30066011c0d3835d1a6e02cc1188c510452052406182648167350c096818f0f161e642f985e70faa0d8c0f780b31a96346c61b936b18a24d3c64f927305b610943978322825b0e3c6a540b38a9615440f781f5244232e2052c265014a31440e3928f19a6011c0c780330a9615448fe80c919720694059820f2a6e09d464f8229010a1e2c3cc80ae816715442a591fd19724a3c66980b30f62346c99d81ef25d602240968c9e814b099405281351a3509960998c36831f0ecc13240b3a51e00cc669804701660e1c3c3854d0a9e0ecc132818f054a35241dd93171a810a960e587092435063e1d9869d0d42153434c8d4507724c640c742658a9615342368d4281671e5c08082a51a6e118c1328ceb01660d5c61b846f18a2053c12280b9004203d21abc797054a34dc231826519d60d5c1d98cd3008e00cc2a5855123fa32e40d2878688df1e5c231953886af02cc0e38101009a456403e814f00723144a9c8c36816715342a78075018a03340648c511a8630dc0598431086a2c72132ccd3034e118c02387d1006611bc23b878704ae0404026854b0a9a0ecc1ab8d4903964554382807d0c9e00f401c947704c911de66980470066152c2a6878707660d5c9bb8d4888df040403982cb19a600cc2378d4906ae10ba237c7051a9511b61e193231a8a1c249bb4463854a34dc231874f1a95118e1148153069d0a96152835d19d50e3e2a5854d0c9e19446a487050b890a966a58cd3008e00cc2a6887b054a0e3c6a44387834e06ac67583871a9110be023838f83561e1a1c3c54b0a9a352c3829338854b152c2a683b306ae0a946a44357876616b41dd84bd1a81029604380a4854b072433985c8831f42346a0418183520aac0c7416f86ae4d3467f41598b2616442dd4117822e0e1c0ac847716322b8c5788b170ed22b020acc159065217b42fa82a5070e293c12a838f02de0604350817f11de298c17782b7252232041568cca871f17b42fa804b009e09521c3c15902de0e1c08b818106562d845df830b056e0c8467f4387854a05641949055022e05bc0c085f50d42152c2f3854d05ce27ac1c7806f007e00f401c8953064e0adc88882211c02403468842a582de0cc40ac417f86562a2a08bc099022e05bc0ac833110b1045e152811712a62c9c5b041178aa202642a5817f054a0e1c2fa86a102b20ca4177816f03020e3c3e6890f1472243408b438f8a96280c4f58aca870f05bc0c0854b177a1f3457d42a582b20cac0b7c42f08c60e1c5d482a502de2cac58b826b15ee4b2c18783270a960e3c5d044638a962e841c38ba90c0a0a9412b854d1746163c21793390ce61c0c5d2862710dd10be152816f1656152c5d0846d04d62bdc9658577198d0e1e152818101320e1c2318d1306b605621c3c387054a02649658af70a962e842bb8cc4870f15345d1854b1742060434e86990b1e16442c98ba5174e1d8c38642a583020564152835b19c50a961ae815882df25b44b88159065217d435087af05de045c53c415983020a940b781591c4905be152816f0bce1a64178873506222ea20acc2a51a6605bc0ac8ba9173e179c152869922710566152816f0a9a2e8c2a58ba103021a7434c81590e1a49245d34159854a11b433a858f0a9605bc5d086ad0c0a4d1c58c896b12de060469f8d13198e33844618d5d035e056444b91130ab20ef43c487bd031e08a41a482db195604944278c43041e2bda152c54d02de2e8c2a58ba108de163c15282f1070e2ea430288c3112e21142aa82570ce610bc5d245558aaa152c0b78ba1070e2ea4237858f054a0bc4461889722264f3c0b489710bea179c11086c3247605bc0c08b7f173d1b0e0b7854b17420e1c5d4846f0b1e0a9417888c3112e444c9e7816903022d6c1908c6f05b63244091931d18d115560b7854b17420e1c5d4846f0b1e0a9417888c3112e444c57b91cf16b50e1e237816f0a962e842a8809915ee0e1c2318555195e15de0b68b5a8aab11bc04c816f15ee163c2a68ba30a962e841308ba50ec62e9c361929516b5118e3398554854b11bc0b7854b174215442bb82a51752026457b838716b6118c89042a58b1e15345d1854b17421ab43fd8169054a095c3398ba50c4e414a2bbc16f0bce1a64276873b175225b44b885ed0be60c4468b8b9f216a143485d834a88df15340b78ba30a962e8423785910b262e945d38769173d11be0b7896d12e211bc5d4932b08c634ba237c16f0a962e84356860508de0bc44618897222615641ba85771aca14c45cf457792e21a642768b9f11f61272237c3111a5d0a962a58ba10bea179c152438fa2422d6a152c21f15ee53cc5ad416f8aee0e3c0b7846f054a22d45a0846d04d60c9a45ac57703021a74aa6857703024fa4689446d8302) (ReplayFast.packedGroup 6 0x10c644929118a500164009257000a0e842c989cb09fe263a3c4c4a7014a285c6a684ad191604048ea8ca30246125c63a45a5899620f42d288171a991b0e0528111142e152c2a6854f204e0f247ed84310716129c24b83f3083e16945eb4577814a044450b854b0a9a153c6ad8577204e0f247ed84310716129c1f985a48aef0444361857718811b0e6a98049014a044450b89b5092e31ec01987ac831f02940888a17136a152c2a786c3031e1e246b08c41092e107c63d838b00660f246a980490f5b13343e880db024632a23c4c0a502221b0c0c78a17136a152c2a784970f12342c6188c69083e00cc1c583c91a0e012426684ad1902048c06d8c988f1302940888a17092e22ac361818f136a1eb408880a5092e1e22455c69d0d321c442f6854b0bce153401987fb18ee488c371867d11551eb605281110d86063c34e86990e22285c27685ed0a96179c2a680430f5a1b8c07389ff142213fc28081591332287c33c87610c0e1ab408b835b20e91eb661e87ad18ad1e2608880a500ba206c8db8c77187a048c0a48ca48d8717d42a585e70a9a15440d186c3036a06dc0d881ab19c632c4665817b268e4bea361c1a30a9a154468881a9033a337a0c7c111031e15de0528133092e31ea0c7c111014a063c099849718d1063e34e86990e2202940888a17136a04cc0c7849718ed063e01880a50a96153c37180e70f12125c878804918e5044634c84a1022200c409d81251abe329c0c7900918b2343c02185771aca0f1c37181b721e115de09d8699014a1b0c1e884a1024a329c804857713a9044634c80a50d860f44250854b0a9e0e2c0888c3f025230a40c79009184630c402188af0aee0d9461748af986230f434e854b0a9a1a646208711078e1b8c0db80e721e211d4455ca0d02b227ea437c1cb21451b0e08886c31abe04ec61e46c3814a152c2a785e7022217cc215838b07920ecc03c85550d86132c41e886f115604ec094900f185122ae61f8d51006204940248ca7213640240db8d0e90df02942a5854f0bce17cc215838b07aa019c01f90f68d8702942a5854f0bce04442f9842b07160f2403c86c28f1b30ac0c48c308d8717cc27586c31aa204ec61c46c3894e12b48ea8c2702763232088c699022212822d0c5a1194e048c63c45a1825204dc630446d9ab204dc63a41118222029423785ed0be642d40c780db247601441ab930708b20fcc2368c5b0fa21b0c4cf446d80a2036c4da846d0f1a0104404881b08d2355c6a68c8b095a132a020c0410a9621bc2c985a1115e0172437c0410a9615344fa88b10b5201723c6c54b0a9a168c2cc89f488db01444da846d1012206c2688d5718ae353c21a846088db17cc2f6805108b2013c02089b50bce1534236867d24c6017445588b3116221bc3c6446d81b6152c2a891fd2a6e447c236805d027a00d465a446d9abe330c2368c8c822302942a68111204e14647ed45a58786118487684ca822316942a5854f014a0f541c583f308de04446a688fb0396072445acd0706ca33b2088c5a50a96153c05283d507160fcc088846f0d3a1534487892f1736172447d8ca301b648ec2638c8b095a22d44de492f80ca072c0e4923b1929243e2d2854b0a9e02941ea838b07e611bc0948d5911f6072c0e489d491f7152c2a68b9b0b921b7c32790ee91df33c468445a58a96153c05283d50716044423785f32506355c032804b00a216945f38b9b18ae353c21a89a5116b1da42a0487b895a1332437c651189210d467648598092011c66a47fb806600d463147d19ac2323c6a947cd8a9615345ec8bdb0b462f3a3d8c0d31f991ebe38292d88f5b107c9c4479b8396407a3cbc46301cd1e261e494c28f0f17b42a585e70a9a1714ac9867e8d87356c21a8d528b5b1ef43cd45778a96153433a900c8aab152c2a7869907160f4c25045258c0a1ab483944bd9ad24e8c6ae446f8a96153c1e89576871f1ab430289e68293152c2a78089083e46949cf40db809a036c0a442658e061712088c54b0a9e1a641ea8d22814b099464f8111014a351a132c1110be63172088c26502210d5e34e804d00a2131a088c5f30222351c27580a5814a31c409e813b1a3630dca9b900919d60d94682411186ae04440528c710d3a1a642728c9f071e123c0928c370836032c8a6870f1ffe1c421c7c4e5193e0d5c0108667024a30da1abc0a518e217cc2f383571a8e13ac212813b01ae38a461b43578222139464f8d43014a31c41c78d4507860d5c23789cf190d11be0698fcd0a9a153c25384ad274e35021abcd450dbe1a7434c8d490e220d5c0c48c87197211b68f28524871f02942478c708223039c23680a518e2044428e846f08ee13ec1c744778d321272237c03b0be6041c2708067091e4be427541119a9611bc6a08111009602946388a0508da1dbc85a8c9f0e5e049c68d446f814a31c47f8920300f60f3c6a28d490dc6484c682411198a211b408b80a518e217b42f98699071a11bc218851908b203546438111193e139424e810707ae1382088c0d3010a48444a2879700061eb4088446f88da14ac1c680a518e21a742f9846f098e234c2478d4709d604ec91d8c3688df129c23681170d82152c34c84b91a8a12741dc84cb09da139427d8837193e1e549a78ab7157e1aa48f6446d8a9a148c55c851b0a46147c555854d0a9e)) (q (ReplayFast.packedGroup 6 0x44a42848986859700ec01f84f3093d05de16581771319063e01c803f1bf23ea41fc8fb082ef206c0bb86a90ff6279445a818f09da441444a884111de24f42ce895c91df206c0bb806b007200f403685a313b644444ae8901013a24f4164816d0572369a45ac7fb13ca268c4ae88b511421dfcab948b58f7618d436092c491671aec251483b8d7625420bbc1770f75206e3dd81770f7600f401f89cd08da1af42b6886113ca22e430e89db0d4e13b448091b92586223a1d3d29313990b2e3dd873d116a1dbc45a803d097601ac01f806d10360e9c41d8a0112d20b2c776483b8f76206c1d386a70d82163c01e84bb115623bc888883b0aee240c4d4830f116523be0348039007e01bc24284f9084d20ee01e803f1116190441d48b38c6a1a0a455c4f9031d0e9e2c7803d097601ac01d8039007e01bc4fe88b325fa056450783a709c222aa459c069007200fc03784f907ca4d5c213481b80da01bc40d864110762e6c6b448ab89f2127a40dc06f00d601a401d8039007e13e424f842709c2202628c84848f7700ec01e806d00de1eec40d8a211012286c45888ab133a12ec50185cf0d5222cc45a8a2312a6236c3b58e7d1df60a5c14a90651185236e01d8039007e234627f849f0a66109a45cc03b007e129245ac03b007e1aec28284a491571eec4048a1b00da206c03788ab08da173c51088b1116a2884035803b007200f401f806d12da0b2415c8f651dd6396c6e88f71052e0ffc7ab872f1ed922d63dd895291671eec40d88b3144122ae3dd88ab12a522ce363896c916301ac034803d007e01b4037858f0b464a4c50348ab8f76202450d881b1442288c353803d007e22aca7c8895108222c4949858f0b3a25b2458ca2114461a9c50d88ab29f2225c4228601140650c44d988af8a1227b2455c3f314362884034803b007200fc036806f09da12944f686bd0a12280c2e789b30902168c22f8fa307fe37ba404c7bb0c82045c404883b133920263dd88611012280a430c03d007e1af442cc6110ad920ee27c88b9200520263dd87fb1446562c40484f312a605b401c803d09de02746d6418f80d600ec01f806f031e127a419c54321f9206e404881789e61fa2404c7bb13d9200688889f68ff700ec01f86bb09f612923e6c52311d11eee29188d08f5f00ec01f84a50a5a128a3d6c5ff0e491e763ce894d056e259a3cec2bd057e24c23c6c03b007e1e2e34b84a48f131ad48ce46e19afa049471846c38a4604822d2c97b08da260a2d0c96108da25a22bbc6050c1a240a2aac523017514f64b4895105722872268c60d11b507e62a188610f8207e223bc7632a6511be01d803f09a6127a236c6b92a35118e027804b0bee17bc12a439f8792514a089c11305164f62132d029238e06620a4c5a306a5044600283752625036e002837508ed02ce1b5839e814b1eec0774005814a00142458493016611bc98140b384ca118c13285e7014a001424584930aaa17cc2158149006604441f980b308da04dc06d83c519ea250464681b508d212ae02290ea88c70524052800509164c7a132c005014a099438492d884cb029400283d30a96153413285c50e064c22132c14900660444052800509160f4c24985ed0a96179c2a6864f0cfe1c0c2e58077034606fc132902710b2118c3c584ab076e11b2255c149014a001424581371aa1118e08880a5000a122c249855507e620bc2318469076e22d2231c11111dd0996052800507a614d40c7c51909c10526002920302220294002849318ce122c2aa83f318e6052463a83b7031e11a4417836518d231f43d78c7b036a495c0c487fa831f044405280050926319c2a5854d0c9e194463e826518f505260528005092611bc2459302825b0edc84d4111814a00142458493260602cca9b811118f204f46364111814a00142458137026a34aa059c0a5000a122c24985a0800b0294088854b0a9e00141ea84f9071501062a5855124c647f488f4035818a02ca002c005031e0624947911e800b02940888497000a31dc05281110246329401a8149187900d6002813318ed00160c780a50222285c4da86c300820ad42a5854f000a0fcc1c5849700f200d42d284cd094e04b46128c5f23aa5652096c041056a169426680790246129c0968133187212b48ea8c26825b565461440358222029450b89b5031e1b0c2a7854b000a0fcc24b812d071601d40208577056a17b42f981492712029c22c807f006a00cc091878b1942311c3cc936e806b152c6398c61188a10d478887990f3a20ec3c588090996134401a89a708ce12ac3709296825b01040528a170f1231d401984cc800b04440528a17136a063c2bb86c3000a010415a84630a7a1694096805d101204943c6849718e51e3650b8497086231d46308469086a19446228c67018a48d2096c041056a169402e8809103620cc096453d814a285c24b841f18ea31cc21a93891889118e08880a5142e26d40c785770d860014020803300ba202440d8833026604b420f84cd21e21e2436f84690c9e16643e6412d814a285c276854d187630e423484350c9e19446118c43185e14c406281c704fe04b413e84cb08c607bc04c8c2d04520e743c885ab0a7a30122d2c03500621e32020d28f10b100160528a17007e152c2d2878908c220bc404883b09a20104002849718e600cc091805d1942) (q (ReplayFast.packedGroup 6 0x260a35fc2cb02821cd448594230c2e017c99986730cee1afc0f089828d7f1cd40a089510f02075c19d863702820a14179936724521fbc35f86c90f9e432c50947358c261acc39a42cb8f0218dc0a082f10ff6242c30b82cb03ae1fcc4b442cb8f020bc431b8141007200f44c181e10442254412b82ca8f5f00ec1b28daf052a393a220c45512ad103631d85b320561b5c44f8bb725b6080438585810a721104206957a8e6b1d8c39a4781802605043fd892a8ba300f401f94428afb188c2ff8039007a00fc10e942504ae10b421484ed08b63bfca7c4315802623ec4794313802601a401c803d00da188c0f0827d044107f6182814986761e020a0c013062605044478fbd0292245c83b8958829313e40fe4141862607f42768141029201ac034803d00da01bca7c91970d5e24d425d90f48627050439e803b007e0c4c2e89359062a22843bf93c112790c560a089b90d9642540a443138282004c48f81fd09da052435394f9111e3ef483b895c83fb05040a4864f0e3a1cf4035806900da01bc0fe83f3090e0c543b588b90d7a173c0c7831320610c5601d803f103507f60a081fd13190c4e2d190f483fb01a403781490c9e050401f8039084e121445c86b7115605063d786b7029213cc284846f0282223c0fe8fbd06250506036864f00de1adc35e85cf0d4a00ec01c803d1d5e53e45b981430282243c4a14313938a44a44d741fd911e3ef4950814983fa276c0fe8013124e0c4c4e0814908de1af427689f7232e223c7de907712c90c4e0fe83150a1215f44d541fd90c2215418a801303fa2444479892302da004c47989110e3a00e401e8327062507f642a81fd120623dc18b88c3111e3ef447dd07711f107f60fe892f1fa6223c7de907712c107f618c8315013a230c4478fbd20ee225c3e38315039e182c0fe816d1261215618a860b10aa23ec47e891505f2483a48ac617122a0bc499981e1061624ca48ac8fd11f618dc42a83150c16460436086cb0d9a256c4b3803b007e4d6247ec6ad0d5e24ba47dc855062a182c00989110d5e2184491830b118641cc44789251f7a120c2a688fb209218d448c8bfb210a245247dc013007600fc36086cb12524d6448d485580263b6218ac013062a24dc47d8855122e24d447e833510c226443028013122e18dc01c803d239625cc0f082210616095c22a895890ab13e442a49398c762eda49bc315007600f401f89951296241c25d862313ee181449c89370d821b2c2dd8941a6b2270249cc013124e0cf44b249378d5e004c4938637239646044bf82f103c24cca3c0c1d70f010c5649b801310c20c5448889430c6e0c3c19a956511850c5643080130d5e0c5449c8923232205b444a87d9243e244a49cc6371fa6223c7de9568926f004c01e8927132a252c0e784bb06163f4c12c92ab13ed24be4308942920b1844482490fa23235da482c03d007e546247dc6150c2e23f2477c03f10a6227c4f948db850620ca468d095207653e245ac33304c23efc83f47bb807a00fc30d856c8f131b3417c94ac8b3b18a432a44778c2611da1d3cf4307f23702175c03d007e1e22009c0130ff60baa009c0130d6e1ebc4ae42eb80261adc2ce83a705d620ec45a89f70f76264430a805f0ed227323ddc7bb066600fc009803b26b226fc3dd84ef10ba223c7de8890916b1eec3668013007e00f494988530b622824199862f29321abc4a5483b807e28044298a18874f004c35b803d007e0e9c41d8a01233a242a41dc7bb116a41fc450877f2312250a1d3c7bb11a241fc3dd8013007a00fc450877f10ba20ec276858f0fd20e9a468c6030c521b3401e803f14024a4c1999160916b004c35b803f007a15b430e87af12010bae009803d007e0bac429856d0c3a241a41dc62920be413c83f459d8b3a205c009459d8b3a20ec27691970ff6279241dc03f002600ec40dc6b7094916762ce8013007e00ec9ac888f1f7a1eec4ad953d12ca416431789630dae16cc4ae88018d6e13643b4870a8f1b241c44f89048b3b55c43dd45778c2215a229ec6290bfe1a0a175c80112050b2e22a896885933ef41aa4177800624c2009c0130aee05dc41d86bd0ff628040b682cb013a01ac01c803d00da0b2429e8da682ef16743dd82eb0aee1a9416580130c1e07bc3608177007600fc8fd8721112a223c4208fbd0a1213cc24f846f09923f0c49c9129126d16763dd82eb0aee1a9434d80130ff61b04165860f03de1eec18c83270e42452c4478329268115de3d78176829300ec01f84d30945004e0bb859d0ff60bac16581770f761cf40098011002a005c036806f0aee44443b685cf0f1a14244d489ad029226c23c6c3f300d201bc2188481031e13cc237878d0afa26fc2d189c08f1b28042d18a188afb44a4450877f0f5e1a948ab45778d82242c2bb86a70a1223fc31a857d11ed154e27984ea85d705dc279803b007e0bac4fe86bd09490bae17587fb14390bae16586070aa605dc3dd86ad0f1a4444484846f138a1b2c28489af0c6a0bac4a6478d82ee11bc4e2878d05961eec00b806d00de16ec2e78509135e0ea41ef845f255e45f450742cb82ee00ec01c803f059623444cb42cb82ee0b2c46d89910b3b1af43d742cb82ee00ec01c803f11a21eec36082cb0992134c2ce887f111e278c4ca9111171223f44cd8fd3126916764c587bb1f7a) (ReplayFast.packedGroup 6 0xbe3fd80f7002601ac034806d00de0bf4166802f125a288c51082bf06160eb42c7816b140e0c54461890d111e185c2419367130a0d0c12b946322690eb607b8a21075a280c482844102d50eb63fd80f714460c2c35788c3112a21049d2896c868700e401e889c82d700f401f8576805f0bf4036806b059a0d0c01789df0a2e238a017c30b0d5e0afc23686051186225c44a911310820eb42c786e7279e156437586c502d60efc288802f115a1332288c5110a2e232a1d6c2bf08da00ec01c83ad1ba204cc72d43ad857e00ec01c803f075a39540998dc6875b0afc01d8039007a155c1d6446d88da218428b88d488db01ac034806d00de218487a444180da01bc43085ca86871fec009803d007e24ac1a18a010c2224142b48a130b1e433c2d0434385fa1fec50e82bf0d5601b403582cd002624ac1a1898326ce1fb442087fb22a6284c220858f274a25a2220c6db002600540368199222d0d0e3fd83430ec227921a1c7fb002624ac00a806d033225a442b8a1321ba0d0c47443ad9c7604cc6d34315802600f40f7825902da306c76d42fd807e00ec9ac86b710a603dc009806b00d2005400b806d00de0664161889f075a0bf418a896d1e12281a18ac06d0ff61d7436a805f1cd6185c2c7806d002600540cc803f10a6193c18a912711de433c4b0431580da004c00a819911f2433c3c642fd80da004c00a8199113e00fc42987fb01ee00f44968923122624943ae882b00be185c47942cb8266048c6cb423b8332509a0fcc7330c420c720bbc6b12385050632186db0a220ea48b640f781ee004c034806d02ee09f4165846d0f0218dc035806f066a07e412f823b03ae0504a1182f1245e0d9c17e89430f5e1d9487a42fd8f0208ec0eb83350c6e004c034806d02ee09f40a0942305e2432443587f3007a0b2c0fc825f01ee00fc2fe93f72af21d944ae414184760b3c3c081f904be0cd4009806900da05dc13e82cb08da18dc0a0873d007a00fc1a48edf1e6e0c54435844112060bf42d044418bfa155c9fb431584761e0431b8fbd26c60c5211dc78103f2097c009806900da05dc13e82cb0c6e00f411d942320c20bc4220856c847708ec3c081f904be18dc47b830908aa23e211dc30d03f21e0412f80f7002601a4036817704fa0b2c01e823b1dba3cd43b2856b02da24f22b5c2cb03f211b40a08943278a168211dc78103f2097c19a801300d201b40bb827d0596050401d80390ada08ec2b585a48adb1e040fc825f066a004c034806d02ee09f4165803b007224cc2b5c56b1c9e37042b68e1a8ad700ec01c872f1cda0b6c9f7423b83f21e0419a93c30f823ef4aac41f9802601a4036817704fa0b2c23687810c6e1c6401c803d007e27dc11d897f20c2252c4838307039e1824893816d182255e46d28ee11dba07e4397872d07ea0f742168994847705dc07b8781007600fc4a582f304761b2c4a042fd85ea53aa07bc56b01ee0bf407b856b002601a4036817704fa0b2c3c0803d20c2241ca53894a81ef15ac009806900da05dc13e82cb08da1e040a0803d01ee1a942d290611206529c4a146a58f0215ac07b82cb08da51cc4a1456b8f0215ac83b89668ad70b2c23689fd002601a4036817704fa1e0401e88a50f8e15ac4c0906112124f0c4a6456b8f0222847ea936712990bf636081770f0225fc4a582fd04750b2e1658177002601a401e806d0ad609f435f8ee48ad705040bb8a1904be1e02165c14102ee28643c0825f0d7e05040bb8a190f02004c034803b007a00fc03682cb04fa0cd472789510ad60a5c14a890b06ce0bac3fe8a01108a17f4abc859c8adb0b6c0958eaa8ad70b2c35f814102ee28643c086370e32004c0348039007e01b40f781cf0c0605b413c8a011e86370467c86b50ad61eec436899b07ea0b1a165c6bf028228741658141143a01ac0368951059a0afc79242cb828205dc50c87810ada28041658b228adb01a40bb801300da09e40a08a190f0200f401f861d0ada15a44a886a50b1e4edc4b4456b807a00fca37856b0bf64f5235fc1770e7a1dc440b876c85970cf44b4423b850a48a20bbc14105962544165846d128605dc186878102ee08ec360909f114a18240e782590f8e07bc0098c1b007607ec35f81331c8d1afe01d813302763934727423b859625340a08781066a05dc0e7863704b21afc84f88a50f9e08ec3c281ef0026306c01d80390ec6393c0998dc08f0b060c50e889f142606344b446bf82821b344b486c90d9a05dc0f780130c261afc3b192c112c51afe4a682cb82ee07bc0098c1b0f02096419a81cf0c6e050438c803d060e529c16586c90d7e11b4309879d13fa283c304878502da153431d81f913023b7476f83dd05b217e23cec61308da07bc0098c1b007a1d8c9608ee502da27ca35fc64f143a284c41d889f2786060c3e087cb22290b2e3c08177294e0c1c0f780131836193c0a08883213e22943e393c3059620ec50e42cb88da27f43b187ae82ef1e040a082cb0d7e206c30981770f3a508c999825703c2260449986c1066a0afc84f88a90f060c241b3479d859605043c086bf103600ec01f88f712121b0484f88a310823f0c26488b282ef1e0435f817711ee242414286c105fa48a20bbc2cb28461afc3ce817712991e7612b87810d7e1e749ce481b92162874a11861704ae4ccc0f089512b1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47485a4313a5422124423430b89aa089a17ec051009a135436c84c685d71a5c26342cd88ae113c2fc4163897246aa07ac10101ea03ec26180dc802f185449c889f0a9a40ac96d801702c6406c3314299888602fc05d848508fe02443208f3284f300449cb400f808e003c0c8425b8c8a199c24f423b80ea01cc2e642378ae6209c21b42278d6e12820e4c3bd078a3e820cdc62b108a20a422f918a831f0f7c3158436828308cc1188f1481ef3864708822f1c3d023e2778c1280df0a0c15c817680db399c0998dde80d70d94a674069811e052c090405f88be2eb201fc01100fa439c0e4870c807b00440668fed21ce1c3201dc6110b7243e201cc011009a442a017c2a92679005e30a863b08e600562da8678802714541d440118ff6004c00a806d005e03dc00880170b1e00e450c899b0ba228042c8823b142500e600b858f002200f401f803900764a4c4c8403b802200e401789950026245c4c6825f002e01a4036827d01ee00f401f85a32af21d7c4cb4039802e163c009806900da00bc13e80f7007a00fc2e8805f0072241c479890304be168cabc89090ebe240201cc0170b1e1744009806900da00bc13e80f7007a00fc01c8927124630442d1957912521d7c48f4039802e163c2e88141007618b43578039007e3ca49da845b084e13fc4e6403b80be005c2c785d1002601a4036802f04fa05043fd803d13ee30441938226802f00bc0088141007a005c01d899500be241c89384bb13ed00ee00b801102821fec01e803b1336017c48591270976280202fc01300d201b4017827d0ff60c4c1a1403b9dce462200bc013005e004417e81410ff624ac4938919122e1abc31592d511e60c4c190857c8023005c17e80130022246401789ab0c5a1fec4d8860b01ee050401e803f2312097c44b88450caa163c4d1875f135e4f4c94989a8802f00bc0098069007200fc0368017007609f41d3403b85fa004401789ab002e268c009891900d201bc1f9848101ee01b412d865111fe063c02f82cc802f0bf4008802f1356004c48c825f00d200bc009806d04fa0bf4017806900de0fcc2408f4880230044009802f124e18ac0a087fb12561abc22f80171e5223ca00bc013005e0044493845f0c561fec495860b07be01a403782fd07e6120407b8141002a00f4036801704f2225c4148845086e194c1c6858f046e51d40cd89250ae23b5a00bc02f01ee050401d803d007e01b40378ef91ce20a547b18299002e01ac86e82cd8b920bac2e6406b80d601b4938401781ee004c01f82fd002a01b47d1823b0026005400b803f00da01bc0cd83ab124a3c642b88f9e853300fc3a78fa484f3182c35787210e3e0ffc19b4237802600f401f858f0aae511a008c069005e004c036823704f218e403782fd07e612040a0803b007a00fc1668011062a0c2c0e7825919e63d047258ee319de0a5ca0a889705310c2e11b802f0ff6241c185890a859b03dc017845f05990a6601e806900de00bc17e83f309023b8c0a0803b1c960a6407b87fb08020ffc39387cc862b004c01d8039002a00f46c28dab1b7a0a541188b3c802301a4017801300da08dc13c863907be01bc17e83f30902004405e81410ff600ec01c803d007e388c6b88e091bfa0c5470b843b080207d414b8299104a470448542cd8a16276a11bc237005e237c28689da846f01a4037802f05fa0fcc24080f70022004c05e87fb002a00f4036845f06160b3465e8cbf1c1223a411b8ef5068a3b5c13e82311dc508de3008233046e423ca6b886a859b00bc166801300d200ec036827d04be392a166c141005e004c034806d052a0b3413e825f1e3d0b361d6802f0ff6004c035806900da09f4166825f05d63d2450087050aae3d1a1d6c02f002601a401f806d04fa097c7a0430b88be1804034806f005e0bf41f98481028200ec01e803f0e2e1abc18587210e3e0cdc1ff8ef9052e39c219bc03b007200f46c282971b550c5601c803f1c460ffc6b8430b88be180431c83df00d201bc01782fd07e6120407b8011002602f400a806d112e223c41488450cae194c2c7830b087231541c694d728ea08ac0cd8e0e8617117c3008013002a01b4116823129ae066466b40f781ee27b407b802f14360504185889510821fec07b8a230d5e13cc07b803b007e1fa4237849f1442271c26488b10d8a1b92185c0f7005e286c3fd8a232312050217ec51f01ee22ba0b5c3372395050649e88bd01ee145c4a9405f8026005400b806f028100be0b587fb005e254438b8013122203dc4a9803f05fa2534429875d0b66250c02f89470d5a185430b86690c6624d447b81cf04b20c3c427889307ea3d0a17ec02f0ff6254417e8605125d0bf6017830b12661fec4a882f90d4e0bf418a936486870c84a11430b8ff600bc4a886a705fa0c2c18ac89510820c52185c02f0ff625448c888f70c2e078499982f1118624ba0b5c0f7005e254c31e87fb12a200e401e816b12861ab418588810efe230c8c882f105f223dc99f94251266185c80a430b8ff600bc4a8830b129a05ac4a186ad05fa0c569d2893086171fec01782fd0026244407b89530eba017c30b8c1b11ee09647a742fd81ee00bc4a9801312221fec01e803f0b1e05ac4a182fd129a1d7402f8617183623dc12c957885fb00bc2c7816b128603dc4a98013002a01b42c9823b128d) (ReplayFast.packedGroup 6 0x4dc6b9496f8ca24fba0bfc17f14ca0cbc53c43838d7a0e0c016496d8d7a49d24b5cedd1e3a0a54723496984c22bb415e8ae492cf3a3c7a882ad1e0925162f4944a92831aec252437386e600b214bc7030b610a4614882971cc20a547784293928a2502148c29705260a4471f49658bfe4b444b0c6af1d5d0a5e7748e57052e3d4a3a5c1c127b609da2bbc033006e00c46c0453f8a7e15da12ac375000a240c10581c1018a4bbc0bc827722f60794325924d0e9609524a3c961128e3e5c1ae8f469237012448d49639f1e13aa4b0d47b129925761ae83651ebd256e1ed85cf21e601dc4aa49598b8e25624a3d47b128d06ae0d1819f0355256612990bf09c120ee41d929b0949255e2cf80e6929b25345638599158525561e690ae83930edc0e449538d3216824a8c9511eb63a5c1558f1292a3254474882a71d11254615482ad1e1525362d1955c8ba31a6c25240e181c217424a5c54f225d252612f8a4308be290249bc9371ea60d8c78f49478c9e2adca6480e7088628ba49ac0451269115e0738aab0d8a039c22b8ab6928b0d941ae8e52928739141b08e46928339241ad8e448acf0dd40028215043608242b3929b0bf124f616b86a2926f0d841b28f2c86e30dc41d4436f873e0dbc8f549358092011c74348e391c62f0a499c04f037601f2493c92701cd24c61de837a91d3012c474492f809e01f2496ca2f157e29fc55b8b1314d924ae78f835b1e7124a6791835b1e79249e2cc8bf6924b06c487845b187b613821eac3d506de0e7c2d883aa9247230c3569216923f095c1b18ed291b3193c46c8b32879301441e4807c83eb07d4449491b8086381248cd179094921ee022887a91eb098412f88f4922f42ac5f883d7094503e638884df09aa03e248ac61d0d6a3f82489c03722d124463a7876e8f57179c2f98428829f053c8da4145828a46d20d5c7ab035606d40d38f0c83571eac77e81ab1e451eae0d481b703663c0a1d2c15d204507fe25681ff0f560e92487c24303760662438c09d14691b86370813910e11b8689b86e0801308c400443ff824a048c6c543fd87fe0ff46fb83f71bcd0ff61fc83fd1f4d0ffe7d28df107fe3eba45ac2bd116924361bf802c9217053485046cf8606074c30686cf05a124263008845103e100ca8986528acb1d742b2443d873a21f4a42843c807b1b5c01e490787c64132482c1dd0a9618742fc470194ea297c543862121b24b24162832b056e039c3ad8b8915b60d2c2dd86cd0c5252dc094882a82c31bdc38081610d45240e0e0820b04fd24060af81788f630f0c3d848ff8d36127222cc5f30bda116220fc41f247123f606583d1273109e6063804b021209e218ac28505e61abc18a48fba55e19443e648f99c6604cc6ce48f780f203a441d48f389f6221486c48ef804e03a246fc28511bd1ace359850109b21272474c0c500f9238e2c88bc491bf0a0c5c341bf809e06fc03e48618c5218dc57042b3856604d443048d99676117c59a47db88be2bfa1a1c4ad068505de0bb87db1f9123565da805f80be2eaa465ceab1d92194476848bd867652545dd433ba9460cec19c8b28855f1b3415745398a72549245cc55707824822459c30908a9224e4498a3091631abc17f9554915f1b04aa042b38566397a456c3ef07e200b2455c6bb09390b560eb833b05a9227617b87ea91271434582488d9f7222162f484ea91070a1417982d0910316448e74861827235fa42bc199037a06fc386430f861e074c81a48558daa446c86e92410e19213e03c919e9093183c823483b92921282415c32f20923f5c8f0482789aa134c073479983ba49e2267c6130c7a1d6433c4413a6e6104a1a1d511099d029617f83428017187487c4009834e002c3cc80af000e0024052456b8d3e15ac80386f3228d209617b913e807b1acc2d9902b25b65134841870b07ae042401e481b83a618a413094c127b9205e31d86130bf11ff630787c7103e02747f442a18d5e0a822b8cde91b6e15c46fa475f8d6e13643af86d50e1d1fee044812085f30be4197904911423f543bf87230d1622323f8c32d28511fa63b290fa8fa70f7c300845f08091f3643e905d225116fe300845f25450cf619e85be8f97184c3b190d88f77184c96447af93a6143446c40b1a35e02c23cec19f034201ec01583aa802300444f5478d80223022211c01108451596008856487d300441f44785802254023c0c0111fcd1d8600891008e4f004487346eb80223fb235fc01125f116f600885bc8d4b00447dd468f80222212316c01121bd0f9e00883e68c13004483143e380220f8a2e8c01120b517260089012805b0044016407d802201f22dfc18d0af916d67968f2b086a38522d2c63d28d516863e980048b0f1ab47fc457d8b2a41748fc457784a64da22b9c01107ae434a096c049025915b62fe943083e717640f9456b8d7a44322b4c6c716cd063e22f818e8a2f181485e417f866605fa288c3390fe111fe2f7858687eb1aa41fa40b3876a02ca223c30f1c8106960d2844688e70414083871287770c04a2740e587760392237c0971de5059e0f2816688db1c5c91944578d5216fa221c6ab0d1d110635591cc88730d94a2444018d824a621fac6c1278d0eb635493cc874f013c9a243458c0251021a1c77f1faa0a1494685d905a10cde81e9104862b1b2ca81411d8022)) (q (ReplayFast.packedGroup 6 0x174416581251af1040e08183e30c9e15543ad85050c3e094c913924a8aab0f8c4c641038a6a040a29fc53f1b0a049471a453f824604cc6cf441192e237fa081c64f07c61dd427d89410c9e0f8c3ba86bb0b42094c3a68749003a0c7439684a5249a0b742fc810301261552081c01d063a1d2432783e30eea1aec2d0874f0e9a1294926828905ba45e44ac810324da09448b64103803a0c7432783e30eea1aec2d089590e921d3c03d853f07a645e492684e128ea0b7c8bd8103208a251a1f1c64f0d6e136426e86ef0c5a0f8c249848f082249844c3842d8bce17cc21244118c5a0f8c249848f0822179c2f9842c87c718b43ab86ef0d6e00743a7874d12360c9c1f1858b00c224dc27c84218b42129421086c2926f022497484f9121b168448c924706e50f8e00e862d0eae0c9c49b437387c624341b9493789f2250248dd0a10c59245e24784ea8c5b007431693ff09b2193c23e87570e0e0c9c2918915881624da3cccf83027237b23c9c1391b7d1c0616d83228c5b18b426f900f0d6e18b400e86ef0eae0c9c99a8986847308e4780462d8eae007431684e5064e2502316c757003a14ee19386e081c31a84070440b9522117c54f40098556002212ac3d70433147c9304213808a246a108d3730e01081e1ae8f5c82df084489d408d90e638dc0928d86803b007429d816f0c9e18b400e853b02de193c3cc8255003a14ec0b78253014e02340f1864f0e9a17e4310877482df007427c874d0e9e102c3ab87070c9e0074246848f0a76095448b85230a3e138c0b793890e0e081c2fc8219042601543c94207840e080c0ee8793926e296455f8949062e25aa205c757003a095410d82090e9e1d3420586a109ca268a205c4e30bf1095612a840a8c5b14143ba4255803a14ec12a864f157917461658e2c84ab0954205445985ee0c44544425584aa1c0ca3a87570c8645cc22c854d0c46406c80a832088b3007412a8703091624543ab853b17aa0bc432186db09da148c28f8abf0e4a225c54f819b1521102e205801c80f701ec9354255803a0954205c48f09ca1b8212ac51f04a90a4eaca8c25024630a212ac01d0a761cbc3278775003a14ec39785230e9e122c27687030e0e245452c8abf0d5e2a7c12a862b12ba414a12acab90b222ada111c13b0252366a10ec94306ca0d8c7284205827236820a0c14101ed04260848b3909c1007628f801c8383480c22c405f9b0a04ec73a401d8e9a070402f86ef003a152c3818915249a124c803875709ba1adc10e82231282081427492368447159c19082df12e508763a781c100be1c0c00e891509b2193c803847d09261c1c14941c180be193c381801d122a124c0058255041a25020afc25f065a0bdc793401d8e9a070402f875709be1bbc26e84d90c9e00740af84930445057e26c864f08fa13744a9815f043a102c8268320843b254c2e84217826604dc6f4401d8382017c37786b7003a085c249821d0822179c2f98425260e4a0a208c6ef0523137c9be4217803a1d340e0805f0eae1bbc38384dd09b21c0c35b895312822644291929d09d6491c3fd901504320a444c140a18142028c2b0420592de260a00ec74f00be1d5c26f86ef08221d3402f86ef09ba1c0c35b8953134e017c26e89530e9a07043ab86ef132249343c98205042e17e400e862c8f2725144bd838b0a464f943c9499180be254c37785d0844711f49308623085a17cc9be421d9322261a0afd25908fa4984311821d0446057c0be429194b22afc14883170ca225aa4d3c5810ba125ce9f7865112e50a4e495829306ba04dc7ca41c180be1d5c37787070d6e1d3c0e089a702de261a4d3c4df08234df435083a7a01e268a0e0c74d0e9e193c02f87570dde1adc4a983a7082207042e89245249910463a6894112a6080c10993730bf24d2c20884a4874f254c26e8211040217e41d3862d0ba31744734462da49a4a6c316832093470ba4190499fa53a174202fc64f00be14d44ced5290ee9266e35e854b130d2666850950909d5265e10182130bf126565f0845f178526462f385f50445263e4c78ddd027a37d24c7c13902763e224c2ce6102463aea4c1c983026a04f473c49839f1204dc7324941928204e409a813d1b0d2506a0b8137027635f241dc5a30b322f3a02fc64f0a6a1d2402f8495020e03a4810879981321dd202fc53504a61d344a9805f043608249b985f90e030f94053405f8c9e14d43a68749131a1aec41d917309c2246403b947522e2163402f8941247a1e6202fc83b0e921d344c686bb22e624642c6864f22e214d4270810912a654ac31086c3131e094c913874f0416260c12184bb28f61c04736805f0b3e3ac202fc05f065629b241dc7490e9a254c4c686bb2a561884361853504a6193c913874f24da20ec8a08ff7200e0f4c27081090a46258c8e3898527dd20ee3a4874d12a6263435d952b0c421b0c29a883b12820f4c92684e100ee49144a284ea90771d243a68953131a1aeca9586210d8608042fc90a110751b0e92380970d85263e35d89530e92040c940498d8a6a54723ccc61d0f3208821d7c3cd075d262e9268426930f041c8a4498592920d947584983a3be49542704981856e2e3a494c95d1251160610494070acd0dc6a13947506e216024bfc36506ba3d6a4bdc623085525ce4398e79026e04ec6c449718266) (ReplayFast.packedGroup 6 0x91e1238fea90ab17fc77f87ac8c4f18a43138ad090773c1c11782331c250e8e1b583b50745205e0b288568f6753946e9424984920b321a8c2d906a11e7606980f08a4f304c5dc8b750a4e30122d3c69b0b4d1e663028922807b184c01e478b81be250a3c2c54d102d1d560e181788a531ae429446318d5e1eca11bc631046d1c063578c0e8dfb2fac22f8bcc8db704a40928c3e8c930cfc126428d83be0a32321c14d00d701ac4658f3e8ba315fc3ce45cd846236ca2d3c6a1130d105e35e9286842f085c20b42e390760b8a2afc55f1d8d09a62f285eb0499099e134826700f90f8e2d385cd07c6049c71b45cd826a169e2d383e31cc5169e1f181231d7916862ff94a08adf16843cc455f9d5219447664491a2be250222bc8ad09d510964e781568843428423e44179b0604ec73943ff809e05941b9405f80be04cc09b8dec87074a2432b431fa14e37dc0928ece85c74cb45e94161826e058212ac327092908661ff86491c7107e604f86bb06410716014838a813f07e4190403f827204d46c5401d87ae109a009c01325c2027a009c09f09ca193c00e809f007e09540e28953063e15bc86e86430db6004c10c82e2864b24042fc42e381120b8c7fa42198c4611ba009c3db0052491c35e895b0026086218fc03f013e071491c82e38a16094a12ac09f09ca142c0e2864f04aa0b8c1f2803f12a6094c0e2809f064a1d443a9831f0b16188c212849108410c9601f82e3200e007429184c90f160dd422b42e3807e027c1299239038905d64b68175070508661ed90f2838b027c272801d085100fe285803e82c304f4733403f8c9e00fc1eb82190daa1adc04f803f07ae193c48f81c50a3e1d4c24284e500c2129420b878502c1071632792ac82c3139428f8953094a11f420b86c2807f027c272809f0daa058437e83250a46254c92387fb0daa027c4a985d1007e027c192852302c21bf436a801d0eaa147c2f69285248e1fec272808924e60a247fa8061121900fe04f84e50daa058437e809f12a6491c00e83250a46193c01f8e6905c61fea01fc4df0dfa1c241ed86d50eaa13942f6864b007e4a142529247128641440e2885488534294a454325864a027c00e855f07ca4bb42148701124d157e19287530a46058437e86d5013e13942528953248e493423782e30abe508495943258a46058437e87090daa027c00e87550b9a17942f6864b250a491c00e809f26fe1394252851f21ba0c94205942102424acc01193df12a229b21b7c28900590c9627484e527ca250218fd3c90b15058604f84e50daa1adc192809f063e254c0b08753126e10820b0c6d50d6e027c4a99247003a1c3426f8325200e36c4976831f0112148c32787550f1639a42f285f10c960dbc0b0803f1286087c2d38373051224b22d3c8f50b4d250e04482df02410c9604f84e5064924de36a85d185c639a2192c6d5013e254c00e831f1cd248e40398e9e863f007404f86d5064a17341f292ed0ba210a417184e5063e2502192c09f064a249e2728940864b007436a86b71b62247c3a98523013e0b6c272942109d2254c25286a30d860e2c30c861d0649247e04f84e51282007436a809f09ca1d542f68e690bca54cc16f8320923701cc16145cd8eaa139492d456f87b617340e2856e8f271e4c73d81291c71245609181351d81232e1ad8f2490ab158c42a409fa142027a439cd67025232aa046c873011a04a409d8d748f27048c09b8ece81c3012c93f808701c110a6311897b091610a23c5d3fd0f161d52324c1331b45169e7a6813d1e690a4617b8309061a2b9a01fc0c92066019401f409f8522148c04f848f0a5a193c4a3801d0f25027e285809e848b09147f54495923e3b4c1b08f24813f027c148825309d642d42f485ef28060812148c6b7003a193c24a87090c92169c26f84dd0daa24dc04f82910dc119262918495013e147c26c864f08fa1c2448a44e19f16049c7674495803a1b5435b84df09ba027c24a893709c2123c37044e189be007436a894509c116c6064803e89c31adc26e84eb094a17a47b3929c892b136432792ad09b2007424a848f1291125600e84d90c9e4ab4465409f8a16250c495891b0a46192408384e122e625542d88253091e1254249864f128e00744ac81ef20020ff44b189271c563b446fc8fb11f5a10d404f496f824a04a46f6496b892a261a4a1c50b123600743278649128e041c2d8848f1197250c09488ca92bb019c03184e09237246c324852d0c9e251c00e89498a461e4e28f8792928f0f5c299884f09c1246e2858649003a094c27583f1014e246a324c649091e192408386d5128b42d49be49439f5e3d343288fb4926f0324983803e9257083c9ff491ba14a02323d5d10718e9192628f801d09b2148c32486d50f5641b447983208f571eac327847d081635723d5c6d51cd20b5c1a34649803a136436a87550c92193c23e8793881608e673b81231d9105060918e4e81ef050407b82391e751d6e72781231d5518b694081568ba31744246848b0f561a8a2e8c95313150f8e09b813d025238c2111c223027a1e4a111cf31027636ea00ec51f0039040e4bf892a803b14d41f18103003a094c055858b2141081610282231bb6049475e4205824e04f410245a1827a04ec6ec4103820612542478107201e1d242aad0b5130d0c969f283248597))) (q (q (ReplayFast.packedGroup 6 0x1b2c4ea86831146228434488350efe12cc13280eb285e429a16ac62923b909b613689ff178d09b64b087ad04cf13bc5b142658dfe1c920bac1751675079618d888883af0cbc4be874482eb2cfc5068b36813f05d408b89f1013e052c2728521023611dc5f58bbb18260c140eb8b0f064607948f8849306fe45e424889410f024fb44d694bb0b690796047897124e6376a0ebc17502362eec04f84e508ee304c182852117d6052c0a6810b21ca2d040eb943f065a18e43f790d11136079495388c317fd0796609808f179a1a442364175813e1f2c08d94930236148404f86b709ba137c0a5814d099209945dc8baf12ee2eb4365863502ea2be43068ad322521a0c59788a30d121ab4320826d0496438c41a84b117624e4402a906b03ca0e344f5819c82eb046c5d786cb12ee046408a84e5013e052c0a690e5165e427c450877f11862ec42dc8853092605d2132c4e90a42027c08587eb065e2fcc4f48be923f21afc4508fd505aa466ca6d8b3e82bf0e242de409f8216148408d809f17de30344aa8bb50d9653d482482f711423f54a1d8b98813f027c08d852109ca13740a5814d02be25dc5d78bbb175a1afc89488a5108a099412b894f1412423c37c8baa84cb2ebc5d69129114a433435b826704ca2cba133c6b700aa092c86c81830e061bbc2ca8987141e2a0a132c25f066a3cec79f81370dde261c724415f813e148427284dd029a057c4a78a090df2099437e92e100bd099619792e11cd9057e272809f05ee046408a852102960534085826502be26f419786bf1fc6556459b88a100aa3f5486c82d30dde45fa132c265022e1adc02a824b21b21c1c3778e6912d624641ff847d0dfa040a132c1171682525c12f8f3f1e761bbc09b896b1c91057e36585210296053408589d51fc622847ea815f00aa092c86c804f0dde1afc7348281065e0b4a0afd43b1651027e08d810b013e30344aa8bb5218a302a04fc11b0a42139426e84df0296053404f825702be2ebc5dd8bb9175a53d4365953d292617fc4528683108a1ab4847859d17624a945d5415f8ee2042c0af8c1313d2524c2f18fe304ce2cfa0afc77102160c142f1815f129e1dc444e89f117d6099c13245e3a2be0c8c219cddf02763e2a132c62b060a17fc38d8a0d292e075ca1f8d3d1c423e6486884330bc5027e3b8811b0a4213940a6809f175e2eec5dc94f50d96524c705806b0bfe13bc384868317561ab48038bb0813f1484085809f17e6304ca7a86cb10562dd204fc52109ca052c0a6810b060a027c0afc7eb17e9027e35b8771013e2834125804f0d7e01ac37b81bd1cd209948048160813f046c04f815e941f24648be4a0d96822cd4a738b1e941354dc06492cd247123e647c8125024635fa503c6ef0de655ea4e5c5430d5a419c5a0421184220232482c6f32a1514e6340950b23520fb411089cb0a7105860b089051f15281694285c32489205e35b84df113e1b5c40b924e9407274c2c3916b16d9280676089150252399c2478f8a93e7412c96e86cb1721262e5f78c0d17322cec5f2833d18010a5e4c5829713e527fe9e08b7093fb17a42f7867883eb07d4793488d89f622324e4c9c9180d275e10884ea84cb092c0b28265205240fa132c16504ca0c8a4d2d4f50b05257e4eb89bd12be27c44d2833d124108462f485ef042127ee15f82b714e9246e934884f1236121a4fbc54b0d7a491a4fac6990d3a1c420facf731dde07d46ea49f38bd217bc33e49eda2f2406c9aa47398c261ce24f5c76f12721dc24f3d07b044e1dba37fc5ff23751bd637f86f50d450d8e2f585f10cf90d861b18ea706c23a921b1c36328d1279633b877091733a6c75b88b91d7d278e15480ee93bf468401649db97d22e7459f833d18092756a7a873e8fb72bf43ed8b0893a71814a3f49d197562f340018b8a939b1b145fa49cb80e605f2047c08f1799271e7d98e99095a3eaa4e2d0a1298d270609c813d1bed24160b081351cf51be630f924a8c9b193448246ed8df21bb435149bf819648e223fc6d708fd15c601885710f5d1b9e36090c70dcd25fe4bf8ad893731b2c3668b90936b184c7dc430f8bfe18a418749b38dfa30324d8c6b7093926be306830e935b0794aa849ab89de2bf24d4c52117d1269e4618bb109de451c5d549a38c16160a4c8d2812649256e03c9516917306c445c41df83be256a4c6c76f1f15250e4a18bb88cd7197c33543ed8c2e0fb24c5c5e9130717bc33f497faad62a224bdcbbb05622e7a4b9d3a9204a53fc7f9441d883a19fa213cbff1762000c5ca4299a4620a6421349439286304a4b8cbcd013a2c3a2e6cc0d176a000c5cc4233800629b2117c5cd045e08cc6b645cd8b9a35ba4b1c63b07a6558a4adc42b0cbe17e23c3c5ed0bce1e1c33c4299818e0a624acd48916e925565da832f181919ae33585f892a30e7c9679026840f10e4103945e8d9f1d0c4508fd50efe25444aa80a50d9e2ba24aacb7505f62c324a8d4fb177125265dc879917610f4e1ed83d70d0100761e9801c928f00141e083b51aa5251615e82bf16a5250e0018b9c927b1394149493793a232aa137c92d064d09b6136826f00f924b6138827300f9248e3668333123f182c8c0490d961e44ac5cf49019f7a421a293c527167d23d601194e89197329c09d8c288f7f1efc4fa48ad927a0c8242bc2bf14b1) (ReplayFast.packedGroup 6 0x52a445e8207020613c4421881908ca04dc6fd41df8c2648e4a928e6d117a19040ee93b9047a08842b1929c82f7046c0a5c09f02961dbc1908119a5c2058200ec953283e00744f68617022a04641f281df06e5052e04f8253091e052c0bd92190b160c8c036417b89f2027c4ae86bf09ce02849dc810b01ce05ec6098bbb179a2d04305955282f7027c4ae86bf09ce02849dc82532472052c24784b10692410a0a5c09f0edd047630894d510b2196419240a18142027c129811d029605ec338877325da02ac18f417b89f602820a5c11b023b047404f80a10ee623ca08ec0a1013e094c03d852109f6489c3b990d925da05340a5862104aa09fc79f805528f9028604f80e712ba094c3b580a102361484850922701f213b42478239299626cc35386ff0d821c7c4478fbd13a903e608e80f88143027c3b580e704a61484913949302f607f4a49809f04a6046427480a104aa1584249832102c1095691c842909260ff45e6832f175505ee272848f09f208e4a6586ff134a26ca050c4e9029a3dec0bd8323026e04ec7378de30926028491c41fd863e21cc4eb417b9ace3e6c0a680f993ae0c7a04fc52301f205ec04f81fd09f611dc60685212142271421086fd12e225bc6cf41fd82f6027c31084fb065a54ca0bdc0f9022e027c0bd81fd04aa023426e84df0a424284275937d0bd217bc503425584aa05ec04f89c484ab07f40bd80f9022e27c404f8255011a137426f892d065a13ac482937c84ab13740fe84df01f227c4496817b013e185c26e852121420cb42759301130507f607c8c0d02f6304c04f877116ee52d43c989610d5e2e7c0718895056e0a0c8f341c99d8e04946f6417b813e123c0e4853b01f2304c0e48b0f0632122c27684df013e05ec4298bff0a86161c44b81fd177642849b58c13161e183438b8bcd015214840108beb25ca0f7c0ab8fdd067e2d020fecbff0b0e223c241890c82f7072404d80f918262c3c18c809f02f5072624584ed09ba137c07c8c1313e207240f08b9f16ee52d414186af056e07f404d825510a6185c4968bff0442161c0b49591112909566098c0d0bfe04cc38041fd81f2045c0e48b9f013e2ddc15b828317ea52d424584ed182607f4429861717fe18142c38897112a207c86687d90a4242842718beb179a40541ef84090c760a7443e8c0683fb027ca5a817ba14205ea0e4c48f091603e46098117013e2eec0fe90a1179a14842718beb04aa214c0e44255981a148421086fd0a7d07f607c8c1317760c142458117013e026c8508bcd02f61484271885317d607269dc89cb17fd05ee07c8c13181a17fc2768bcd0a422fac37e83df080e207c44b826481f30b5c07c809f04e103e607c81c9013e05ec4e2831e82f71adc37789c50aaa023207cc1c905ae027c07c90a1091e14ec95c93ff0d021c2412a40f9891e07240fe82d7013e14ec85085210dde1c0c383848b10a6123c27686b70c9e1b7c95c80ab27fe4dac054807306c60094011802128c24e3c0bd80f913720ca419f8e3d04261d0c45288a10f8e1dfca4e8327140622e45fe8b3f27962c320e4c1c90d6e137416b8617013e1484850826f216a13ac2f7957b0de616e49428987133d09be04f90a10a42072435b84dd09be07f40f082d7091e122c429826f24ee516c17686e1102e257c34f93010b62558434085c302f909be16b848b10a607f424784e3013e428429081c90d6e137426f81e1137252d430b840d05960a4c80a908b0c4a257c1378221140a13b430b86810a72116c0f583292092229445088290efe280c5f98be9180a3edc5e542cb92564c049c4867f0d0217b437984b2839307f404f89b9296a0b5c30b852121420cb427684e30916214c0e4945b23e6390ca779015114218ec3bf8a0313b62fca0e4c32d0916123c85086ef0e061c1c35b84dd09be078430b81ef0c9e159c2bb8293202a39a4335908b115a4a04330863b0a7e06ac47c82cb075e41040e48935066a1f522b3c92b26024e2491285ed096722b431644b1a92e528a248ce6702463b0219dc6cb0d922fb20fec2d7013e07f4138c76311e507f604f81fd04e22714191820484e309c4196c4eb0bde42d435b84dd09be1c0c377937d011a0f8c2c084a483fb027c85084dd0a420b5c276848b091e214c0fe921906462804370870327124c0405593ff01520d8c039802500464e3c49c832d0c8247ba196d49f0676149c3a288a113a61e920fec09f03fa09c6a498321140107f6290809f21420b5c2458853091e138c35b84dd09be1c0c37784912a4a0cb4138826b125a43d44f4892112ee18140fe432da44a190419644918c2e09cc1968641277219f40658292865b12441a4832c89234e2498092250bda26421b0c08d0e5e1b8210ec21d02460d82236cbc128ce2cda1bfcb9104be22ca196c8bd11f10b5e35b84dd013e428416b88f3111a13ec38186ef216a13ac4b585ef011a12942b389c485af027c29084212142137426f8771065a52d429094f506521d14450877f114a21143b890a114020c8419f82d702ea493c4c5837f07ff2fa45d98bca86ff4284136432d86fe0ffc19682f123e652721ffd4cb1f320ccc5ce432da9ea13241968bef17be2f0422f84ef1f320d7442a437f89920ffc1bf949306590dfe5dc94cb06fd0ffe5f78bdf17822ebc22f837f865e3e62196c6ff29ea)) (q (ReplayFast.packedGroup 6 0x38c45288a1000a20a47ea80b7001e27744ec8bef16e230045f28b991042220c1ce857d0f9a22cc2f08437030e0f143ea400f937241244508fd5114a43342908229022a003c4db89bb17222dac5f68bdf0fe646b4459886503b60764086826307260e62007c9b9209222847ea88a30fc21f6445290cd114e003ca4087cd0aea219405089a10316061c1ca839b0fe646b40ed810d1f9d003e3d78b6f172e01ec5f18285110622cc15b8b0b021e04342f081d904c60a7c0078689072e1e3a08ac9b9209222847ea88a50f8e0eec45187d9003a04544dd8b9116d62fb414387f3056e07642cd829a822b412445288290a4208a408a859102962d945b6839d228e063c5b1414b8b1e41244508fd509f6148441588830216073444690a109d60c742f7814b208a3fcc105824d02aa54320a5c59111c626545e48be0822b41244508fd5114a1f1c1dd88a30fc21f645b78b97050a0adc5858791053502de36b86471cd2408497b858c815b25d44dc82d5069241244508fd5015a2cec59491ad0216148427d90a1084204a446c8f94815b44fc4348b54813f524c04f8b8717762ebc3658bb9016e2d744ba8321056e02b416287e4815b1abc0568bb100764a9c0b48bab243e1f749e040ad9186149444a8a830fc2504444f409f813e2fcc05b81150c82250c07386b7173a0a1c609833917e61b2c00e9493029614449158c0521ae40e431794eb161a09ac2908be9087a15f405681832a1904565ce828718261b2c59f94932451027e0bd8329013e0c1405b8b9f050e25ec0738115111e120c16882d30bb22ddc0cdc2b70c6105ee04f816b013e2e7c18280b7022a225c4478483227e2d04320817b0c2200ec42992a702d20dd40478bcd0ffa2c3c13583210fed05ee5cf8115111e120c89f8b41173e2ffc356832128aa4eec587414b927216cc36b87111296148493483a8822b230c5ff92a7011e475c5e6409f82960cec08a8329060a02dc04f80e700061a9c5cb890b0c5e247c4e8409f86760ca4182809e829704541948305016e00744dc814b01ce000c353890b13a2182c8c086352979052e4dc8329060a1adc44f85b30dae060c38882b503360a1c7aa82ae822b02dc08a89b9060a25d40a5809f813e5554a479378822b045405b801d02f6039c001819b97220c545aa417b8a9a190444f85b30dae1adc0ca8711058625d41908071020a0acc0f489e1254e4eea0a5c0e70d4e0c149bc814b050a182c3028b6322ee2db204fc6af013e2dbc953862f04ce0be20a5d37923020a143178b6e822b0c144dc88bd022a0a141438b54822b48a49bc86af164102de05b8115182630345dd8329173e2ddc14385ff060a1abc15b863122e9045605b8329022a2ed45d78bb90c521b2c0a59048822b524c05b817b18160454602832917e61b2c82588a11faa2e7486085e1135218a447d88b316e904560bd81151286039a08ac0b7065205ec6058bf30d96412c4508fd5114a1f1c36b819b173a0eec8608b0d0bb204520cdcb3f227e2e720bdc30502f614845f786cb016e0ca4a7a90491216228437f8bc70efe55120bdc0b706520c142ff89f3114218a44dc91810efe00740bd40f986ea0d1205bc0f9016e05ae4bd80e681f302dc07385cd0c5203e45dc85ff292602dc0738583177103e605b80e7128618a405b80e70bfe0c142c140b7803a02dc5fa8bbb18263034182816b180e03e46098521228e2fac0478bcd073a1eb4411818e81f3301c5fa89c917fe230c44b90cd10fa03e20b5c6d7016e2eec6098305181a17fc5bb8961112e21140ef8b9f02d62d040cb8b77182617fc5dd8b9f02d62d04323830512c2225c36b89f10d6e14844a58beb0f02066c8508bcc83bf18ac07cc52117d502de00e80b7176a2ebca9e88a10efe524c5dc89a70f5902de07c801d016e302c6008305217222843bf88c317f2451c5e384ef04c902de07c81fd180a2fcc19d86290e7e229442290cd2226524c5ba8527016e2ff435a82390b1e2e7419c86cf0a4240045f4917903bd08e63e689a8816f1644aab85fd110219545f48b0d04ae02dc22e41fd867618a439f88a10efe00742ff830502f61a0a0efc39d0ee23e4a0bdc26d228e027a07cc0f9176a2ebc5dc953d029722843bf918916b903e607c8c0b17320c14aaa86af16e103e64dc86290e7e22843bf8fd5114a1b5ca4980f9173a2d6419c86cf265e256408ac521200a191c5f4819b179503e68c488c304da3ff45b640a197221f345c6409f8d5e1ab45b6401d8a46007203dd43b172d007600e809f00f622343b794b5140101ee00e809f2142094c03d80f91256028408a831b02f609d4083811301d1028600e809f214203e449585210142094c08a88f309f605ec33090b5063a09ac1a4861304d608fc21241158ede0864247831e81f3007404f90a104a61484a9280a112ba01ec08a817b03be1dbc07c83d3043212342458787015608540a589e083bf027c129801d014242842909525022a0c840bdc8f309f626641b0414b90b2258a08ac107091e0a5c27541038d82273200ec11b003901a60f39504803b007405087bb0295007608d92e1029a007404f817b09f62824034401d829a007418e406981ce39b44ba897a803b027c0bd80a10c26436408a895d0d7e13ec29086bb0e3a193c129810925c223dc252891903be0fcc00e841900d2) (ReplayFast.packedGroup 6 0xa7609d81371ad50a5e32f80cb0825095609381391b3104d609a8254845f08bc6dc42938a3a027a147c11126e509fe104821b0bf10006022800084eb04946f042718c42187c939426f92a612da115c22b128a2602128c251130909b602280431c05099e19986cd21fe41f2132c31115dd09560938e2e84a3049c09a8e3484170c24105423f8b32168c5a142398786133211bcead02463942115c94516d10866190832705d207ac350828b120d082e17b831116bd061e3688633030d07f60fc936c807b1d8c31d803c82f70ebc0bd41e98d821a9c46841df8f26076e0548c97015507666dc813b1e41072e0e5813b0252365a0e5cea9024a36fa0cdd405027604a46cc4197827637120c6c18d1cb204cc6e7418d826e04ec6bd418b858a01aa0c3c18d06620a0c15b87e282f743841d8417588ea1854215416b8622551a0abc26b0c82548a095c6b709b213fc8a2411b8c6a0e742be8231087d04563238250822710a4970831e821f4ac432b809b07ba548203dc07b20bd040e6ef81251d8102de0ca85b727e902b61888eae81430d5481d91e2813f1434007408f90821aac2fe85a3051e20ca00ec2b7275d003e291800e80231a7c387400f80224a2c0074011801e027c08d88f3111a0074007801117ea023c04f80a112e22ddc08d87630e5e1cac0738521057e12744e2917913ce0b146e489cf1b1e12b46e640a1801e027c047861306364b2204fc011001e027c5e6811b161e304c5bb83272782516c44b8b410f8e519a04fc08f00222f345fa800f18260c44305811b02ae2d045cf8b770da60adc1418331278222543f0912503060634603889f0ede0b140cd8eb4811f0044007801d0236023c05b88f3173e1dcc6068b0f04c225c45bb82b7013e13b4290942d136611f46de8dcb044e071c856409f981a2c3c5e6852117d654fc43a9056811f2f340478521296a2fac4d9847d07be1dc4609811b181a18045bb8b9f23ae3b2415b8283112e1c0440f812b080d0046007928b013e0284309800f023602b40088113067e045484540ad801e027c0508521015a00740ba82f1021e13b423b80e7020653bc45288a30f8e1f6423b80e70b3e1aec25080e3030e05ac590817b1651061e5748af302f71aaca06417582362232087c01d021e2c042368b3717be0cd448087c0821f046c36594ef114a207c3e3810e82d7519ca538b62821f043c56f8b33166a183c04e83df08120dd40a5c6bb230d043ea4f810f28ce09645b188b31715043e3098ae915fe2bcc15b833d160e153431d84fb04e221dc1629404815b003c08d80ad0143003c087811b13724284193811b28b652d429094ef114a228c45087c70fb21dfc050816b029647da0b5cbcb28ce2cfa087c00f02364284007809f0a42055ca4f89b9023652d438c810f09da13aca7783dd114a228c3ec87e102962dd45ce8bcb17d22cfc459828306660adc585822b046204dc3a3829f07f61a1c426414b89de2d8c5c586af05060adc7f7410f82ae043c0ab85211372052a0abc11b0022044c19f93b9022b07ac08a414ba93e53bc45288a3114220a43f0877f02962dd45ce8bcb17d22cfc4598b0b067a0f7c12b81830462301421d889f0c76116c3b793d68297475c8d98b62821f2fcc5b58bc1166e1abc19b8b9081432c3457489ab2365027e087800f013e2dac5f780a1023618a418d945b06fe2cda087c6cb013e003c0878b71016e2c2408d852109f6428427594f513aa42645e385ef114a228c3e387e11732519c58588b31676060c12b8648821f003c365809f016e043a08ac3f107de0452087c6290236148427d90a109d60fc41f7873f114a1f1c422810f02260cfc0f5811588c600b2087d4dd0c5251f432b94c90fb623649e29467171502de08d80ad86362232050cb01278a2e4204fc00f003a046ca5a90a10a421dc44dc847d013e05d49ec833f0d3e028407382c50b3e3d847b5833317322e2c22f8b8c81431adc387870b039642b49788ed502ae4e2410c409f866a47a445288a1108a1dfc13683ff181501ee4368fd50f860eea007c00f17762ebc4bb809f0d76007429084fb175a1284071807b259a4bb4850914712164684178900917621e0489488a30fb202b423b80a101cd02b65dd9129114a21148668635176a1dcc2fe955715061b5c0cb8711165e163c9fb407b801e027c5dd85210d76007427d849d0942038c8bc8bad175e01ec30984772592039c178835511461f64050cb5d0d560afc46f829e80f72eac5dd8bad0c6a2ed446a8601179244a454188a5108a2124a3893d115f22cbc2c786210c8e515ca96400f80f6003c0b5407b813e003c073807b0006184c081801d09f643644f382f701c625d45aa859f050a1aaca6994e280f7003c073809f0d76007429084fb093a0dd4158877321b218845cf94f501ce1aec2e68b91171a2bcc89488a52226207c4228847084e18648bb89d1013a0f7c2df400f85ee027c3e5809f001e2e7c1438c0d003a2ddc15b87f116822e7c5bb82b7050e303408b8bf50d76148427d8beb1362089c8bc80e3016e301c03d87ef0fda43343ec955710fa0a6c39b8bfe80f72fac5fa8c07073a2e7c15b832b0da61aec8f082fb1106042c58785e12142188421089b3046e3da44e4935b2159003e04f80ad045225d44dc86bb003a148427d94f51362089c824837522f2)))) (q (q (q (ReplayFast.packedGroup 6 0xb144ab87b2812b1cc483c406d8a9615342e287730f2e35a2034c06909ca07d2034c4e50526025c0558941139e403c80492e100f201dc03480951f721f9c9b692cd2a5617aca1a87730e9e213c2e382e7131e4ba42b7822311fe19441cf85bb14e645c4588819d061a01b204ac775021101a605589b501562504807807100c601dc03c80d709d24b8404b810d0c7a063404a806925d20a4c4a090090c7a403c038806300ee01e406b81ed0a3e146c88781ab01ed01a6034866d0bf103de97482931282273c159903f033201b408e80f6835727b41b94095a5d218f484b91a7012a01a416a89df2a3d0636055810d0c7a2504807900901ae025c1a0891108de185ca0c8494821b1dbc084c9c1086502ae04b82df05b602ac0849479021a22640c6419f8e9a08420c6c2db05be51e4086829321ba10a4804900f0b8e01c403b851f21b2443c4ab85e5229e51f40ec410d8ee610a480790090b8e01aa084c0ab0eea10a480489570629030617881e28157025c16d810d015641bca5f40ab812e0b6c16f810d28f2184c274908b290e02aca0c8661201e10a2055c293012e043430984e9290e18fc29584a72116047c06082e10f0a0b6c16f90d9021219ac39591bd097e12dc26182c50356084c055819f01ee06344ab82cb078e1334018822f12390636162892881570b14055805f042e063421a822a821b025c1938617021a087631e821189d2521a086c2930ede10a480483270c2e025c16d82e105e213a4845948700d6198c92d810c83eb165c06d41e381ce2aec55f85a1158104360738a4515222afc0868ac082f32a442778abe823b2e2c2778b9c821b18dc4d141098cb21994a4340b5876e0e848c7846681570a742084097812e02d418e80ab266a0d2499040ab821202d418e80970692428405593ff03e9042604b80b5063a04244468775064504260848097016a0c744464109816a0c7414980970dc208142768291226e138c191876f0e92428424c84970d4645241408077023a2afc52c81fd13a61c02081c023003200840f183e8816b042404b8293111a082c05a84a70a361dbc0bc83231a663b045008f8701c6273c93f8abf14fe29640948e9504da1abc3918285021a263407888950542125c3d387d91efa4d440d7829e816b042404b888d0416428414980b50bce17b499f93212692094c14781fd19fd02d60848097111a428410e8211139e096c05a87750e9a1d2430b86a3229240840389403040a138c14685f8816b0b1428f8109012e223410590a102060be423e8f59016a3e1217cc6170c7a500c065930c8207042404b888d0416040a129c2530789096e105809705261dbc29581031d2a34c469a8ec1140210c493f8abf14fe29640948f871c3a1abc3918285243a22542579192843b025c85081090d7a084424c84eb040a17a42fb83f106c20dfc0be934a8423042404b888d21420eec1f184e302f206843ba874d13c2265c0fad205043905e63b781a082130c84084872f0e56188404c809709d617bc1f581790ee6146c3a486a303ea41ec24e9149204245e403c807725ee4e0c94e858d10c507d612985a7042105e6190810905261d640738a7f056229b2084c32109f607e205ac32d01cd025e149942109ca02d418e809702121dd43f3825b201e4b8403c92cd0d7645ba084c0b5063a0a4414984e502c23e2c1a28e06812f02d418e84e5136a042405a831d05220a4c47a84e5284224443b7874d04b6035c80792e1068a048403c807701b6025404b817907a6400c308866504460e2c1ae81f484b702d418e829109ca0eec2c59205032f255c9fd4109816a0c7414984e50e72058406b900925c2048406d82f9092902d614984e5016a035c80492e1068a036c08495290416065c3ba8f5903fb215c07341978526048404a94d107a60be2084c293016a035c27292e101b60d1480484e9064207e431094df0e9a1dcc9dc834d02fe255c0cb94b6816b13940fe80b5133a058205ac1fd09ca54a41f6829303fa0eec27484e512221dbc28d851f0e921d3491890e50526082c1d786170ff602244a989f7132e02d4084849f04b60dd433e858f29062522084c3af02120d649fd43ed83fa0826272816083fb0c8404c8621041207f439587730e921d3436142098642026414984e909ca07f43ac83ff0f1608241f6826f0a550ffe14984e9064202640fe93b90eb20d34272817f1cd905be330816e83fb0c8427281fc87a7198433694de85f30be432e8669012d0f16247899904090e5697683948343124448a81a08777249c37043af9cbe04dc7bb40bf8182325c05f439b88364c021ccc615249509be35d826f20f50e5635d916722dd0e4e038914886ff008c01389ef014d0d8e2058aba86c301cc03b931a81ef03dc5224349a142076a1a2c0d70ff50c8e1918102867b21c454b433b8b7629cc56b800315090a3e010914d051d08de36092b50dd104d609a8236866f06bc0db8efa865b0afca64432585b60c72191c1270272368a18acf6f0276374a17dcf59027a3dba161c1e1232900fe8a1803e80db0b0c4b38e9305563c3a01fc03f00d90be607394931f1906860938e38833f067c0d0807711dd0b5e72781371e990b562f5912285a704946f942d1a5da076a165c13b1b990b0e4b382a9054e3a1215ac57f2b110a5e30982968567082c13281e129a1) (ReplayFast.packedGroup 6 0x4d629780410182025c298852d00ce1e1c08c84bd00a2013c9a3808a82330d5c020809700a201342a5854d138627e450581590fa103060608110822f03341eb87268223010401640c18a5e14b427280c081c304e462140c181c2030499a40e18a620304088923b1a66049c65540c18a62139449b811109fe01042f6854b0bce1534495867f0b8a12f42dd9315240a2e02058c30309a102661fb8d5c811700141ba854b0a9a222c3df40438eba4ab2020c0410312254c49e854d0a9e010408c84d52a96022c1eb8005006e450c33390ab0736032c00c807f010e137c218878d00fa06ac4a381a3008602c2045c041011604d408b808b8116147408c800f011701040b884d512a61394070932101160264060408ba6420104070808b0232067c29581c1266e4dac0ec877081c3010426a81710d3a1a64045870d0082046407084e512a503862f685e70cf21eac07081c121420d8a070d2d301c1022e020808b0313045c09ac48f0b2d045e02085f31ac6245a045c29302e201044a984df09f2010438183db02321a742f685e70d324c1c9c485b1038219fca32923906c61eaa020c04109ca036a020c041022e022c34c869d0e1e4cd439789f50222046409a86730b86067209ac08b266a1cbc3508e270ee21d3c1d34117a16a010434c869d0e1e04440c6804113ea044408c86df022e0a4c2fa86a105da078c00289cf0416349c64283bf01a604d41e78ff0822f0a4c27686990d3a010438781190bea1a842a6832105de0ca43a781170312228442d90b914e106263bf8a5923662afa020c1110bea179c082818903b642d402093350e5e0c9c8a882208083076c0888041031b0264397818c8083076c3828111031204642fa85e703d6010420d82a5043e19dc95689e480830a4c0ed8705000a0dd499185f50d42046408881eb05da1b7c01b854d0aa246d497a8041032e11648788d2683d704142f686a10bce0c9c14783a7041e199c3a79225070d076e0ed811083c717d435082ed193a29fc1828abe83b71a7434c91330e1507662f685e727c506ae62381231889067e2fa86a10e9e28520cec68f064d065e023804518fd062e10a8754823313cc08c4171927a4c0a09ac4591a4e32141a18d1e823b144c04f411989b2036a055c06700c2121a04bc06700ca2e6a045c6db119501b60928db680d31474007402d812e01a4016854d0bce152c35085f50bda01b417682e70116457c2c593ed00ea01cc2e5867d262202aa045c02d0bea1a8404b806d05ce01a404c89110d4217d41768d63044901b6045806d0e5e00b40348099216a00141ba927327da10b2036c097011600b404c869d0bda179c34c80690e660a94036906d058a046413b8e248233133c13d867e80db01a4016808b0132179c34c85ed00da42cca62408b864e00b43508069012e083c10a808b01561d3c17484e5005a01a404b86a105d2358c4a940ab805a0a4c16281991a25022e14985ed0bce01b43b7867f0cf605c490d8a5900ee3fec8078361083621ca016c069012e0a4c055802d023a022c1628135031a046209ad1f30e9e47d2045c11d005a02ac0348097052604d40c587730c26447404585a510ed063696681da83170b440d04135812e02ac08e9277005a01a414991f303c247d4310927f0ee60d3c2d2810d052e4714135950d047a25cc929411d812e00b418d80ab00d204d4168811c826b0c6c060c72f138900b6055806901820d2401680ab058a0a4c08cc1990269030608c802d0156025c8f9874f0181046601680ab0ede030614982c503323d640938eb4805b01a4193820f018200b4271827f0e9a1d4c0c540c180d20c9c3b7820f03160a4c08c80c0823b0a4c05582c50332397208cc293012e0c9c034821b005a138ca59402d815601a404b802d07c6046408e818d0eea24443a687490c2a0ba48f993730d360e4c7fa418d805a0a4c162819905f5047604b8069015600b498383e682330a4c3b784e1214205e2016c097064e078401681190eea1dbc3a6900282330a4c05582c503323ad40948f6e805b01a4193821b012e02ac983811912221dbc3a681eb05d240549b9828b07de00b208cc2930f260d84909817903323dba055c4e500d202ac138809702323ee416d9537063649cc2c5861f240a04740cf92ec823b1dcc0354119815626d4055861300d2025c1709537063649cc08c863d0eb2107208cc069012e02ac18d858b00e2403c170829305be184c137810c8157139414980ab02321dd40b0900903fa0bea08cc0ab00d2025c08c876f0c7a04742c5826500e248148078196823b185c274901482330464055829300d2025c0b0900f00c601c491c858b27921a942d2919882330464055c0ab0eea01a4a9b809705b6062a055c097015601a4a9b82db064e062c3b7863d279102ae0349537012e0b6c91c920501561dd403540ab80d248e49028327043654dc04b82db00d608743b7406980d2047435080970bea0bb417780ab12221cbc85a411d80d20a4c08e82c50332066c0c68abd0f6503de07b82a9054e36340928e7e81ef03dc1558db3024a3a8208ec069012e0a4c08e863d01561d64162819903360634193809509c640520ccc9fb14a20af452f411d80d20474191888d0edd063612a950e823b02ac034876f0e5e0b144ab819a821b424429540f79b22049474040ab80d2)) (q (ReplayFast.packedGroup 6 0x2a7c31580a300f628ba051c03d0c96005c28f8a9f0c56193c111836312ca2afc3ab80a2807b29b400b8ac10c5241f43668333114622843ec87e11faa00f453f834b050e000c17b91ad2256209486080e7148a0734058852b0db229644598b0b056e474c12b8123030603ac14d927b104e1e447e08ab8816300f45368017158218a483e88a11faa29fc17b90c1039a2094522912b145e086c1f5864d0c422adc28b8abe807b29b400b8ac1016200f451740b194da005c560862920fa22843bf8a592312049a051c621238a138ca99403da78a296200bca6d157600b401e8735157e035c56088d30aca2adc356874106521b540518a2f0c7a005c53f828701621adc0bc90a10c2a094a00bcabb005a050406b8ac10eba1b540518a2f20da29140e782590206005c0c34103957600b401e8735157e035c56088d30aca2adc0518a2f061a2a440bc94670f92161a01ec02d0146040c53f8327014628bc06b8ac10daa2aec3ae906d148a09640e78a6d007a061e55c818714b1040e05182cf0639028e0168abb0c2e035c560875d0146436455f40a381ae2b0455d87410eba185c31e8103052e028c112820b068d040e18881411556035c5608abb0eba147c54f818b1572234c2b28ab70c2e18f40f086790b1e21f4428819f0efe0e64081858683c30c4438e81411556035c56086d51576147c54f818b15720e7431e925103c2067c10b83210416256c0fa419f8e82185c31e84e3033e084c1a341e19bae049409d8eb909ca3dfa0c5c75d0a3e185c49c85b3113e40ac96d81bb04e60f2c497837108e6080410183ba8283035c28d8ac081af2aec06b802d0c2e1cf40c581e10f96050452c418b8f962afc52c86af062e062c1088a9f0c6a234c26a82cd0d4a29b44918a9083171f2c0a0ca7f157e1abc3c48a6c824f2afc27d952a81af2aec517812701ce035c55f83190d4e062c13840d781ce035c53f8a2f0c261aec0a08233148a079c320825515224bb4282900707124dd425d81ff04ca19cc977824e84ab039c42b8a2f061a0fcc04e825504fa039c42b873d14da0b141998dd31b8a0aac192819a84fb0b146e14233a94e29620a0cab7145e0c3452c8a6d00df01bc19994af0fad049e55d87cb145e050455b830d024e062e4478fbd2ace29b20a0c30d10a600ec953837502d22a4408187fd112e1f2c42e8abe820713b423b817881af28bc180810301ae2adc093888f090653b4536412791862afa06bc0d7145e0c040e982cf0e7a00ec0b48a6d29364ecc3f790d10f8e22a47e8907115223ff455c41038f96035e11980e681531a5c24e405384fa009e19180d70282035c01384e51ded009e06b84c905260a9418a8eab0eb6049c8da8f351d1a00b40818f490f62233c25384ad1e8a0a9426481031e920f0c36f829303c6014c0548029004e03641968f4f0e26062c4928ee4865b0f3c19640a989c64534389801106720d0413f90a101510d062bc845124bd0ce61e78025065b4dec0ec41038cce040c01083d9229a1c4a191ceab062b139406b42d782ba4ea20a0cf4b091e0502152c4f301ad04f6222917881af3d3416b813d025204ec79a8eab1b82402406b82a5109601aa152c2d71e9a04a475590090c85040e33382a521560e6c30b8102860713cc2a042fb8ed211d427a84d90a810be626a954885df034c15680ee81670edc1fc84c50165037606e80fc85d31ab475742e38c0250e2170c2bf12d10b7e35386c129550b5604f8a8e83c30784086427784ee1d5c8ec42cd8db20762165d1471336105a15cc6d909aa0c2c4e784c6856716b4a9c42ab8e5e13cc3b742718c1a1c820efc333144d044e35d85010a6a1ccc97681130c4209c40ef41138a0214d408942a9857e08da11fc1690a51056611f81591696168c5a6423f968e08fc5a242a78b1e50e214ec6c723a10a5e31e8297298900fe01f81a084930c440504005800a0922081c00502050a66002865a852f001417c410d800a04320b7c00502dd09fe002827e8523001437a428f800a1bb2146c005132d0a06002866a84f70014849426f800a25aa136c00525bd0996002829884b700148de4255800a21da129c0050d8508f6002900a81eb001407a422f800a501a115c0050599089600285d484470014a46421d800a49f210dc005286d08560029002842700149dc4211800a4212105c005279107fe0028fd883fb00149c541f5800a4df20f6c005089907ae002837c81bb001406e41e3800a49fa0edc00523d507660028e688383001481041ab800a12fa0cfc0052029067600285f8832f0014351418d8bd617c433c418995160ac453c40db81b62b5a0b8c6cd14d504e65589129154904d683f8a688233298c56d82b914f1044654b845f15490386543833914e9036e54d845f1551004634d801081830c44a0740b785ea206a04cc4fd0df1025e32380b681170ee443d4041877207fa002c111000a14cc04b4005818204640708005012e14d404c85ed0bce19e400283752646022c21680410a9615346b48d5d05c60104002854b0a9a0fdc06d8bd117b220bc0ac880b24de354a08cc097008217b42a585e70a9a565c9b085c481c3025c04585351acd036e1fb8468818315342a785070a120ec204bc0db0117044402080c1012e014402780670a961544298852d0a5e1e1c08c84bd026a022c69991fd01c1) (ReplayFast.packedGroup 6 0x58c69240398072021c8da818718d500e604391b518d600cc01c8ce5019a34848ad9103210233f469284a703660f0c265883f107a1ed4401812d213605cc0ba8d1d008e32cc69682d719990396024818a819b021c8da807c810f00e46728153010d02d61b28cfc810f0d7468a407d809231aa032c4f31a5100e601c80cd07a2012463580ff00fa014467e84931a5a34940ba8831236d01260998123026e30cc64d91431a5100e601c8cfd009231ac0998123026e30cc64d8d290192107a024c4971a5204a464d814506b6345201cc101038e065c03283c91a5a347401c89cf18d500e66908049038e00e41d981010a8e151401981331866021c6268435074202d4409864f0efa06c41068cb2810f1524043815101f64cdc253824301ca33320cbc0c91866273c0998c6a8317124c6354147828e061e0918c9a82e715242a1829502e505d62a285430dc606dc1e385aa82db151c2a1837a82c3124c68c415f89b226c20a6c1c12299049e36086ab057e0a144158123053d03d6263851d01e9048619582b72551047e1458196822f0e7c9fc917c81fb0d8c12840d581aa46ac07e80fb0942127c01480792345027e597809f0a0e2cb204fca3f094e027a04cc64f2a62045c14980988007294c0018a50822f0c6c966409989fa1aec97681130942428429b83450131005631d8479002903ae2d986d710010066850811f25c6006206fc50b0025006600c80de81af006408b40ab80320862053c01902bd01f600c94f680cf006422b4065803221ba031c0190ae5018600c879a80bf00643b0405380321c9a028c0190dd5013e00c83e6809b0064304401f8032407a00dc07d00330134007811d009a029c031806100ca019c47088cd0a1623c400c88ed2a7a22843bf83110f5a0ba427781868033013c272801b0032048400f85091192029c47080630036035c04c88c708be03a402f404f80c601840328067009e047428588f0809f047402785091191013e02688cd014e238402988e525422294866884506da237405388e100a2013c2a990a10bde231c2c48601054d014e0268431119a029c470804f0aa642841ee847f118e4d0c46e404d8a0e00fa025c209034100fe28e8012803f029c01f801f00c2019c404403f803e14dc01f80a700c2014402680670a66143c175912d0901007e025800f007e14cc29b801e8097003c27b803f807e142c01f80ab0a0e049c45d853701d6013c025883b00a5049e075804f0096092c12b803f0a16141c029c06300ca018403380ab11e22334365805311da17fc22d81648157047401f4053807e029c08e88e0807f029c0308067090a147c053806100ce121401f877101560a4c19388e1043a014a01fc0a700c6006c3b880e9007d03ae093814d01d500fe01f816081d7029c470816d00c601940308067090a049c28f88f10036006409082e501560ca42249559047a03ac450861f0c3622dc3bf88ed2a86235a0b6c12700c6006c00c816d02420b6c29785370a6604243228e0c82db0534093c0a700c2019c09390a10a121202093c0a7214202aa029c0531175035e031806100ca019ca959598803f007c0338394814f049c27280d70a12047428380a702da1da402889391192233460188dc82db04740c5816d1192092447240a781ae047428488c901ae047428388cd0036049c00c80d7023a048403084e509d2029c0cf8175058655f4117863b0316237447290b111ae164c3e6419f82da13bc46340a782da13bc00d81270032035c283850909ca018c030805112720bec053899305aa26241ce80e9042d035e0c5864f00d2035a0c5c17913e204740bc806300ca018403388f0824f05e4031806100ca019c14988f1052605b4462812709de4284463412782da049c45b957110b9049e0b68127117641dc450877f236622fa0c3c8c72162235a0bcc50b0a46004a007c00f002505b60b689e902da0474476416d89f62e2423b802c82cb18a41c1414187124f9a093c1dd04d619047bc40538c9e0184032822904be014a087c635135d040e35e839e81bf037c1b7812081d70f84311819c81bb0774135939b2462438a05bc7ef114a4852058c6290c0609840e9936305ea02dc435810e814728e432780b101ba2b2c0518ac081632b6c0588ac081bb1fa456040b195ae28e40518acb04c2180c53182bf0d5602c489e846b200e2ad4554858f0d8a18ac6d440b195ae28e454d809d14c61aac0518acb0c321ae413086030612044c28080b102d241142c780dd03f6177495d8a7881bb1f149f88a788163027435582bf04c20c240fb87c50fb20a8c07184a0814709843018a6306121ac4221816d15b63a2c54d809d03ee1f1435988110ab901ee53a8a5f278a28d201ec2b114e5005e27d84eb0d76141c2f7802d2142146436c82cd09aa0bf4185849d236a07042638457204e0f540b293f4802700f4536801711a6146c28f8013153e01ec53f802d0daa29641848283056e028c3ab8abf23121abc44b8895103e1f6435b81d9053e1a940718a9102f203e425140a3807a005c03d8a7f005a296436a8a6d0c9e41b4522825f003a009c13b8abe80f700f428d802d00f6163c35b803d005a1b5452c82f714da0cac167801700262aac06e870b0eae1d3c55f83211eea1abc2e984a91d2501ee52c801714da0adc9d88a45005a0bdc195803d0a3e))) (q (q (ReplayFast.packedGroup 6 0x2625a8009001a003e2a08012801b001425a8ec700123b2c1e1808d019e46d4741800d08a63b142568fcc801b00140068ec300123b2c04680d9005236848da8e83006202ec00780750936022c0158ec4801b001425a8ec700123b2c1e1808d01b236848da8e8300620dd41fc801b017601c405481f5005a1504006800f0955006e21884531d8a12b4059400f811a036400290b70176072c00d81b31d6500367638ecb078611a4230864f086242dc05d855f00ea01cc14790890b9d0026046826f063e14d4377802c800b0234006814f00120014082914d0042036416281eb05221adc0fa849d215a1b5c0d1939505a600bc9a9800f0ae2022a017c293059a00b4902850f01750016002802d001a00bc046815509d63e3c03881f4805f00340028155005a1d4436c852b089e13aa002c885000900ae0d5935e801f04946f44005801e066c002800d048a005e1b281ca800b0814006800f0a2a0012007c15500190016002835104550036006808d04ea003c1ad819a801f06f4856400d811a0a4c4e782050012003403c8107020a0b4c0cd80f7040e066435b800f05f20ae424e8453002e0f5412380aa801f29ac256800f21c24d7a007c35b1f21003604689cf0012034c036804705260c7c07480d9001a031c06281c90396069c00d819b01ee03bc46087a70f42103c98282d30926003a00dc26d2409003604680d90042273c149831f01c602e4114800d04da0b12006c00901a601b41028293033603dc0778a510f521ef40d28181001a056c1508a77033210e43b18902801f04946f2400d824a36b2004c1251b25001e0048ec1000e0822004c0070246399a003c007007e003c003c4f3021200247c28f8b0a82124c7be83f709a6135c08380071d2a0114006836906d63e0428483a8801b0ef41bb89130f6e068c416801b08d20324131802680133e2c0038e950a663e1c00481291d8202244df864507e63df440683bf001a3f32004c5331f0e3e2c0038e95008a129c2568f81027a11141e58f7d07520efc015836921c21adc35e81291d8226fc804900f07e611d47ac80771226173c0be8336800f273c0254001806e00d4692802f0072320c0198c6b01a2000400380091a3201142a4854701e21e8c3bc804900fe19146194049806631ac09f8064806f00e4641803318d6034401a8d25005e03c43d180070a8a00dc2a385490072320c0198c6b01a2000402287790012346400383d111fa30cc09f80811a52313420a8fde806b002468c80e5000d00ce0048d19092e34a4019813b186500ce0048d19092e34a40038419137e04a464d402f894e001c0048d19007200bc6414001800e002468c8039190600cc02b805918d6124c6928001094e00be256813d1a39001e0178c6b006a001c692800909163462017c0071a4a00240b040079a420f0c0038c6b005e129c09b8d2909e6003a017c039190634e443340079a4201041e180091a3200e464184971a52001c25384ad1a3a14248bc40078072320c349868d0bb6177c0948fcd0996000464d813b000e20dc61987950f4207f40798c4d057602bc12e818506621f8a004c5470a8600bc0048d25077e0dea020c069002500de2188041088a347201ac1371a5100260048c6b019a00bc2a385431261002601785470a86002469683c106f5002601785470a860dec02d83bd076a348468e810700a233940048c4d04f202d2004c10700a233941ed8039190600d403081bf19fa002466640358a9215140658c33006a333411882b3032100d62bf803508e208ec3818d30806b48fc01593a8805f203c40387bd0f2a00bc1d9805b077e0ef41e083b51a4a34846968d1d006a33940248c6b006e031c0658c4d186654e49c98229046210c42e88ccc806f00e464185490a8a041c03081bf19fa064c6664035805e0f0469683bd1a420efc6928051020e01f2017c0370fea020c69280391906011402e802f010a3392017c039190601143fa803700ba068c0418d25005e31ac08387b700c6348401a8c4d11d20f6c696842f036233346598243205d00d60418d25005e31ac0838807102600dc01a8d1d010e0324619848f027634a201ac5470a8a02f2017c0370fea020c69288070f42204c01c8c83008a15242a3854501a21ddc02e8035010a31346728081186603240178cfd01ae014c69083cd1a3a02f621a83a0805f00e464181af035200bc6598ccd074a345201ac0391906011402e808519ca02f468a8035030d02f6062803919064cf406889e3055a33f466682430b9240bc69681b1196502160d981b519fa4eac6964083810631ac09b82931a5213cc00940838a8a00e464188071026021468e80370fea1e843ca880f10060114041810519fa05d4696805d035e06a40d98cb3199a33940ae857f056a217c11482431a2a31344f18007015d021625683a2810700dc40387f50106326c0428d290fea00dc403808309ca326a042c4c906ea13b470640838f4200e464180450a92151c3ce80d3094e12b43bb8d1d00fe02140418c4d1866114c0619231017a055468a82ef199a090c80e8ce51a5a06d402e40878fea00e464180450846068c02e4039810e00e40a38c6a807300e468c85470a8a150c97984a7097213046928d1d077e2052043c087236a31ac01c8d19077e05b43db88390996048c2539081193503360248d20810f) (ReplayFast.packedGroup 6 0x3d2029c003013e293c51e8a3b11622932020c05300821bec3838057094213e402c850b1235016628584e50a3e148c07e40578de21bec0a640538006010437886fb0e0e00dc0a684a080831da4020404d80065022025c33527c10116579811d144d00be27c802e804b13e40124021864e000e1498002800b41f402340038026000c27b811317121aec97688f30a12128480795150041000e08e8003008a00142858188808b000c149850b008a14c4a9580a2808b1d9c001850b05262b5a002c7670eca001201ec6cb02c9000e3b280030ece00162dd82930009000e29880032a5200f43b3804d15d61b04026803d0ece14c4001804515c2427c451833510c21f9c44986a905521f8419a86c10e322bd446d829d0952141c58140458fce224c3608af515d601142c780592a81011602d828306660af49008b150d521b0438c87e11082236c2b48b0b237e12a47f2403d8a62000ca9482930a62000c3f3804d11261d940ef805680070a4c396872b05e2142c3b28053007a0b141a5805d0006299435582bf0c521b0438c907f06660a0c22a804b11460fd4680840104ce21e413193f1008a12a44bc90da80bb014c01e82f100060cbc40288a30fb218a4093403d8ece00f454240538e5a1cac178804d0ece14c43b281e51466014c0ef889300af2c8c17083f480a728cc513907f11464fc4512404d8ece015c02682f10e561cb41498a7300a6017452e405394ba01bc562404d8ece14c43f3805f00ae1d94162805300c201342e28063057e0c1ca538f511eae056419f8049158a0a0c18382bf0a6205dc1ba81131155018e5ab8b7916fa0af490040618d521aac5bc405386660122026c76700ae013403094a700a501863608b57294a2c92026c5310fce017c0f781e70c8e018434b869b0e52059c176804d033901863b3805700be012428185310eca044c39d85eb0bca1f9c030814b073e045c0ca858c80c31a7c05482e7073e0cfc8ed88a30fc221049d2858f0b12060c5858a5c80bf1d9c02b850b0eca047419d405da7e2016e451956680b355bc43f405780ae0c3445a405780b2011c221805680b3017402c833500b6079c1498a3c80bb0164285805e80b7016c4438059066a0ca40f786c10ece1d941498199147a29443559541288a163c538904525de017202dc059066a180c13086290a621f1c42286552816163c2d180470fce4114178816900b607da02fc11d02fd0176323874b24f5016e82286b90c3207bc9778293013a29c451e8a670c8e1b742c483850702076a02cc2610a62201459188a9008e1e0c3f382f106ce0afc02bc29314a1014e1498a488087010c53c805300ae2a6c01186a70bfe1c7c44a8841112e207c1d691bf1596132435e80130a1213cc55480f90939015e01186a70bfe014c38f8895108229e49d283ad0b1e401c565405394f2008ca978a632312004c44a90b110824af4565404380a6008c1a985a309da1a9c18884ef1d5e0b7c4478333008600bc533405383d2008e0738005800a142c56d805700a62b62002c0050046015c56c8531152e180408986bb2a56142424e8a35067a2a94088837507be54fc43a8404800b0014011805715b214c42858adb0c522a1c07082f700b22a5c30081130d76142424e8aa5022242741ba83df050a02dc0eb881f0262101202cc02300ae2b64298850b15b6187c04c80b11469001602b8ad9000a2a5c2858adb00a7026403d40058a162b6caad83f30046015c56c85310a162b6c31488a5114221147ea80530c4254ac84e8a8701c24d9c44191e1149607342f0810b04360014552811105c6423c484894d04ae0d2c08a4053908a1f1c30083f30046015c56c85310a162b6c3148a35067a014c1868261158e07dc11f943280a721143e3805307e6142c56d8629146a0cf4186826120be07dca0d855703e5014e2858adb00a6207202bc64f0046142c38e876c80a73ef4aad4023a13a014c27b802325da2a5a029cad90a162b6c8c48051911e3ef428485070271012e19982bd046d00f6285803c80930a4c5394047852629ba021cfbd2a7a2e4c28e8a6e807f00d43af403b8ed200d438940398496490c12640378a621dc201ac03509e6089a01ac76905f60414181847900be070c279803b006900ce01984d909da1da417d854108f611e401a86b70c223c5c9ad801f24b900d635b84a1020a07d48a681c5015100ce3b4954d09b213b488480350b820bec2dc80a925360a6401984ed092a01ac16c81f8806b1da401840338ed2442433a803189b20c0a017c56b059500b6953917680574974250849f02061612014d28b00320762012c3e5014e137c8a3402380461884816402387e6008c214831f0526004c35d87330c26403c1f980210a125452011d27305a21e4a010c1130a81006e28382d4802f14dc021400d85260302004c811011d001600287ff2711001614980051b42081404691b51d0600c400480250042024c048914d01d23acc03c81071d96006c00b800d236a3a0c02280bf00463b1c11c808b094e0ea47624023808a022c76283790756129c36e8579099a06741df857b1d85005e0468005001200848a68eb30046243c00b401b835206bc0d98ea31d3a54d47544009800a368404691b51d0600c4004914d01d23acc0388107017602e4765800d035206cc75182431d51003604584531d89)) (q (ReplayFast.packedGroup 6 0x298a007c3110d4e1c844478fbd06aa01aa002c88f1f7a142c565863500090036006850900d50036283801b001e0034353801522ae0b244474015802a142c36284f307be182c35383110e42225c44a881f1082007c22d84ef080e100c04d837502321ba47b784c9093e402418f401f8d8a182c35383110e422254420830309923f0c53140158a162ad2007c01b001a1424283806d01be018c38c807300ea0fcc03583df0c6a44a445288a12226003c2f485fb0c2e184402b80412ada150c03482c729c207540e8806100ce13cc2758015089649cc337805505b6042200ac06b07e613cc27580d524e60ff404e837522f237ac6ca916507220e5c07685a91f9d003e014863b00da037c031806b2252228c42088a51052228431a83df0d821c641f98015003e01042a186070d520b1c0e6819d07de4a6c1d480270cf2163c37284c909c6003a013c0df00c618d438c8543225222841ef8607058e2294414911300e601d422d847b086e10ec1c8802709e600b2013c6a90c9e163c33a86e70ef6009c0d981f1045a1f52016d50b0582541c05484db1265007e06f80630c6a4adca6c85af08b611ec21b838d0582541c34b81bb0372019c81784f3003e090434a402980da037c031806b225222948668829114218d41ef871900be15143e68bc9073a164c2ca858f08b610fc020818d13fa18440ce86bd09e605ec3208fab00d20fec11a401b801a006c02c861508ea0f94283946d22c61424036837500d600a401680408053037c0319129114a433488986a92b02017c31d92d72a460a342c7943d00ad006e006801b00521854285847509ea0f94a36916306ea0c44003803d2a6e13aa01ec4750d02163c3cc9131159500a600d850b1535006e284806b0622006c27680a0803700a4035803d111e3ef400d403d80521a9c18882711456230c549806b0d82141c16a912911461f6442086bd14aa0afcaa08fc30b1e13244b684a102d21ee2014c06b0c6a1b0430a847509ea0f94283946d0e7e229445088290efe44c4188844726ca000400388c30bae055c13f820f155a291c31d8027066a046c561400d80ca00a454b850b08ea13d41f285070a122b6c006813911421dfc4619131158d00a6032850b15b601440b5400d86220192004c06b0c9e14ac014806300da1b2c00480590c02117c02d800d01121aac1aa803d114a228c40f8845108215b402084f3009e13241b286e8809f1af422f8601093a0dd479787d30286027402b861d27e2019a006c06b0052002402c806300da14ac35b84d908be44a45e488a500be211436b800d05c5002629584ff0052018c036806b00b6002489488a5219a013c02f87cd2aae163c8038040809f44a4452911309b21adc27f86d71ffa010400686b10bfa43542ac400980b60fcc03686cb0e3201d432780890d560d5445288a322262114420804f008217f42d1831323fe00242ce855b077e12240d68912809f016c355918480530244047852b010e01ac0498029111e3ef4894804e8053460caa7810b008600a444e8a80812714ac85880868123023c295808701222abc8588aad258e460a048c52b010e42c4047806b225222843bf91832312296a047c08f156a14ac043806b012242c456540918d5a0244568955710a21dfc0564091808600a636b8028811f14ac0438a8b060a42c4aa78acb0216230c4478483287629e2043c0871536193c06d852b00d613cc27785ff0c56193c0478897103e211449d8f2f0ca628e41ba858f27ce2b2c2d1815f0111023e8c48a62810f021c035912911421dfc8c48a55225222843bf88a5108a20a440f85ff08be2f240c7908f05c613bc8ab8391072e06d479791970d4e0dec93285aa810f01ac3158ab514ae17fc357831702e21a0a035c013011e021c5518a6900d60c4409a833311424eb416f877f0d5a2a940b58aa109b2451c546408f8a162aa2043c50b155202445548093151a01ac0478aa5062222843bf88a310821b0403586a71186021c55040938a162aa40478aa500d6182c35383110e42223c7de8091aace29a2047c2fb0a0e1da454e84d90d6e00d4010870e809f41fc53540458a1a0002010c69709e6142426c80330ed203ac24e902701aa271a000c04502f228e40098507145a0ccc1888717144a008435788b1056e000400393ad145214c4519804f0ed242041628a351d1e02148d884a9088102360108006807f136401f408b814a228417f921521863f1a044c0230b75007e06b84a1093a0f4400f408789fe4612042c6c1112a228c8c69364801b163c006401ba252006a041cbab023a29ea040c63b283a445c2c49179015101fe2d980330ed200ec2968f9a801b1c44006870a80fb0a0ca28407180e2001a00bc4d9044d003614980168007000c0064037800600da03dc00312fd01e6001941280ef000c55f4075800623aa039c00311cd01c6001876e80df000c3b8406d80062aca035c003154d01a60018a4c80cf000c53b406580062b62031c00315b901860018a8880bf000c567405d80062b5202dc00314c101660018a9880af000c51b404180062b2200cc0030641005e00180410642010437886fb04b6000c02086f10df61c1c0ec8019023e0b74144806709c614c4193914d0946015c3ae80170a3e1d341b1827f0a7d015e00183270a62138c3b88095050209ec0b7810d12a2) (q (ReplayFast.packedGroup 5 0x6e195801129621fe4188955514c60adc1b38257059e1c8c9c6889500a61f640ee82690072006a015c2cf0022294406f817f011629e2010c0110622011caaa8aca8013004435786ad0d161a140028001059e0c4406f817f00424cbc0a4802b14b628ec30e81dd0436004c2838009001d008600886af14c50016009850b0a120044002830f0a0e023a002c011001e0014158850900d6043c53c401f8026142c00240118026004400f8021009600ba010c013003e0044283800309e601b403280d5006a013c01984d9138e4944010402f80060192016c50700250046008801f80ee037c28380158a120022008c067003e037c1a580110666005402a8012802b019c06f801100c200543668287245201a41a5805f0c5e53ac3f98001039a00bc022803d005a3fcc0f18220802b019c0308287003e037c1a5801106660bc4ac2803f06be005415787e1297100feac2802f05e2007c06f834b007e0774022803d00a200b410f8ff303da012201fc01f00c2019c00883330d9a01a431b94cd114a1f3c81b8183007d00560c18257002a010401fc03f009900560ee826900724722001c0030029003e007801480ab01fc00a405181ba0052019c033002900de32780368043008400a404f81d60052025c2fb0029012649c8014808b24fc00a40418c9e01e201fc89f002900f687280148077193c03740358ed20052017c617002900b6135801480571a9c0154019803201c2015c6af213900a6188808c800b0014044402786220212010c7690605007e03d80108003000402b401b85e6048200ac2930092005418880df15ae559c450877f11862b14017816b15290056149805c800b0014032401181be018a007c6df007e001600284f30a0e003c019876905f6136401a803b002207644d8858f0b7200841ba838f1559003e2848311027222843bf816b11862a5c56386150029001656d85070ed20bec26c8035156a0084aa640038a16000c0318509000a17ec305860515360054565400d888e0112001c50900d618d400180050bf6182c302800d001e299c023801588ea0e248b1400f8d4e0c4483e88a311421f643bf807d026e1c8a006ca5b21622952001c0030d56016a001c50900d6141c1aa88a30fc2229486686df001a019c15e806d0a6218d48d886e70992163c00180412b02017c04081831616016a001c61100061af49f8805a800b0c443538721112a142c0078507000a184435e8a7927e2298a002c06b000a13cc44a88410fb2225c86686a70622142c55a86c52b022b4431d8a79237e4e94264858f0102060c00a8a4f03ce085401580e300fa298a00aca79112a1f84114804b224a) (ReplayFast.packedGroup 4 0x526001400080070006004a002c005003d00060098001001200040058a7d0a0e0014008873d06220062005c0110002294c0028a8700260c440138841115e163c00588a10efe00344618fc515020504041400b8e7a05fc448400780220c440bc801514c61abc8c488950fb229e403e80e30036001c01d8037002d001e0088311003605e400a8a6314f2462444a87d90d5e01f4071921f02d2225c42291130042002c565800700462b42003c015001e05e453180112312225444b884514f2007452786af06221f6490f816900fa038c00d802100162b2c00386b7056e1b5c04b8e6b0b1e1e641ba825b09464eac72e402380221abc3cf83750e2a004a005c0110bfe002c6da858f0c4e194c009845b006100860148010803700440bc8042802b004c0118021002a18a400885ff062241fc19988a123021dfc35686af14b604ac00d4023804200441888a510d5e14f2010c6cb0d9a141c535401b82d6295200ac629002217fc18885830045003e00980110002294c8c4888f1f7a299483f80098a162a2a002c0130a16141c0088015001d000606f8011001200aca5887df06560c44aaa800500020b3c1a58a6305622b6c0168ab50da644940c1801b005e230c94680210c16009454d402f856e0a1c44a888f0fb2120c14f812f2875)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31743 : (runProg 6 (evenMask 217) (s31743,get4 s31743 0) p31743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h64 h78 h90 h91 h96 h106 h109 h111
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u15 := (R u32 (R u16 (R u14 Z761 14) 16) 32)
  have u12 := (R u32 (R u16 (R u14 Z770 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z772 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z774 14) 16) 32)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s31743 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1104,Z4686,Z1104,Z1104⟩,⟨Z1943,(R Z5843 u48 48),Z1943,Z1943⟩,⟨(R u53 Z2756 53),(R Z6900 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3859,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,(R Z4973 u15 15),Z1235,Z1235⟩,⟨Z2079,Z6190,Z2079,Z2079⟩,⟨Z2910,Z7179,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z580 68),(R Z4162 u48 48),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u14 Z1508 14),(R Z5158 u48 48),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u106 Z2386 106),Z6497,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3094,Z7574,Z3094,Z3094⟩⟩,⟨⟨(R Z916 u90 90),Z4410,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1744,(R Z5414 u90 90),Z1744,Z1744⟩,⟨Z2658,Z6740,Z2658,Z2658⟩,⟨Z3337,(R Z7753 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,Z4726,Z1125,Z1125⟩,⟨Z1969,Z5868,Z1969,Z1969⟩,⟨(R u117 Z2788 117),(R Z7008 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z264,Z3882,Z264,Z264⟩,⟨Z1313,(R Z5006 u15 15),Z1313,Z1313⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6266,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u121 Z2943 121),Z7323,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4228 u48 48),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5201 u48 48) u90 90),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u111 (R u109 Z2442 109) 111),Z6545,(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,⟨(R Z3180 u64 64),Z7639,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z969 u91 91),(R Z4525 u48 48),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1788,(R Z5498 u91 91),Z1788,Z1788⟩,⟨Z2675,Z6775,Z2675,Z2675⟩,⟨Z3422,Z7801,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3732,Z88,Z88⟩,⟨Z1160,(R Z4925 u15 15),Z1160,Z1160⟩,⟨Z2004,Z6022,Z2004,Z2004⟩,⟨(R u117 Z2836 117),(R Z7094 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z333,(R (R Z4061 u15 15) u91 91),Z333,Z333⟩,⟨(R Z1418 u12 12),(R (R Z5041 u15 15) u48 48),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u111 Z2233 111),Z6382,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3000 57),(R Z7361 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4288 u48 48) u90 90),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1594,(R Z5297 u48 48),Z1594,Z1594⟩,⟨(R Z2506 u80 80),Z6602,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨(R Z3233 u64 64),Z7661,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z1008 68),Z4606,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),(R Z5673 u48 48),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2709,(R Z6828 u64 64),Z2709,Z2709⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1197 32),(R (R Z4950 u15 15) u90 90),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2052 u8 8) u48 48),Z6106,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨Z2894,Z7131,Z2894,Z2894⟩⟩,⟨⟨(R Z436 u105 105),(R Z4108 u15 15),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1481,Z5069,Z1481,Z1481⟩,⟨Z2293,(R Z6446 u64 64),Z2293,Z2293⟩,⟨Z3066,Z7504,Z3066,Z3066⟩⟩,⟨⟨(R u65 Z845 65),(R Z4346 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5339 u90 90),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2601,Z6682,Z2601,Z2601⟩,⟨Z3298,(R Z7704 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u117 Z1058 117),(R Z4664 u48 48),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),(R Z5732 u48 48),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),Z6852,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1110,Z4694,Z1110,Z1110⟩,⟨Z1949,(R Z5847 u48 48),Z1949,Z1949⟩,⟨(R u53 Z2760 53),Z6953,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3864,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),(R Z4977 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2097 57),Z6206,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2917 57),Z7221,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4178,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5174 u48 48),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6510,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3098,Z7580,Z3098,Z3098⟩⟩,⟨⟨Z930,Z4472,Z930,Z930⟩,⟨(R u106 Z1755 106),(R Z5430 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2662,Z6746,Z2662,Z2662⟩,⟨Z3352,Z7764,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R Z4907 u15 15),Z1129,Z1129⟩,⟨Z1973,Z5966,Z1973,Z1973⟩,⟨(R u53 Z2808 53),(R Z7030 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3886,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1347,(R Z5011 u15 15),Z1347,Z1347⟩,⟨Z2193,Z6286,Z2193,Z2193⟩,⟨(R u57 Z2948 57),Z7339,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4242,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1553,(R (R Z5215 u48 48) u91 91),Z1553,Z1553⟩,⟨(R u111 Z2447 111),Z6553,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3195,Z7644,Z3195,Z3195⟩⟩,⟨⟨(R u4 Z978 4),Z4530,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,(R Z5508 u91 91),Z1813,Z1813⟩,⟨Z2681,Z6796,Z2681,Z2681⟩,⟨Z3428,(R Z7817 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1169,(R Z4933 u15 15),Z1169,Z1169⟩,⟨(R u111 Z2011 111),Z6054,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2846 117),Z7109,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4080 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5045 u15 15),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2242,Z6402,Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R Z7387 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z745,(R Z4297 u90 90),Z745,Z745⟩,⟨(R (R Z1601 u91 91) u96 96),Z5302,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6622,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u111 Z3243 111),(R Z7677 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u68 Z1015 68),Z4620,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),(R Z5690 u48 48),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2715,Z6832,Z2715,Z2715⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1211,(R (R Z4955 u15 15) u91 91),Z1211,Z1211⟩,⟨(R (R Z2056 u8 8) u48 48),Z6126,(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,⟨Z2898,Z7138,Z2898,Z2898⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4114 u15 15),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1496 u125 125),(R (R Z5081 u48 48) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6458,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R Z3075 u64 64),Z7516,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z864,(R Z4362 u91 91),Z864,Z864⟩,⟨Z1659,(R Z5370 u90 90),Z1659,Z1659⟩,⟨Z2609,(R Z6710 u64 64),Z2609,Z2609⟩,⟨Z3307,Z7712,Z3307,Z3307⟩⟩,⟨⟨(R u117 Z1065 117),(R Z4668 u48 48),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),(R Z5736 u48 48),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2740 117),Z6865,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1117,Z4699,Z1117,Z1117⟩,⟨Z1957,(R Z5851 u48 48),Z1957,Z1957⟩,⟨(R u117 Z2780 117),Z6967,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3874,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1299,(R (R Z4995 u15 15) u48 48),Z1299,Z1299⟩,⟨(R u106 Z2176 106),Z6238,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2926 57),Z7242,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z4190 u90 90),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5179,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u111 Z2433 111),Z6526,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3102,Z7597,Z3102,Z3102⟩⟩,⟨⟨Z940,Z4490,Z940,Z940⟩,⟨Z1770,(R (R Z5474 u48 48) u91 91),Z1770,Z1770⟩,⟨Z2667,Z6755,Z2667,Z2667⟩,⟨Z3359,Z7778,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3692,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,(R Z4915 u15 15),Z1135,Z1135⟩,⟨Z1977,Z5986,Z1977,Z1977⟩,⟨(R u53 Z2818 53),Z7058,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z303 u8 8) u15 15),Z3954,(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1364,(R Z5026 u15 15),Z1364,Z1364⟩,⟨(R Z2210 u47 47),Z6358,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2955 57),Z7347,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4254 u90 90) u91 91),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u32 Z1558 32),Z5234,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2483 111),(R Z6565 u64 64),(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨Z3204,Z7648,Z3204,Z3204⟩⟩,⟨⟨(R u4 Z986 4),Z4546,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,(R Z5566 u48 48),Z1817,Z1817⟩,⟨Z2694,Z6807,Z2694,Z2694⟩,⟨Z3489,(R Z7842 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1179,(R (R (R Z4937 u15 15) u90 90) u91 91),Z1179,Z1179⟩,⟨(R u111 Z2020 111),Z6070,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2878,Z7118,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4094 u15 15) u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1469,(R Z5050 u15 15),Z1469,Z1469⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),Z6414,(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,⟨(R u57 Z3014 57),(R Z7397 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u111 Z749 111),(R Z4306 u90 90),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R Z1605 u91 91),Z5312,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6638,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u111 Z3256 111),Z7688,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u53 Z1030 53),(R Z4652 u48 48),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1857 68),Z5694,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),Z6837,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3829,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1221,(R (R Z4961 u15 15) u91 91),Z1221,Z1221⟩,⟨Z2066,Z6138,Z2066,Z2066⟩,⟨Z2902,Z7146,Z2902,Z2902⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z4120 u15 15),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1500,(R Z5087 u90 90),Z1500,Z1500⟩,⟨(R (R (R Z2369 u42 42) u45 45) u48 48),Z6470,(R (R (R Z2369 u42 42) u45 45) u48 48),(R (R (R Z2369 u42 42) u45 45) u48 48)⟩,⟨Z3085,Z7525,Z3085,Z3085⟩⟩,⟨⟨Z887,(R Z4368 u91 91),Z887,Z887⟩,⟨(R u65 Z1698 65),(R (R Z5399 u48 48) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z6725,Z2623,Z2623⟩,⟨(R Z3314 u96 96),(R Z7732 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z1077,(R Z4672 u48 48),Z1077,Z1077⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5799 u48 48),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2745 117),(R Z6873 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1121,Z4714,Z1121,Z1121⟩,⟨Z1963,Z5861,Z1963,Z1963⟩,⟨(R u117 Z2784 117),Z6978,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,Z3878,Z225,Z225⟩,⟨Z1308,(R Z5000 u15 15),Z1308,Z1308⟩,⟨(R u106 Z2181 106),Z6250,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2932 121),(R Z7289 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u109 Z640 109),Z4210,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u14 Z1520 14),Z5189,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6537,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7606,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z964 u91 91),Z4503,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1777,(R (R Z5490 u48 48) u91 91),Z1777,Z1777⟩,⟨Z2671,Z6768,Z2671,Z2671⟩,⟨Z3385,(R Z7786 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1146,(R Z4920 u15 15),Z1146,Z1146⟩,⟨Z2000,Z6002,Z2000,Z2000⟩,⟨(R u53 Z2822 53),(R Z7067 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z328,(R Z4054 u15 15),Z328,Z328⟩,⟨Z1398,(R (R Z5037 u15 15) u48 48),Z1398,Z1398⟩,⟨(R u111 Z2222 111),Z6370,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2977 121),Z7355,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R Z4278 u90 90),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨Z1566,(R Z5292 u48 48),Z1566,Z1566⟩,⟨Z2491,Z6582,Z2491,Z2491⟩,⟨(R Z3208 u125 125),Z7654,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u68 Z999 68),(R Z4594 u48 48),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),(R Z5570 u48 48),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2703,Z6818,Z2703,Z2703⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3794,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u32 Z1184 32),(R (R (R Z4945 u15 15) u48 48) u90 90),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2026,Z6086,Z2026,Z2026⟩,⟨Z2890,Z7124,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z421 65),(R Z4101 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1475,(R Z5054 u15 15),Z1475,Z1475⟩,⟨(R u106 Z2280 106),Z6426,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z3028 121),(R Z7500 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4322 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1611 32),(R (R Z5325 u90 90) u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2581,Z6658,Z2581,Z2581⟩,⟨Z3292,(R Z7696 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u53 Z1041 53),(R Z4657 u48 48),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),Z5698,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),Z6842,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3837,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1231,(R (R Z4965 u15 15) u91 91),Z1231,Z1231⟩,⟨Z2073,Z6154,Z2073,Z2073⟩,⟨Z2906,Z7168,Z2906,Z2906⟩⟩,⟨⟨(R Z543 u91 91),(R Z4130 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1504 32),(R Z5108 u48 48),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z6489 u64 64),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3089,Z7540,Z3089,Z3089⟩⟩,⟨⟨(R Z911 u90 90),Z4397,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1735,(R Z5404 u90 90),Z1735,Z1735⟩,⟨Z2645,Z6736,Z2645,Z2645⟩,⟨Z3319,Z7739,Z3319,Z3319⟩⟩,⟨⟨Z1098,Z4680,Z1098,Z1098⟩,⟨Z1937,(R Z5839 u48 48),Z1937,Z1937⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6883 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3623,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,Z4690,Z1105,Z1105⟩,⟨Z1945,(R Z5844 u48 48),Z1945,Z1945⟩,⟨(R u53 Z2757 53),Z6907,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3860,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),(R Z4974 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2080,Z6193,Z2080,Z2080⟩,⟨Z2911,Z7184,Z2911,Z2911⟩⟩,⟨⟨(R u68 Z581 68),Z4166,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1509,Z5161,Z1509,Z1509⟩,⟨Z2388,Z6498,Z2388,Z2388⟩,⟨Z3095,Z7576,Z3095,Z3095⟩⟩,⟨⟨Z917,Z4414,Z917,Z917⟩,⟨(R u106 Z1746 106),(R Z5416 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2659,Z6741,Z2659,Z2659⟩,⟨Z3339,Z7755,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1126,Z4730,Z1126,Z1126⟩,⟨Z1970,Z5954,Z1970,Z1970⟩,⟨(R u117 Z2789 117),Z7010,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨Z1314,(R Z5008 u15 15),Z1314,Z1314⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6270,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7328,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4230,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5202 u90 90),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R u109 Z2443 109) 111),Z6546,(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,⟨(R Z3181 u64 64),Z7641,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z970,(R Z4526 u48 48),Z970,Z970⟩,⟨Z1789,(R Z5502 u91 91),Z1789,Z1789⟩,⟨Z2677,(R Z6778 u64 64),Z2677,Z2677⟩,⟨Z3424,Z7806,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3746,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1161,(R Z4926 u15 15),Z1161,Z1161⟩,⟨Z2007,(R Z6026 u64 64),Z2007,Z2007⟩,⟨(R u117 Z2843 117),Z7096,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4062 u15 15) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z5042 u15 15),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R u111 Z2234 111),Z6386,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3001 57),Z7373,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4290 u90 90),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1595,Z5298,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6606,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7666 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z1010 68),Z4608,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),(R Z5687 u48 48),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2710,Z6829,Z2710,Z2710⟩,Z3528⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1200 32),(R (R Z4951 u15 15) u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2053 u8 8),Z6114,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2895,Z7133,Z2895,Z2895⟩⟩,⟨⟨Z440,(R Z4110 u15 15),Z440,Z440⟩,⟨Z1485,Z5072,Z1485,Z1485⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6450,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3072,Z7506,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z849 65),(R Z4350 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R (R Z5356 u48 48) u90 90),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2602,(R Z6686 u64 64),Z2602,Z2602⟩,⟨Z3301,Z7706,Z3301,Z3301⟩⟩,⟨⟨(R u117 Z1059 117),(R Z4665 u48 48),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),(R Z5733 u48 48),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),(R Z6855 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1113,Z4696,Z1113,Z1113⟩,⟨Z1951,(R Z5848 u48 48),Z1951,Z1951⟩,⟨(R u53 Z2761 53),(R Z6958 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3866,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),(R Z4978 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2173 106),Z6210,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2918 57),Z7228,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z599,Z4182,Z599,Z599⟩,⟨(R u32 Z1513 32),(R Z5175 u48 48),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6514,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3099,Z7582,Z3099,Z3099⟩⟩,⟨⟨Z932,Z4478,Z932,Z932⟩,⟨Z1761,(R (R Z5447 u48 48) u91 91),Z1761,Z1761⟩,⟨Z2663,(R Z6747 u64 64),Z2663,Z2663⟩,⟨Z3353,(R Z7765 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3686,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1130,(R Z4909 u15 15),Z1130,Z1130⟩,⟨Z1974,Z5974,Z1974,Z1974⟩,⟨(R u53 Z2809 53),(R Z7036 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3930,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1349,(R (R Z5022 u15 15) u48 48),Z1349,Z1349⟩,⟨Z2197,(R Z6290 u64 64),Z2197,Z2197⟩,⟨(R u57 Z2950 57),(R Z7342 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4246,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u32 Z1554 32),(R Z5221 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2452 111),Z6554,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3197,Z7645,Z3197,Z3197⟩⟩,⟨⟨(R u4 Z980 4),Z4538,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,(R Z5525 u48 48),Z1814,Z1814⟩,⟨Z2690,Z6800,Z2690,Z2690⟩,⟨Z3430,(R Z7829 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1176,(R Z4934 u15 15),Z1176,Z1176⟩,⟨(R u111 Z2012 111),Z6058,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2847 117),Z7112,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4086 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5046 u15 15),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z6406,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨(R u57 Z3011 57),Z7388,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u111 Z746 111),(R Z4298 u90 90),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5303,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3244,(R Z7681 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4649 u48 48),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),(R Z5691 u48 48),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2716,Z6833,Z2716,Z2716⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1212,(R (R Z4957 u15 15) u91 91),Z1212,Z1212⟩,⟨Z2058,Z6129,Z2058,Z2058⟩,⟨Z2899,Z7139,Z2899,Z2899⟩⟩,⟨⟨Z493,(R Z4115 u15 15),Z493,Z493⟩,⟨(R Z1497 u125 125),(R Z5084 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6462,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R Z3078 u64 64),Z7520,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z879,(R Z4365 u91 91),Z879,Z879⟩,⟨(R u1 Z1663 1),(R (R Z5383 u48 48) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z6713,Z2610,Z2610⟩,⟨Z3311,(R Z7722 u64 64),Z3311,Z3311⟩⟩,⟨⟨(R u117 Z1067 117),(R Z4669 u48 48),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5737 u48 48),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2741 117),(R Z6868 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,Z4702,Z1118,Z1118⟩,⟨Z1959,(R Z5852 u48 48),Z1959,Z1959⟩,⟨(R u117 Z2781 117),(R Z6970 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3875,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1300,(R Z4996 u15 15),Z1300,Z1300⟩,⟨(R u106 Z2177 106),Z6242,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2927 57),Z7248,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z637,(R Z4194 u91 91),Z637,Z637⟩,⟨(R u14 Z1517 14),Z5182,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u111 Z2434 111),(R Z6530 u64 64),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3103,Z7599,Z3103,Z3103⟩⟩,⟨⟨Z941,Z4496,Z941,Z941⟩,⟨Z1771,(R Z5475 u91 91),Z1771,Z1771⟩,⟨Z2668,Z6760,Z2668,Z2668⟩,⟨Z3373,(R Z7781 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3696,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1137,(R Z4917 u15 15),Z1137,Z1137⟩,⟨Z1981,Z5989,Z1981,Z1981⟩,⟨(R u53 Z2819 53),Z7059,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z304 u8 8),Z3958,(R Z304 u8 8),(R Z304 u8 8)⟩,⟨Z1367,(R Z5027 u15 15),Z1367,Z1367⟩,⟨(R Z2212 u47 47),Z6361,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2973 121),Z7349,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z4258 u90 90),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u32 Z1560 32),(R Z5251 u48 48),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2485 111),(R Z6566 u64 64),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨(R Z3205 u125 125),Z7650,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u4 Z987 4),Z4550,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,(R Z5567 u48 48),Z1818,Z1818⟩,⟨Z2697,Z6809,Z2697,Z2697⟩,⟨Z3491,(R Z7845 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3787,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1180,(R (R Z4938 u15 15) u90 90),Z1180,Z1180⟩,⟨(R u111 Z2021 111),Z6074,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2880 u64 64),Z7119,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4096 u15 15) u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1470,(R Z5051 u15 15),Z1470,Z1470⟩,⟨(R u106 Z2269 106),Z6418,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3015 57),Z7490,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u111 Z750 111),(R Z4310 u90 90),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u32 Z1607 32),(R (R Z5316 u90 90) u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2560,Z6646,Z2560,Z2560⟩,⟨(R u111 Z3257 111),Z7691,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4653 u48 48),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z5695,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),(R Z6838 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1224,(R (R Z4962 u15 15) u91 91),Z1224,Z1224⟩,⟨Z2068,Z6142,Z2068,Z2068⟩,⟨Z2903,Z7154,Z2903,Z2903⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z4122,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R u32 Z1501 32),(R (R Z5095 u48 48) u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u109 (R u106 Z2375 106) 109),Z6471,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3086,(R Z7530 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z888,Z4374,Z888,Z888⟩,⟨(R Z1706 u105 105),(R (R Z5400 u48 48) u90 90),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2634,Z6727,Z2634,Z2634⟩,⟨(R Z3315 u96 96),Z7733,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z1082,Z4674,Z1082,Z1082⟩,⟨Z1924,(R Z5800 u48 48),Z1924,Z1924⟩,⟨(R u117 Z2747 117),Z6874,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1122,Z4718,Z1122,Z1122⟩,⟨Z1965,Z5862,Z1965,Z1965⟩,⟨(R u117 Z2785 117),(R Z6991 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z228,Z3879,Z228,Z228⟩,⟨Z1309,(R Z5001 u15 15),Z1309,Z1309⟩,⟨(R u106 Z2182 106),Z6253,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2934 121),Z7310,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u109 Z641 109),Z4218,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1535,Z5191,Z1535,Z1535⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6538,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7611 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z966,Z4506,Z966,Z966⟩,⟨Z1779,(R (R Z5491 u48 48) u91 91),Z1779,Z1779⟩,⟨Z2672,Z6769,Z2672,Z2672⟩,⟨Z3388,(R Z7793 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1151,(R (R Z4921 u15 15) u90 90),Z1151,Z1151⟩,⟨(R Z2001 u47 47),Z6006,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2833 117),Z7084,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z329,(R Z4056 u15 15),Z329,Z329⟩,⟨(R u32 Z1399 32),(R (R Z5038 u15 15) u48 48),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2223,Z6374,Z2223,Z2223⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7356,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R (R Z4285 u48 48) u90 90),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1568,(R Z5294 u48 48),Z1568,Z1568⟩,⟨Z2492,Z6594,Z2492,Z2492⟩,⟨(R Z3209 u125 125),Z7656,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4595 u48 48),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),(R Z5571 u48 48),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2704,Z6819,Z2704,Z2704⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3797,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1186,(R (R Z4946 u15 15) u90 90),Z1186,Z1186⟩,⟨Z2030,Z6094,Z2030,Z2030⟩,⟨Z2891,Z7126,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z424 65),(R Z4102 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,(R Z5055 u15 15),Z1476,Z1476⟩,⟨(R u106 Z2281 106),Z6430,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z3036 121),Z7501,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4334 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R Z5326 u90 90) u91 91),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2582,Z6666,Z2582,Z2582⟩,⟨Z3293,Z7699,Z3293,Z3293⟩⟩,⟨⟨(R u53 Z1043 53),(R Z4658 u48 48),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),Z5699,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),Z6844,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3841,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1232 u96 96),(R Z4967 u15 15),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2076,Z6162,Z2076,Z2076⟩,⟨Z2907,(R Z7169 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z544 u91 91),Z4134,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1505,Z5114,Z1505,Z1505⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z6490 u64 64),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3091,(R Z7566 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z913,Z4398,Z913,Z913⟩,⟨(R Z1736 u42 42),(R Z5407 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2647,Z6737,Z2647,Z2647⟩,⟨Z3321,(R Z7740 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z1100,Z4681,Z1100,Z1100⟩,⟨Z1938,(R Z5840 u48 48),Z1938,Z1938⟩,⟨Z2753,Z6892,Z2753,Z2753⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3629,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1107,Z4691,Z1107,Z1107⟩,⟨Z1947,(R Z5845 u48 48),Z1947,Z1947⟩,⟨(R u53 Z2758 53),Z6910,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3861,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),(R Z4975 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2081,Z6194,Z2081,Z2081⟩,⟨(R u57 Z2914 57),Z7217,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4170,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1510 14),(R Z5172 u48 48),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u106 Z2391 106),Z6502,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3096,Z7578,Z3096,Z3096⟩⟩,⟨⟨Z922,Z4418,Z922,Z922⟩,⟨Z1750,(R Z5417 u90 90),Z1750,Z1750⟩,⟨Z2660,Z6742,Z2660,Z2660⟩,⟨Z3341,(R Z7758 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,(R (R Z4905 u15 15) u90 90),Z1127,Z1127⟩,⟨Z1971,Z5958,Z1971,Z1971⟩,⟨Z2806,(R Z7015 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z275 u78 78),Z3884,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1343,(R Z5009 u15 15),Z1343,Z1343⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6274,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨Z2946,Z7332,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4234,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5204 u90 90),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u111 Z2445 111),Z6549,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨(R Z3182 u64 64),(R Z7642 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4528 u48 48),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1790,(R Z5505 u91 91),Z1790,Z1790⟩,⟨Z2678,Z6794,Z2678,Z2678⟩,⟨Z3425,(R Z7807 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3756,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1163,(R (R Z4930 u15 15) u48 48),Z1163,Z1163⟩,⟨(R u111 Z2008 111),Z6030,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2844 117),Z7107,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4064 u15 15) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R Z5043 u15 15),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨Z2235,Z6394,Z2235,Z2235⟩,⟨(R u57 Z3002 57),Z7379,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z743,(R Z4291 u90 90),Z743,Z743⟩,⟨Z1599,Z5299,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6610,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7672 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z1012 68),Z4610,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),(R Z5688 u48 48),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2713,Z6830,Z2713,Z2713⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1205 u8 8),(R (R Z4952 u15 15) u91 91),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R (R Z2054 u8 8) u48 48),Z6118,(R (R Z2054 u8 8) u48 48),(R (R Z2054 u8 8) u48 48)⟩,⟨Z2896,Z7135,Z2896,Z2896⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4112 u15 15),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1487,(R (R Z5073 u90 90) u91 91),Z1487,Z1487⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6453,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R Z3073 u64 64),(R Z7511 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4354 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R Z5366 u48 48) u90 90),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2607,Z6694,Z2607,Z2607⟩,⟨Z3302,Z7710,Z3302,Z3302⟩⟩,⟨⟨(R u117 Z1062 117),(R Z4666 u48 48),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5734 u48 48),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2737 117),Z6859,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,Z4697,Z1114,Z1114⟩,⟨Z1952,(R Z5849 u48 48),Z1952,Z1952⟩,⟨(R u53 Z2762 53),Z6961,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3868,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4991 u15 15),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u106 Z2174 106),Z6218,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2920 57),(R Z7237 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z605 14),Z4186,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5176 u48 48),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u111 (R u109 Z2431 109) 111),Z6517,(R u111 (R u109 Z2431 109) 111),(R u111 (R u109 Z2431 109) 111)⟩,⟨Z3100,Z7586,Z3100,Z3100⟩⟩,⟨⟨Z935,(R Z4486 u48 48),Z935,Z935⟩,⟨Z1765,(R (R Z5457 u48 48) u91 91),Z1765,Z1765⟩,⟨Z2665,Z6751,Z2665,Z2665⟩,⟨Z3355,(R Z7768 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1132,(R Z4912 u15 15),Z1132,Z1132⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨(R u53 Z2810 53),Z7056,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z281,(R Z3947 u48 48),Z281,Z281⟩,⟨Z1358,(R Z5023 u15 15),Z1358,Z1358⟩,⟨Z2198,Z6350,Z2198,Z2198⟩,⟨(R u57 Z2951 57),Z7343,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z658 14),Z4250,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u32 Z1555 32),Z5226,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2481 111),Z6561,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3199,Z7646,Z3199,Z3199⟩⟩,⟨⟨(R u4 Z982 4),Z4540,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,(R Z5535 u48 48),Z1815,Z1815⟩,⟨Z2692,Z6802,Z2692,Z2692⟩,⟨Z3443,(R Z7832 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1177,(R Z4935 u15 15),Z1177,Z1177⟩,⟨Z2016,Z6061,Z2016,Z2016⟩,⟨(R u117 Z2848 117),Z7114,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4088 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5048 u15 15),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6409,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u57 Z3012 57),Z7393,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u111 Z747 111),(R Z4302 u90 90),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R Z1603 u96 96),Z5304,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6630,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u111 Z3245 111),(R Z7684 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z1023,(R Z4650 u48 48),Z1023,Z1023⟩,⟨(R u68 Z1853 68),(R Z5692 u48 48),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2717,Z6834,Z2717,Z2717⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1215,(R (R (R Z4959 u15 15) u48 48) u91 91),Z1215,Z1215⟩,⟨Z2059,Z6130,Z2059,Z2059⟩,⟨Z2900,Z7141,Z2900,Z2900⟩⟩,⟨⟨Z509,(R Z4116 u15 15),Z509,Z509⟩,⟨(R Z1498 u125 125),(R Z5085 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2348,Z6466,Z2348,Z2348⟩,⟨Z3083,(R Z7521 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z882,(R Z4366 u91 91),Z882,Z882⟩,⟨Z1680,(R (R Z5397 u48 48) u90 90),Z1680,Z1680⟩,⟨Z2611,Z6718,Z2611,Z2611⟩,⟨(R Z3312 u96 96),Z7728,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u117 Z1069 117),(R Z4670 u48 48),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),(R Z5797 u48 48),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2742 117),Z6870,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,Z4706,Z1119,Z1119⟩,⟨Z1961,Z5856,Z1961,Z1961⟩,⟨(R u117 Z2782 117),Z6972,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3876,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1302,(R Z4998 u15 15),Z1302,Z1302⟩,⟨(R u106 Z2178 106),Z6246,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2929 57),(R Z7256 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u109 Z638 109),Z4198,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1518,Z5183,Z1518,Z1518⟩,⟨(R u111 Z2435 111),Z6533,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3104,Z7601,Z3104,Z3104⟩⟩,⟨⟨Z950,Z4498,Z950,Z950⟩,⟨Z1773,(R (R Z5488 u48 48) u91 91),Z1773,Z1773⟩,⟨Z2669,(R Z6763 u64 64),Z2669,Z2669⟩,⟨Z3382,Z7783,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3719,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1141,(R Z4918 u15 15),Z1141,Z1141⟩,⟨Z1984,Z5990,Z1984,Z1984⟩,⟨(R u53 Z2820 53),Z7062,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z306 u8 8) u15 15),Z3971,(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1394,(R Z5028 u15 15),Z1394,Z1394⟩,⟨(R u111 Z2220 111),Z6362,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2974 121),(R Z7352 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 (R u14 Z664 14) 16),(R Z4266 u90 90),(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨(R u32 Z1562 32),(R Z5261 u48 48),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2486 111),(R Z6567 u64 64),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨(R Z3206 u125 125),(R Z7651 u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u4 Z989 4),Z4552,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),(R Z5568 u48 48),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,Z6812,Z2698,Z2698⟩,⟨Z3495,(R Z7851 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3789,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1181,(R (R Z4940 u15 15) u90 90),Z1181,Z1181⟩,⟨Z2022,Z6077,Z2022,Z2022⟩,⟨(R Z2881 u64 64),Z7120,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4098 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1471,(R Z5052 u15 15),Z1471,Z1471⟩,⟨(R u106 Z2271 106),Z6422,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3026 121),Z7492,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u111 Z751 111),(R Z4312 u90 90),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u32 Z1608 32),(R (R (R Z5320 u48 48) u90 90) u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2575,(R Z6650 u64 64),Z2575,Z2575⟩,⟨(R Z3259 u125 125),Z7693,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u53 Z1033 53),(R Z4655 u48 48),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1860 68),Z5696,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2723 53),Z6839,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3831,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1229 u96 96),(R (R Z4963 u15 15) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2070,Z6146,Z2070,Z2070⟩,⟨Z2904,Z7159,Z2904,Z2904⟩⟩,⟨⟨(R Z540 u91 91),Z4124,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1502 32),(R Z5098 u91 91),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u109 Z2376 109),Z6478,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3087,Z7533,Z3087,Z3087⟩⟩,⟨⟨Z897,(R Z4394 u48 48),Z897,Z897⟩,⟨Z1712,(R (R Z5401 u48 48) u90 90),Z1712,Z1712⟩,⟨Z2635,Z6732,Z2635,Z2635⟩,⟨(R Z3316 u96 96),Z7736,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z1088,Z4676,Z1088,Z1088⟩,⟨Z1931,(R Z5801 u48 48),Z1931,Z1931⟩,⟨(R u117 Z2748 117),Z6879,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1123,Z4722,Z1123,Z1123⟩,⟨Z1966,Z5865,Z1966,Z1966⟩,⟨(R u117 Z2786 117),(R Z7000 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z248 14),Z3880,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1310,(R Z5003 u15 15),Z1310,Z1310⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6254,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u121 Z2936 121),Z7316,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4225 u48 48),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5192,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u111 (R u109 Z2440 109) 111),Z6541,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,⟨Z3158,Z7633,Z3158,Z3158⟩⟩,⟨⟨(R Z967 u91 91),Z4510,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1782,(R (R Z5492 u48 48) u91 91),Z1782,Z1782⟩,⟨Z2673,Z6770,Z2673,Z2673⟩,⟨Z3390,(R Z7796 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1156,(R (R Z4922 u15 15) u91 91),Z1156,Z1156⟩,⟨(R Z2002 u47 47),Z6010,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2834 117),Z7087,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z330,(R (R Z4058 u15 15) u90 90),Z330,Z330⟩,⟨(R u32 Z1401 32),(R (R Z5039 u15 15) u48 48),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2224,Z6377,Z2224,Z2224⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7358,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u16 (R u14 Z668 14) 16),(R (R Z4286 u48 48) u90 90),(R u16 (R u14 Z668 14) 16),(R u16 (R u14 Z668 14) 16)⟩,⟨Z1571,(R Z5295 u48 48),Z1571,Z1571⟩,⟨Z2494,(R Z6597 u64 64),Z2494,Z2494⟩,⟨Z3211,Z7658,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4596 u48 48),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),Z5576,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2706,Z6823,Z2706,Z2706⟩,Z3505⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z3799,(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R u32 Z1187 32),(R (R Z4948 u15 15) u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2031,(R Z6098 u64 64),Z2031,Z2031⟩,⟨Z2892,(R Z7127 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z427 65),(R Z4104 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1478,(R Z5056 u15 15),Z1478,Z1478⟩,⟨(R u106 Z2282 106),Z6434,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3039 121),Z7502,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4342 u48 48) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R Z5333 u48 48) u90 90),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2585,(R Z6670 u64 64),Z2585,Z2585⟩,⟨Z3295,Z7701,Z3295,Z3295⟩⟩,⟨⟨(R u117 Z1053 117),(R Z4659 u48 48),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6846,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3854,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1233 u96 96),(R Z4970 u15 15),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2077,(R Z6166 u64 64),Z2077,Z2077⟩,⟨Z2908,(R Z7172 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z545 u91 91),Z4142,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u14 Z1506 14),(R Z5131 u48 48),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u109 Z2382 109),Z6493,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3092,Z7567,Z3092,Z3092⟩⟩,⟨⟨(R Z914 u90 90),Z4402,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1738 u42 42),(R Z5408 u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2648,Z6738,Z2648,Z2648⟩,⟨Z3325,(R Z7747 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z1101,Z4682,Z1101,Z1101⟩,⟨Z1939,(R Z5841 u48 48),Z1939,Z1939⟩,⟨(R u53 Z2754 53),Z6895,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,Z4692,Z1108,Z1108⟩,⟨Z1948,(R Z5846 u48 48),Z1948,Z1948⟩,⟨(R u53 Z2759 53),(R Z6916 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3862,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),(R Z4976 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2082,Z6202,Z2082,Z2082⟩,⟨(R u57 Z2916 57),Z7220,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4174,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1511 32),(R Z5173 u48 48),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6506,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3097,Z7579,Z3097,Z3097⟩⟩,⟨⟨Z926,Z4470,Z926,Z926⟩,⟨(R u106 Z1752 106),(R (R Z5424 u48 48) u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2661,Z6744,Z2661,Z2661⟩,⟨Z3351,(R Z7762 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,(R (R Z4906 u15 15) u91 91),Z1128,Z1128⟩,⟨Z1972,Z5962,Z1972,Z1972⟩,⟨(R u53 Z2807 53),(R Z7021 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3885,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1346,(R Z5010 u15 15),Z1346,Z1346⟩,⟨Z2189,Z6278,Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z7333,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R u14 Z655 14) 16),Z4238,(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5207 u90 90),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2446 111),Z6550,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3183,Z7643,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z976 4),Z4529,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,(R Z5507 u91 91),Z1808,Z1808⟩,⟨Z2679,Z6795,Z2679,Z2679⟩,⟨Z3427,(R Z7814 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1165,(R Z4931 u15 15),Z1165,Z1165⟩,⟨Z2010,Z6038,Z2010,Z2010⟩,⟨(R u117 Z2845 117),Z7108,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4076 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z5044 u15 15),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R Z2239 u105 105),(R Z6398 u64 64),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u57 Z3003 57),Z7384,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u111 Z744 111),(R Z4294 u90 90),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5300,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6614,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3237 u47 47),Z7676,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z1013 68),Z4618,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),(R Z5689 u48 48),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2714,Z6831,Z2714,Z2714⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3809,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1209,(R (R Z4954 u15 15) u91 91),Z1209,Z1209⟩,⟨(R (R Z2055 u8 8) u48 48),Z6122,(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨Z2897,(R Z7136 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u106 Z470 106),(R Z4113 u15 15),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1495 u125 125),(R Z5074 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2330 109),Z6454,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3074 u64 64),Z7515,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z859,(R Z4358 u91 91),Z859,Z859⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5369 u90 90),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2608,(R Z6698 u64 64),Z2608,Z2608⟩,⟨Z3304,(R Z7711 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u117 Z1064 117),(R Z4667 u48 48),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),(R Z5735 u48 48),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),(R Z6862 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1116,Z4698,Z1116,Z1116⟩,⟨Z1954,(R Z5850 u48 48),Z1954,Z1954⟩,⟨(R u53 Z2763 53),Z6965,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3873,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1290,(R Z4993 u15 15),Z1290,Z1290⟩,⟨(R u106 Z2175 106),Z6226,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2922 57),Z7238,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z607 14),Z4188,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u32 Z1515 32),(R Z5177 u48 48),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 Z2432 111),Z6518,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3101,Z7588,Z3101,Z3101⟩⟩,⟨⟨Z938,Z4489,Z938,Z938⟩,⟨Z1766,(R Z5461 u91 91),Z1766,Z1766⟩,⟨Z2666,Z6753,Z2666,Z2666⟩,⟨Z3357,(R Z7775 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨Z1134,(R (R Z4914 u15 15) u48 48),Z1134,Z1134⟩,⟨Z1976,Z5982,Z1976,Z1976⟩,⟨(R u53 Z2817 53),Z7057,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z302 u8 8) u15 15),Z3950,(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1363,(R Z5024 u15 15),Z1363,Z1363⟩,⟨Z2199,Z6354,Z2199,Z2199⟩,⟨(R u57 Z2953 57),Z7344,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z659 14),Z4252,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u32 Z1557 32),(R Z5228 u48 48),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2482 111),Z6562,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3200,Z7647,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z984 4),Z4542,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,(R Z5552 u48 48),Z1816,Z1816⟩,⟨Z2693,(R Z6805 u64 64),Z2693,Z2693⟩,⟨Z3488,(R Z7839 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,(R Z4936 u15 15),Z1178,Z1178⟩,⟨(R u111 Z2018 111),Z6062,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2859,(R Z7117 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z387,(R (R Z4093 u15 15) u48 48),Z387,Z387⟩,⟨Z1447,(R Z5049 u15 15),Z1447,Z1447⟩,⟨(R (R Z2267 u12 12) u48 48),Z6410,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u57 Z3013 57),(R Z7394 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z748,(R Z4303 u90 90),Z748,Z748⟩,⟨(R (R Z1604 u91 91) u96 96),Z5311,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6634,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u111 Z3247 111),(R Z7687 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u53 Z1027 53),(R Z4651 u48 48),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),Z5693,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2718,Z6835,Z2718,Z2718⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3828,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1218,(R (R Z4960 u15 15) u91 91),Z1218,Z1218⟩,⟨Z2064,Z6134,Z2064,Z2064⟩,⟨Z2901,(R Z7144 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z4118 u15 15),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R Z1499 u125 125),(R Z5086 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u14 Z2368 14),Z6469,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3084,Z7522,Z3084,Z3084⟩⟩,⟨⟨Z885,(R Z4367 u91 91),Z885,Z885⟩,⟨(R u65 Z1689 65),(R (R Z5398 u48 48) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6722,Z2613,Z2613⟩,⟨(R Z3313 u96 96),(R Z7729 u64 64),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z1076,(R Z4671 u48 48),Z1076,Z1076⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5798 u48 48),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2744 117),Z6872,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1120,Z4708,Z1120,Z1120⟩,⟨Z1962,Z5859,Z1962,Z1962⟩,⟨(R u117 Z2783 117),Z6976,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3877,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1305,(R Z4999 u15 15),Z1305,Z1305⟩,⟨(R u106 Z2180 106),Z6249,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2930 121),Z7259,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z639,Z4206,Z639,Z639⟩,⟨(R u14 Z1519 14),Z5186,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u111 Z2437 111),Z6534,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7604 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z956,Z4502,Z956,Z956⟩,⟨Z1776,(R (R Z5489 u48 48) u91 91),Z1776,Z1776⟩,⟨Z2670,Z6767,Z2670,Z2670⟩,⟨Z3384,Z7785,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3725,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1143,(R Z4919 u15 15),Z1143,Z1143⟩,⟨(R Z1998 u47 47),Z5998,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2821 53),Z7064,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z327,(R Z4052 u15 15),Z327,Z327⟩,⟨(R u32 Z1395 32),(R (R Z5036 u15 15) u48 48),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2221 111),Z6366,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7354,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z4270 u90 90),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1564,(R Z5278 u48 48),Z1564,Z1564⟩,⟨(R u111 Z2488 111),Z6570,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨(R Z3207 u125 125),Z7652,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u4 Z990 4),(R Z4593 u48 48),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),(R Z5569 u48 48),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2701,Z6814,Z2701,Z2701⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3792,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1182,(R (R Z4943 u15 15) u90 90),Z1182,Z1182⟩,⟨(R u111 Z2023 111),Z6082,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2883 u64 64),Z7122,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4100 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1474,(R Z5053 u15 15),Z1474,Z1474⟩,⟨(R u106 Z2279 106),Z6425,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3027 121),Z7495,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4314 u91 91),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R Z5323 u90 90) u91 91),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2576,Z6654,Z2576,Z2576⟩,⟨Z3291,Z7695,Z3291,Z3291⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4656 u48 48),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),Z5697,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),Z6841,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3833,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1230 u96 96),(R (R Z4964 u15 15) u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2072,Z6150,Z2072,Z2072⟩,⟨Z2905,(R Z7162 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z541,(R Z4126 u90 90),Z541,Z541⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5101 u91 91),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u109 Z2377 109),Z6486,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3088,(R Z7538 u64 64),Z3088,Z3088⟩⟩,⟨⟨Z903,(R Z4396 u48 48),Z903,Z903⟩,⟨(R Z1734 u42 42),(R (R Z5402 u48 48) u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2639,Z6734,Z2639,Z2639⟩,⟨Z3317,Z7737,Z3317,Z3317⟩⟩,⟨⟨Z1097,Z4678,Z1097,Z1097⟩,⟨Z1935,(R Z5838 u48 48),Z1935,Z1935⟩,⟨(R u117 Z2751 117),(R Z6880 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,Z4723,Z1124,Z1124⟩,⟨Z1968,Z5867,Z1968,Z1968⟩,⟨(R u117 Z2787 117),Z7005,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z251 u8 8),Z3881,(R Z251 u8 8),(R Z251 u8 8)⟩,⟨Z1311,(R (R Z5005 u15 15) u48 48),Z1311,Z1311⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6262,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u121 Z2938 121),Z7321,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4226 u48 48),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5196 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6542,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨(R Z3179 u64 64),Z7637,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z968 u91 91),Z4520,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1787,(R (R Z5493 u48 48) u91 91),Z1787,Z1787⟩,⟨Z2674,Z6773,Z2674,Z2674⟩,⟨Z3417,Z7797,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3730,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1158,(R Z4923 u15 15),Z1158,Z1158⟩,⟨(R Z2003 u47 47),Z6014,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2835 117),Z7089,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z332,(R (R Z4060 u15 15) u90 90),Z332,Z332⟩,⟨(R u32 Z1407 32),(R (R Z5040 u15 15) u48 48),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u111 Z2232 111),Z6379,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z2999,Z7360,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4287 u48 48) u90 90),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1593,(R Z5296 u48 48),Z1593,Z1593⟩,⟨Z2497,(R Z6598 u64 64),Z2497,Z2497⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7659 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z1006 68),Z4598,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),Z5586,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2707,Z6825,Z2707,Z2707⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3800,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u32 Z1191 32),(R (R Z4949 u15 15) u90 90),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2033,Z6102,Z2033,Z2033⟩,⟨Z2893,Z7128,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z430 65),(R Z4106 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,(R Z5066 u48 48),Z1479,Z1479⟩,⟨(R u106 Z2284 106),Z6442,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3052,Z7503,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4344 u48 48) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1617 32),(R Z5338 u90 90),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2598,Z6674,Z2598,Z2598⟩,⟨Z3296,Z7703,Z3296,Z3296⟩⟩,⟨⟨(R u117 Z1056 117),(R Z4662 u48 48),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),(R Z5718 u48 48),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),(R Z6847 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3574⟩⟩,⟨⟨⟨Z175,Z3858,Z175,Z175⟩,⟨(R Z1234 u96 96),(R (R Z4972 u15 15) u48 48),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2078,Z6182,Z2078,Z2078⟩,⟨Z2909,Z7175,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z574 68),Z4146,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1507,(R Z5141 u48 48),Z1507,Z1507⟩,⟨(R u106 Z2385 106),Z6494,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3093,Z7568,Z3093,Z3093⟩⟩,⟨⟨(R Z915 u90 90),Z4406,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u106 Z1743 106),(R Z5411 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2649,Z6739,Z2649,Z2649⟩,⟨Z3331,Z7750,Z3331,Z3331⟩⟩,⟨⟨Z1102,Z4683,Z1102,Z1102⟩,⟨Z1942,(R Z5842 u48 48),Z1942,Z1942⟩,⟨(R u53 Z2755 53),Z6897,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31743 ok31743)
