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
private def s30419 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10604290102) (lf 155653) (lf 155653)) (node (lf 130304007577741) (lf 1135030262943416364) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300559) (lf 1022435875957178438) (lf 114912858300559) (lf 114912858300559)) (lf 141303419363537)) (node (node (lf 10403045515) (lf 15033475126) (lf 10403045515) (lf 10403045515)) (node (lf 12416606357) (lf 1080987068354396218) (lf 12416606357) (lf 12416606357)) (node (lf 189124053770312) (lf 7231979437793722482700) (lf 189124053770312) (lf 189124053770312)) (lf 141303956185305)) (node (node (lf 14563877015) (lf 1117018059967332357) (lf 14563877015) (lf 14563877015)) (node (lf 8523341883) (lf 1022408384273760268) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 7674674279463350894614) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195149)) (node (node (lf 88859811084653856798556166) (lf 1144016570537721914) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 1022408385884373028) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 1153040263674527792) (lf 811051) (lf 811051)) (lf 3227993))) (node (node (node (lf 1597579) (lf 125354929586183) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 1008918478394589230) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716465226540220488) (lf 8117206980551277395980) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 9445818463007429755056)) (node (node (lf 918828891447050372) (lf 1080966174076698682) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 1144037464345657420) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369933) (lf 6936723447322287325198) (lf 8389369933) (lf 8389369933)) (lf 14020088513050138345532)) (node (node (lf 221197) (lf 1144046255673950320) (lf 221197) (lf 221197)) (node (lf 139650795946142) (lf 1022413881966198798) (lf 139650795946142) (lf 139650795946142)) (node (lf 135805324288167) (lf 8117396139432208695322) (lf 135805324288167) (lf 135805324288167)) (lf 3227943)) (node (node (lf 7046832169) (lf 1144027565653999694) (lf 7046832169) (lf 7046832169)) (node (lf 5302231115) (lf 1022424878693253158) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 7305766440476973973564) (lf 8389533805) (lf 8389533805)) (lf 3309929))) (node (node (node (lf 188423) (lf 918828890909671468) (lf 188423) (lf 188423)) (node (lf 8781505959783715618958) (lf 9371972905825460846638) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855378520966094717072) (lf 1153003977374351372) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8389566565)) (node (node (lf 9731956877) (lf 123159127826510) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124557991190806554) (lf 9372062995410194464846) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114603735) (lf 1153006176934510612) (lf 17114603735) (lf 17114603735)) (lf 17249067247)) (node (node (lf 10671579287) (lf 1080958479173025836) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 1022420479438716948) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 7010609514903689986084) (lf 66528037642341) (lf 66528037642341)) (lf 3359035)) (node (node (lf 3020251147) (lf 1117018062517633124) (lf 3020251147) (lf 3020251147)) (node (lf 51132727140365) (lf 1022420481854636088) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484301) (lf 1153030369009254462) (lf 16980484301) (lf 16980484301)) (lf 3375481))) (node (node (node (lf 1384581) (lf 963865986695086126) (lf 1384581) (lf 1384581)) (node (lf 132503030833297) (lf 136354475212854) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 8117360102938608271372) (lf 48934106488855) (lf 48934106488855)) (lf 17114783959)) (node (node (lf 1220629) (lf 125359359058020) (lf 1220629) (lf 1220629)) (node (lf 8389107771) (lf 1144050659827368056) (lf 8389107771) (lf 8389107771)) (node (lf 15101272273) (lf 8117423157731438084116) (lf 15101272273) (lf 15101272273)) (lf 9482770506747171700960)) (node (node (lf 1351717) (lf 117658348077110) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1022438071759241238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 1153022671488221232) (lf 136905372803273) (lf 136905372803273)) (lf 3162439)) (node (node (lf 33538124849165) (lf 9371729710346070769708) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 1022438074309378108) (lf 130305886822541) (lf 130305886822541)) (lf 16175194319) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 112160789856261) (lf 286731) (lf 286731)) (node (lf 6936768500368374268044) (lf 9372026947921477763116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448463) (lf 1022435876628267088) (lf 14027448463) (lf 14027448463)) (lf 132507057856689)) (node (node (lf 13624369291) (lf 131950321729590) (lf 13624369291) (lf 13624369291)) (node (lf 12685090981) (lf 9150611983537613340730) (lf 12685090981) (lf 12685090981)) (node (lf 15101272265) (lf 8117459182130410602508) (lf 15101272265) (lf 15101272265)) (lf 1153058410315186392)) (node (node (lf 972878684850667668) (lf 1144039658604183652) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638576148527) (lf 1022420478901846028) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108474179749) (lf 1153024868766679062) (lf 128108474179749) (lf 128108474179749)) (lf 3326223)) (node (node (lf 8486285992611741450374) (lf 1026932875830526028) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 1022421580024102948) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 8117414170323392626744) (lf 1941731) (lf 1941731)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 131951999639664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 1008919577906233390) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178595533) (lf 6789068428839538032652) (lf 132505178595533) (lf 132505178595533)) (lf 958515)) (node (node (lf 1216014781350232070) (lf 1144016568994218042) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 93696104730988573316399126) (lf 9298185946023162839116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810637) (lf 7010609502809062080526) (lf 1810637) (lf 1810637)) (lf 141304224522429)) (node (node (lf 4093861909) (lf 1135043453861691399) (lf 4093861909) (lf 4093861909)) (node (lf 4228325425) (lf 1022424877082640398) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394310) (lf 7674692296060883664922) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391789)) (node (node (lf 12416524455) (lf 1080981568917209174) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1022438072832983078) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 8560145037491505184828) (lf 7315693645) (lf 7315693645)) (lf 3457387))) (node (node (node (lf 1237127) (lf 1026915281966759980) (lf 1237127) (lf 1237127)) (node (lf 62125695688749) (lf 9372026949020989390894) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832836805) (lf 7010456379322219577356) (lf 14832836805) (lf 14832836805)) (lf 8121147479)) (node (node (lf 14026940557) (lf 1135020364721520718) (lf 14026940557) (lf 14026940557)) (node (lf 103916399583387) (lf 1144037465016746070) (lf 103916399583387) (lf 103916399583387)) (node (lf 2089175) (lf 6936768486617095995412) (lf 2089175) (lf 2089175)) (lf 17114718399)) (node (node (lf 105014031999119) (lf 95668115259438) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940559313576148996) (lf 1022435872601735188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642281) (lf 6936768496512700645414) (lf 66528037642281) (lf 66528037642281)) (lf 3522875)) (node (node (lf 12550774955) (lf 1117019162029260902) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 1022425979412856888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 1153042463637340222) (lf 7584211047) (lf 7584211047)) (lf 3539321))) (node (node (node (lf 1646737) (lf 1026916381478387758) (lf 1646737) (lf 1646737)) (node (lf 1080961229026328720) (lf 1080990361923141686) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384967) (lf 7231952416195958210572) (lf 14564384967) (lf 14564384967)) (lf 66528306077785)) (node (node (lf 1253525) (lf 138553498501125) (lf 1253525) (lf 1253525)) (node (lf 499757) (lf 9372026978707803340900) (lf 499757) (lf 499757)) (node (lf 141302345474265) (lf 8117504222524730900500) (lf 141302345474265) (lf 141302345474265)) (lf 1157564758855909600)) (node (node (lf 88255274378863047984037892) (lf 131951999451190) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 1022408385213284378) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 8117414165925346115632) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375437)) (node (node (lf 90673421238057828838834188) (lf 1008908582655574060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 1022431477373730878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911023) (lf 95666437472263)))) (node (node (node (node (lf 1138821) (lf 113260301967438) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 123156979695662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 1022438076188426328) (lf 16040714439) (lf 16040714439)) (lf 141303419314353)) (node (node (lf 9887797121270128132100) (lf 139646903238710) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103366442500260) (lf 9372080998813587701818) (lf 103366442500260) (lf 103366442500260)) (node (lf 16711884953) (lf 1153035863212032012) (lf 16711884953) (lf 16711884953)) (lf 1153058409375531192)) (node (node (lf 10671579283) (lf 1080990363466727526) (lf 10671579283) (lf 10671579283)) (node (lf 105015911243935) (lf 1022431474018287628) (lf 105015911243935) (lf 105015911243935)) (node (lf 1062975421309026468) (lf 1153042460952985622) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277079)) (node (node (lf 1384489) (lf 1135019266887614540) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 1022435873675477028) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 8560145035292481929272) (lf 1958091) (lf 1958091)) (lf 3539301))) (node (node (node (lf 303109) (lf 138549069316103) (lf 303109) (lf 303109)) (node (lf 131403519221903) (lf 1080987067549089838) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178579145) (lf 7674512144379207122956) (lf 132505178579145) (lf 132505178579145)) (lf 811059)) (node (node (lf 113809185431691) (lf 1026932871938015237) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622825) (lf 9371981929517390020684) (lf 16711622825) (lf 16711622825)) (node (lf 16980386013) (lf 1153040261392826382) (lf 16980386013) (lf 16980386013)) (lf 139104060407996)) (node (node (lf 172045) (lf 94568603631660) (lf 172045) (lf 172045)) (node (lf 499769) (lf 1044959917650018318) (lf 499769) (lf 499769)) (node (lf 1908841) (lf 8117504225823265783834) (lf 1908841) (lf 1908841)) (lf 3457327)) (node (node (lf 15637749925) (lf 125359359246436) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 1022420481317765168) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 1153030368875036732) (lf 7315497005) (lf 7315497005)) (lf 3408241))) (node (node (node (lf 1188989886728814596) (lf 1135001673023848492) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 7583703081) (lf 1144016568389681206) (lf 7583703081) (lf 7583703081)) (node (lf 14765719748) (lf 6494001588452941152268) (lf 14765719748) (lf 14765719748)) (lf 8523800631)) (node (node (lf 5570224147) (lf 123159664713814) (lf 5570224147) (lf 5570224147)) (node (lf 855787295844221098) (lf 1135032465456332900) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 2089119) (lf 6936804515414115024916) (lf 2089119) (lf 2089119)) (lf 141304359002337)) (node (node (lf 855771350710796430) (lf 1026916383156109358) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13758963909) (lf 1022401787874983958) (lf 13758963909) (lf 13758963909)) (node (lf 132506789404901) (lf 1153022670817132582) (lf 132506789404901) (lf 132506789404901)) (lf 3440961)) (node (node (lf 11745452171) (lf 1135039058096914544) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 1044959920468590648) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 1153035867104346182) (lf 8523735143) (lf 8523735143)) (lf 3391869))) (node (node (node (lf 7379454317793767374980) (lf 1080959577141149742) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959873587) (lf 1144052852273938486) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 1153022669072302092) (lf 119311441649815) (lf 119311441649815)) (lf 13872496543863466033208)) (node (node (lf 1252047976952643590) (lf 139653010145285) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12685107373) (lf 9372026979807314968678) (lf 12685107373) (lf 12685107373)) (node (lf 827491) (lf 6125012669280108625942) (lf 827491) (lf 827491)) (lf 3547567)) (node (node (lf 125905692565667) (lf 918836589168787514) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093574) (lf 1022421579353014298) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 8117423173124600873008) (lf 909421) (lf 909421)) (lf 3457359)) (node (node (lf 97318390292621) (lf 1008919577772015660) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 140752723623998) (lf 1695823) (lf 1695823)) (lf 1974385) (lf 126452897726469)))) (node (node (node (node (lf 1204359) (lf 15033679879) (lf 1204359) (lf 1204359)) (node (lf 34637904994343) (lf 8412553062806469427246) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 140752723869788) (lf 1712209) (lf 1712209)) (lf 9445818464107210014896)) (node (node (lf 112711552868493) (lf 123157785649210) (lf 112711552868493) (lf 112711552868493)) (node (lf 103366442385556) (lf 1035951073288568908) (lf 103366442385556) (lf 103366442385556)) (node (lf 14832722075) (lf 8117234003248553295886) (lf 14832722075) (lf 14832722075)) (lf 2072701)) (node (node (lf 12550627475) (lf 1135033558861054054) (lf 12550627475) (lf 12550627475)) (node (lf 105015844126878) (lf 140752723214348) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563847118798886) (lf 6936768489915630878746) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227941)) (node (node (lf 7046766631) (lf 1026933975342153806) (lf 7046766631) (lf 7046766631)) (node (lf 14564335817) (lf 1022413883576811558) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 1153040264211398712) (lf 1663147) (lf 1663147)) (lf 3457383))) (node (node (node (lf 1351813) (lf 783720902088310828) (lf 1351813) (lf 1351813)) (node (lf 7010555477762724118670) (lf 8486529190285791756334) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353737) (lf 6124994649384040972300) (lf 132506252353737) (lf 132506252353737)) (lf 1859763)) (node (node (lf 6420178585566483398790) (lf 1117004865827602439) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 94905178124558541550665770) (lf 1080987069696573518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843407) (lf 6936669407425293664276) (lf 1843407) (lf 1843407)) (lf 1720444884832141374)) (node (node (lf 761869) (lf 963864888861179948) (lf 761869) (lf 761869)) (node (lf 1597507) (lf 1022407285298987028) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 7010510435711887654948) (lf 57731273498665) (lf 57731273498665)) (lf 3408183)) (node (node (lf 1400875) (lf 138553498779772) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 1022431476434206768) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177901) (lf 1153040264479834172) (lf 16175177901) (lf 16175177901)) (lf 3506545))) (node (node (node (lf 1384583) (lf 837765197128482862) (lf 1384583) (lf 1384583)) (node (lf 132503030849709) (lf 1026938369496236086) (lf 132503030849709) (lf 132503030849709)) (node (lf 14765555860) (lf 6936768482219049484300) (lf 14765555860) (lf 14765555860)) (lf 17114800375)) (node (node (lf 10403111059) (lf 1144031962157006934) (lf 10403111059) (lf 10403111059)) (node (lf 855786745484361882) (lf 1144040764222718054) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144037465017401502) (lf 7010609506107596963860) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 141304224751857)) (node (node (lf 11476983971) (lf 1144009973467955246) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 1022421579084578838) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404841) (lf 1153025969352065062) (lf 132506789404841) (lf 132506789404841)) (lf 3195205)) (node (node (lf 1417261) (lf 1144052854421438588) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1022424880169648188) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 1153049061915164752) (lf 8523735087) (lf 8523735087)) (lf 3539325))) (node (node (node (lf 9597722763) (lf 1144009971924451374) (lf 9597722763) (lf 9597722763)) (node (lf 12550824099) (lf 9371873833230728282170) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 7969840193544191967244) (lf 135804116066455) (lf 135804116066455)) (lf 141303956299961)) (node (node (lf 963857191877664902) (lf 1035953267547095140) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 138551150198956) (lf 1022398488668962828) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859779) (lf 7674593214670058078230) (lf 1859779) (lf 1859779)) (lf 3227913)) (node (node (lf 8412490009117514285188) (lf 1035930179480633402) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 1022435873004388378) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 1153029268558086192) (lf 892971) (lf 892971)) (lf 3342673)) (node (node (lf 97318390243469) (lf 1026943871886327852) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758551566) (lf 1022438074846249028) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 111225344864161882050265136) (lf 94568604278828))))) (node (node (node (node (node (lf 548869) (lf 10604306486) (lf 548869) (lf 548869)) (node (lf 103915460010125) (lf 1144037462198173740) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 1022438074980466758) (lf 14027448519) (lf 14027448519)) (lf 141303419363505)) (node (node (lf 11476787339) (lf 15033491510) (lf 11476787339) (lf 11476787339)) (node (lf 12685041829) (lf 1117015865373425722) (lf 12685041829) (lf 12685041829)) (node (lf 15101272279) (lf 8117423153333391573004) (lf 15101272279) (lf 15101272279)) (lf 141303956185273)) (node (node (lf 12416393365) (lf 1117018060839911524) (lf 12416393365) (lf 12416393365)) (node (lf 4228309039) (lf 792710506875322380) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076773038304280612) (lf 1153022669743390742) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162383)) (node (node (lf 127005338443943) (lf 927853684028194892) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028805) (lf 1022413883442593828) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 1153042462697816112) (lf 614443) (lf 614443)) (lf 3277145))) (node (node (node (lf 1335443) (lf 125354929872996) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 8412634127599762243630) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271052884099144) (lf 5682263784414951669772) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 974965)) (node (node (lf 918828891648401540) (lf 1116994971095728186) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638307581975) (lf 8486529206778466173004) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843421) (lf 1153012773601722382) (lf 1843421) (lf 1843421)) (lf 114852565098911132447113276)) (node (node (lf 499739) (lf 1144046255204073479) (lf 499739) (lf 499739)) (node (lf 4228358201) (lf 1022418280012775438) (lf 4228358201) (lf 4228358201)) (node (lf 128108608413863) (lf 1153022670011826202) (lf 128108608413863) (lf 128108608413863)) (lf 3260711)) (node (node (lf 7046897705) (lf 123159664902230) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 1022425978204897318) (lf 13893214411) (lf 13893214411)) (node (lf 7584194637) (lf 7674701321951836094524) (lf 7584194637) (lf 7584194637)) (lf 3342697))) (node (node (node (lf 319495) (lf 927836090164428844) (lf 319495) (lf 319495)) (node (lf 8781505959233624260750) (lf 8855473078959908634670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855446076609906966672) (lf 6493947545257412608012) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2023543)) (node (node (lf 11879456911) (lf 123159127842894) (lf 11879456911) (lf 11879456911)) (node (lf 105016045559987) (lf 1035951073959657558) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101255839) (lf 6494001592850987663380) (lf 15101255839) (lf 15101255839)) (lf 17249067199)) (node (node (lf 105014032031887) (lf 1116987276192055340) (lf 105014032031887) (lf 105014032031887)) (node (lf 1017924579749298371) (lf 1022424877485293588) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 62129454227529) (lf 1153024869706203172) (lf 62129454227529) (lf 62129454227529)) (lf 3391803)) (node (node (lf 3959808043) (lf 1135032461027147876) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 1022421581366280248) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484269) (lf 1153035866567475262) (lf 16980484269) (lf 16980484269)) (lf 3408249))) (node (node (node (lf 1646725) (lf 123156980342830) (lf 1646725) (lf 1646725)) (node (lf 797232803100295312) (lf 138553498501174) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 65426915254295) (lf 1153018271025725452) (lf 65426915254295) (lf 65426915254295)) (lf 16577781975)) (node (node (lf 151734014066692) (lf 126458870669414) (lf 151734014066692) (lf 151734014066692)) (node (lf 4094124077) (lf 1144052858850623612) (lf 4094124077) (lf 4094124077)) (node (lf 17248821465) (lf 1153025968144105492) (lf 17248821465) (lf 17248821465)) (lf 1157564759124410608)) (node (node (lf 55528357404707) (lf 15033679926) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217821732469624815622) (lf 1044959918186889238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803241) (lf 7010609521500759752752) (lf 136905372803241) (lf 136905372803241)) (lf 3227975)) (node (node (lf 90671650296583557193433100) (lf 123156845477932) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629901) (lf 1044959920737026108) (lf 130306960629901) (lf 130306960629901)) (lf 16175194287) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 112160789856263) (lf 286739) (lf 286739)) (node (lf 8707709976289488486564) (lf 9372062976718496792620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 1022438075651555408) (lf 13893198023) (lf 13893198023)) (lf 141303419347121)) (node (node (lf 7453250302387237781643) (lf 136348368306230) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685090965) (lf 9371972912422530613306) (lf 12685090965) (lf 12685090965)) (node (lf 16711950553) (lf 1153030365653811212) (lf 16711950553) (lf 16711950553)) (lf 1153058410315186360)) (node (node (lf 1269787) (lf 1144039658134208519) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1022421578413490188) (lf 69823216705591) (lf 69823216705591)) (node (lf 1062977070778040516) (lf 7674701301061115166742) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3195157)) (node (node (lf 1035920284480454790) (lf 1035940075085283404) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512069) (lf 1022424878559035428) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 1153024871048380472) (lf 1941707) (lf 1941707)) (lf 3391845))) (node (node (node (lf 1089541) (lf 136350046150776) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 1008923975952810030) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595529) (lf 6936642381429482881036) (lf 132505178595529) (lf 132505178595529)) (lf 974947)) (node (node (lf 9961593105863866925062) (lf 927853682484691020) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1515577) (lf 9371972922318135263308) (lf 1515577) (lf 1515577)) (node (lf 2072797) (lf 8117414147233648443406) (lf 2072797) (lf 2072797)) (lf 140754468831452)) (node (node (lf 4093861901) (lf 1144052852743716988) (lf 4093861901) (lf 4093861901)) (node (lf 516153) (lf 1022425976594284558) (lf 516153) (lf 516153)) (node (lf 9076870068535266394278) (lf 8117414153830718210074) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457325)) (node (node (lf 15637749927) (lf 1117010365936238678) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 1044959919260631078) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 1153025970828460092) (lf 7315693613) (lf 7315693613)) (lf 3539307))) (node (node (node (lf 1368199) (lf 1035922481221517356) (lf 1368199) (lf 1368199)) (node (lf 7583703087) (lf 9372062977818008420398) (lf 7583703087) (lf 7583703087)) (node (lf 14832836757) (lf 7674539165976971395084) (lf 14832836757) (lf 14832836757)) (lf 8121147447)) (node (node (lf 14027202705) (lf 1144027563976278094) (lf 14027202705) (lf 14027202705)) (node (lf 105015911276715) (lf 1035953273654001764) (lf 105015911276715) (lf 105015911276715)) (node (lf 1761439) (lf 7010555462912068419604) (lf 1761439) (lf 1761439)) (lf 1153061708850118846)) (node (node (lf 10671546511) (lf 837765198806204462) (lf 10671546511) (lf 10671546511)) (node (lf 11953940561512800755716) (lf 1022438071625023508) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108807456308923179341512744) (lf 1153018272770555942) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3350935)) (node (node (lf 11611234443) (lf 1135033560538775654) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 1022431476971077688) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 1153049060707205182) (lf 8523751535) (lf 8523751535)) (lf 3187075))) (node (node (node (lf 1384601) (lf 1026916379263352839) (lf 1384601) (lf 1384601)) (node (lf 1080961229026295952) (lf 1144040757645852726) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16577667287) (lf 7305739392490930634764) (lf 16577667287) (lf 16577667287)) (lf 66527500640313)) (node (node (lf 1237015) (lf 138553498574972) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 9298276031209849946212) (lf 8389107757) (lf 8389107757)) (node (lf 141302345474257) (lf 1153035863748902932) (lf 141302345474257) (lf 141302345474257)) (lf 1157563659344281824)) (node (node (lf 10773348921001831055364) (lf 136350046027830) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7896134315035445444742) (lf 1022413882771505178) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150634525732254580904) (lf 1153024870511509552) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457357)) (node (node (lf 90673421238059478307602444) (lf 8855274919476792344620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 1022438074443595838) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114718415) (lf 102263507337223)))) (node (node (node (node (lf 1204357) (lf 117658348478550) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488437388) (lf 1144009971319881774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893165199) (lf 1044959922616074328) (lf 13893165199) (lf 13893165199)) (lf 132506789224625)) (node (node (lf 95117487743115) (lf 139646432886791) (lf 95117487743115) (lf 95117487743115)) (node (lf 103366442500244) (lf 1008919579919499340) (lf 103366442500244) (lf 103366442500244)) (node (lf 9150593986187843141784) (lf 8560280119092047478796) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1024123)) (node (node (lf 102815008776331) (lf 1117019159478976517) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551866543) (lf 1022435872064864268) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892455) (lf 7010510430214329516058) (lf 1892455) (lf 1892455)) (lf 3195163)) (node (node (lf 2751782949) (lf 1144026466142371916) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 1022438072698765348) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 1153025970560024632) (lf 1958059) (lf 1958059)) (lf 3359079))) (node (node (node (lf 565253) (lf 138549069406332) (lf 565253) (lf 565253)) (node (lf 105015105904807) (lf 1117015864568119342) (lf 105015105904807) (lf 105015105904807)) (node (lf 132506252353741) (lf 8117234002149041668108) (lf 132506252353741) (lf 132506252353741)) (lf 111830139851395718072385586)) (node (node (lf 96217938911371) (lf 1026932874152804428) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711622809) (lf 9372062994310682837068) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218701) (lf 1153049057485979662) (lf 139103322218701) (lf 139103322218701)) (lf 2089087)) (node (node (lf 499733) (lf 837764099294576684) (lf 499733) (lf 499733)) (node (lf 499761) (lf 140752723230734) (lf 499761) (lf 499761)) (node (lf 62129454243941) (lf 1153035864151556122) (lf 62129454243941) (lf 62129454243941)) (lf 3522863)) (node (node (lf 12416589993) (lf 126458870874214) (lf 12416589993) (lf 12416589993)) (node (lf 1663115) (lf 1022421580829409328) (lf 1663115) (lf 1663115)) (node (lf 16175177957) (lf 8117504244514963456060) (lf 16175177957) (lf 16175177957)) (lf 3441009))) (node (node (node (lf 1106053) (lf 1144008872278605868) (lf 1106053) (lf 1106053)) (node (lf 11216124826914795126824) (lf 123158993141814) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 120960776175764) (lf 7010510422517748121612) (lf 120960776175764) (lf 120960776175764)) (lf 7986798679)) (node (node (lf 10134659219) (lf 1026938371710943318) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221082) (lf 1144039664711090276) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14430101663) (lf 7010591491709087449108) (lf 14430101663) (lf 14430101663)) (lf 141304358969585)) (node (node (lf 2617548835) (lf 1080959578684653614) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 1022408384944848918) (lf 15369609413) (lf 15369609413)) (node (lf 136904835916005) (lf 7010609516003201613862) (lf 136904835916005) (lf 136904835916005)) (lf 3473729)) (node (node (lf 12550758563) (lf 1144046257351671920) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 140752723574840) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 1153042464174211142) (lf 7449927759) (lf 7449927759)) (lf 3416479))) (node (node (node (lf 1138699) (lf 1116988374025961518) (lf 1138699) (lf 1138699)) (node (lf 1532083) (lf 1008918479199895610) (lf 1532083) (lf 1532083)) (node (lf 16577650887) (lf 7010609501709550452748) (lf 16577650887) (lf 16577650887)) (lf 13872496543862660726840)) (node (node (lf 711652314142883974) (lf 139653010202750) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16980091067) (lf 9372063008604333998182) (lf 16980091067) (lf 16980091067)) (node (lf 843875) (lf 7010456384819777716246) (lf 843875) (lf 843875)) (lf 3383707)) (node (node (lf 15369281699) (lf 963872585442574394) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489704943750) (lf 1022424877887946778) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893027) (lf 1153025970023153712) (lf 893027) (lf 893027)) (lf 3490127)) (node (node (lf 95119232770189) (lf 8855364991469339918380) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523139599) (lf 1022425980218163268) (lf 44535523139599) (lf 44535523139599)) (lf 62129454063665) (lf 131950455947269)))) (node (node (node (node (lf 1597575) (lf 15033680007) (lf 1597575) (lf 1597575)) (node (lf 26941189316623) (lf 9371783754641110941742) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 140753059471464) (lf 44535523156041) (lf 44535523156041)) (lf 8892402629997261095088)) (node (node (lf 774698310208405636) (lf 123157785665594) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772796967) (lf 1080987069562355788) (lf 31339772796967) (lf 31339772796967)) (node (lf 1663131) (lf 1153002877996924942) (lf 1663131) (lf 1663131)) (lf 14020088513050675347548)) (node (node (lf 12550627467) (lf 1144040758115811430) (lf 12550627467) (lf 12550627467)) (node (lf 139650796044462) (lf 1022398488803180558) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563297027211302) (lf 8117360110635189665818) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309861)) (node (node (lf 3825541157) (lf 1080977170870698062) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 1022418281623388198) (lf 15638077641) (lf 15638077641)) (node (lf 1071986468854513834) (lf 8560280143281303289912) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3539303))) (node (node (node (lf 1613957) (lf 783720902222528556) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651750) (lf 8855464071760653877294) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353681) (lf 6789077436038792790028) (lf 132506252353681) (lf 132506252353681)) (lf 16510632114)) (node (node (lf 7600770206283894702214) (lf 1135019265209892940) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 94905178124558541550665754) (lf 1117015866715603022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2089185) (lf 7010456383720266088468) (lf 2089185) (lf 2089185)) (lf 1720444884832075838)) (node (node (lf 761917) (lf 123156846329900) (lf 761917) (lf 761917)) (node (lf 4765294659) (lf 1022408384810631188) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 7010555471708161441828) (lf 66528037642343) (lf 66528037642343)) (lf 3424567)) (node (node (lf 3154485291) (lf 139653010407550) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140421) (lf 1022438073504071728) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484325) (lf 8560280145480326545468) (lf 16980484325) (lf 16980484325)) (lf 3359091))) (node (node (node (lf 1646727) (lf 918829990421299246) (lf 1646727) (lf 1646727)) (node (lf 132503030849705) (lf 125359358771254) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 7010555458514021908492) (lf 1761367) (lf 1761367)) (lf 16712130791)) (node (node (lf 12013723795) (lf 125359358771205) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1135039062526099568) (lf 1548349) (lf 1548349)) (node (lf 15101305049) (lf 7674692292762348781588) (lf 15101305049) (lf 15101305049)) (lf 141304224751841)) (node (node (lf 12013854883) (lf 102265185058870) (lf 12013854883) (lf 12013854883)) (node (lf 47834057990211) (lf 1022424877619511318) (lf 47834057990211) (lf 47834057990211)) (node (lf 136905372803301) (lf 1153035864956862502) (lf 136905372803301) (lf 136905372803301)) (lf 3227973)) (node (node (lf 26941055131685) (lf 7527055302971760164908) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 1022425979681292348) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449731119) (lf 1153042465382170712) (lf 7449731119) (lf 7449731119)) (lf 3359103))) (node (node (node (lf 10403029131) (lf 102263507337270) (lf 10403029131) (lf 10403029131)) (node (lf 12550824083) (lf 1008923976758116410) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270018969750) (lf 8117414146134136815628) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 136905775456473)) (node (node (lf 963857191810515078) (lf 1035953267681312868) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 1022399588180606988) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 1153012774138593302) (lf 1859747) (lf 1859747)) (lf 3260681)) (node (node (lf 1368103) (lf 1080966175754420282) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 1022438072027676698) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 1153030368069730352) (lf 909411) (lf 909411)) (lf 3424599)) (node (node (lf 130304007577765) (lf 1035951071141085228) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920481182758518798) (lf 1044959921273897028) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 13577312605488510795824) (lf 94568604295212))))) (node (node (node (node (node (lf 155655) (lf 102265185673274) (lf 155655) (lf 155655)) (node (lf 130303739076749) (lf 9371972904725949218860) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858267791) (lf 1044959921408114758) (lf 114912858267791) (lf 114912858267791)) (lf 132507191877809)) (node (node (lf 13624270987) (lf 125353251864630) (lf 13624270987) (lf 13624270987)) (node (lf 12685041813) (lf 1135030263882940474) (lf 12685041813) (lf 12685041813)) (node (lf 16711885015) (lf 1153025967607234572) (lf 16711885015) (lf 16711885015)) (lf 141303956054201)) (node (node (lf 14563877013) (lf 1117018059967332359) (lf 14563877013) (lf 14563877013)) (node (lf 8523341879) (lf 1022413881831981068) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076771388835266596) (lf 7010609507207108591638) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211535)) (node (node (lf 127005338427555) (lf 963882481047224396) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 1022418281489170468) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 7010609525898806263864) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342681))) (node (node (node (lf 1597587) (lf 126454441484390) (lf 1597587) (lf 1597587)) (node (lf 97318524510375) (lf 8486421103894734667822) (lf 97318524510375) (lf 97318524510375)) (node (lf 1513271052884082760) (lf 6051198665889813790732) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 958563)) (node (node (lf 1171471) (lf 1135009369605242938) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 8855464088253328293964) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305037) (lf 6936768483318561112078) (lf 15101305037) (lf 15101305037)) (lf 141304224653533)) (node (node (lf 761883) (lf 1144046255808168048) (lf 761883) (lf 761883)) (node (lf 4228358193) (lf 1022420479036063758) (lf 4228358193) (lf 4228358193)) (node (lf 131407143297191) (lf 7010609509406131847194) (lf 131407143297191) (lf 131407143297191)) (lf 3309863)) (node (node (lf 11342766245) (lf 1026938373388664918) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 1022431475763118118) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 7969849227131725791292) (lf 7584194605) (lf 7584194605)) (lf 3359083))) (node (node (node (lf 581639) (lf 963864887183458348) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 9150620984139798331438) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 6789095450437302304780) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8523817079)) (node (node (lf 14026940559) (lf 1026933971449659397) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559963) (lf 1080987070233444438) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114603679) (lf 1153012774004375572) (lf 17114603679) (lf 17114603679)) (lf 17114783983)) (node (node (lf 10671579279) (lf 1135001674701570092) (lf 10671579279) (lf 10671579279)) (node (lf 1613893) (lf 1022425976996937748) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 1153025969217847332) (lf 66527500738601) (lf 66527500738601)) (lf 3440955)) (node (node (lf 11745468587) (lf 1144039660281905252) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 1022424879901212728) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 1153040264614051902) (lf 15906480301) (lf 15906480301)) (lf 3424633))) (node (node (node (lf 1253521) (lf 123156980359214) (lf 1253521) (lf 1253521)) (node (lf 1080961229026328744) (lf 139653010145334) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12618104419557713788998) (lf 6936804511016068513804) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1144050661371723990)) (node (node (lf 10268876947) (lf 126458870685798) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860077) (lf 8855473108646722584676) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821457) (lf 8117459186528457113620) (lf 17248821457) (lf 17248821457)) (lf 1157564759124410592)) (node (node (lf 55528357437477) (lf 125354929586230) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023060679) (lf 140752723296278) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063176) (lf 7305757426680649449520) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260743)) (node (node (lf 90673421238059478307651620) (lf 1080958476085542956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 140752723607612) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718439) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 112160790339660) (lf 548883) (lf 548883)) (node (lf 8707655931444491223180) (lf 9372080991117006307372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 1044959922079203408) (lf 113813078204559) (lf 113813078204559)) (lf 132507057660081)) (node (node (lf 1155085) (lf 138547391594550) (lf 1155085) (lf 1155085)) (node (lf 12416491669) (lf 9372026955618059157562) (lf 12416491669) (lf 12416491669)) (node (lf 15101272217) (lf 8117504218126684389388) (lf 15101272217) (lf 15101272217)) (lf 1153058410315055288)) (node (node (lf 1270046982567772170) (lf 1144039658738401380) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 69823216705583) (lf 1022424876948422668) (lf 69823216705583) (lf 69823216705583)) (node (lf 1062977070778040484) (lf 1153025968278323222) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3162391)) (node (node (lf 1035923583082487942) (lf 1080976071359070284) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399367) (lf 1022425978070679588) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 7674701319752812838968) (lf 1941675) (lf 1941675)) (lf 3424613))) (node (node (node (lf 106501) (lf 138549069316101) (lf 106501) (lf 106501)) (node (lf 105015240155279) (lf 1026943872020545582) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353743) (lf 7010429357724455305228) (lf 132506252353743) (lf 132506252353743)) (lf 974899)) (node (node (lf 1216014783430647814) (lf 123158993608780) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3825655849) (lf 8855473095452583051340) (lf 3825655849) (lf 3825655849)) (node (lf 16980353229) (lf 1153025967741452302) (lf 16980353229) (lf 16980353229)) (lf 140754468831420)) (node (node (lf 6241345549) (lf 1144052852877934716) (lf 6241345549) (lf 6241345549)) (node (lf 516145) (lf 1022435872199081998) (lf 516145) (lf 516145)) (node (lf 8781695141208057757862) (lf 1153024869035114522) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522861)) (node (node (lf 11879653541) (lf 1135024764445753430) (lf 11879653541) (lf 11879653541)) (node (lf 1695947) (lf 140752723427366) (lf 1695947) (lf 1695947)) (node (lf 8389501005) (lf 1153029269363392572) (lf 8389501005) (lf 8389501005)) (lf 3285391))) (node (node (node (lf 1630343) (lf 1080958477495304236) (lf 1630343) (lf 1630343)) (node (lf 3288703017) (lf 9372080992216517935150) (lf 3288703017) (lf 3288703017)) (node (lf 14564237461) (lf 8117261023746805940236) (lf 14564237461) (lf 14564237461)) (lf 8523800679)) (node (node (lf 936845489248256140) (lf 1144027564110495822) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015911276699) (lf 1080989269927788644) (lf 105015911276699) (lf 105015911276699)) (node (lf 2089167) (lf 8117360107336654782484) (lf 2089167) (lf 2089167)) (lf 141304359002361)) (node (node (lf 12819095703) (lf 918829992099020846) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 1044959918052671508) (lf 13758931139) (lf 13758931139)) (node (lf 108807751456828358694338600) (lf 6936804525309719674918) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375425)) (node (node (lf 11745452195) (lf 1144040759793533030) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082885) (lf 1022435875017654328) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211023) (lf 1153035866970128452) (lf 7584211023) (lf 7584211023)) (lf 3219847))) (node (node (node (lf 1646745) (lf 1035923580733145134) (lf 1646745) (lf 1646745)) (node (lf 1080961228892078224) (lf 1144046255204073526) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14564384919) (lf 7969822179145682452492) (lf 14564384919) (lf 14564384919)) (lf 13872496543863466164312)) (node (node (lf 47832446984211) (lf 138553498501127) (lf 47832446984211) (lf 47832446984211)) (node (lf 1024061) (lf 9372063007504822370404) (lf 1024061) (lf 1024061)) (node (lf 141302345441489) (lf 8560280123490093989908) (lf 141302345441489) (lf 141302345441489)) (lf 3162371)) (node (node (lf 10773348923201055662084) (lf 138549069316150) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8486430125394151096454) (lf 1022418280818081818) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579047833768) (lf 7231979457584931782704) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490125)) (node (node (lf 97318390292645) (lf 9371783753541599313964) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1044959920871243838) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718383) (lf 113258757996549)))) (node (node (node (node (lf 1335429) (lf 15033679877) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 7527109347266800336942) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 140752723837016) (lf 131405532684431) (lf 131405532684431)) (lf 141303419117745)) (node (node (lf 112709673787531) (lf 139647037456438) (lf 112709673787531) (lf 112709673787531)) (node (lf 101167016476820) (lf 1008923977966075980) (lf 101167016476820) (lf 101167016476820)) (node (lf 1810635) (lf 1153042460281896972) (lf 1810635) (lf 1810635)) (lf 1040507)) (node (node (lf 10671579275) (lf 1117019160351539302) (lf 10671579275) (lf 10671579275)) (node (lf 140200551866527) (lf 1022438071088152588) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273252903) (lf 1153012774407028762) (lf 57731273252903) (lf 57731273252903)) (lf 3178789)) (node (node (lf 3288670247) (lf 963883580558852174) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 1044959919126413348) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 1153029269094957112) (lf 1859787) (lf 1859787)) (lf 3408231))) (node (node (node (lf 1155205) (lf 139648581017726) (lf 1155205) (lf 1155205)) (node (lf 105015105904783) (lf 1135030263077634094) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085556881) (lf 8559955859918876213260) (lf 123709085556881) (lf 123709085556881)) (lf 2023651)) (node (node (lf 113811198697611) (lf 1035940073541779532) (lf 113811198697611) (lf 113811198697611)) (node (lf 136351858360472) (lf 1008923978100293710) (lf 136351858360472) (lf 136351858360472)) (node (lf 16980353229) (lf 1153003977911222292) (lf 16980353229) (lf 16980353229)) (lf 1720444884832141422)) (node (node (lf 761877) (lf 918828892587393068) (lf 761877) (lf 761877)) (node (lf 466993) (lf 1022399588717477908) (lf 466993) (lf 466993)) (node (lf 66527500755045) (lf 1153042461221421082) (lf 66527500755045) (lf 66527500755045)) (lf 3211569)) (node (node (lf 15637815465) (lf 131956429013104) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 1022424879364341808) (lf 1679437) (lf 1679437)) (node (lf 16980517101) (lf 1153035866433257532) (lf 16980517101) (lf 16980517101)) (lf 3457393))) (node (node (node (lf 1187975) (lf 1144008872412823596) (lf 1187975) (lf 1187975)) (node (lf 97318524526761) (lf 123159127375926) (lf 97318524526761) (lf 97318524526761)) (node (lf 14765719700) (lf 1153012773467504652) (lf 14765719700) (lf 14765719700)) (lf 7986798647)) (node (node (lf 10403094675) (lf 1080981567373705302) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844155546) (lf 1080990369439416422) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 17114521759) (lf 8117396136133673811988) (lf 17114521759) (lf 17114521759)) (lf 141304358969569)) (node (node (lf 11208532131) (lf 1116988375703683118) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 1022418280549646358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 7231979452087373643814) (lf 136905372803303) (lf 136905372803303)) (lf 3522881)) (node (node (lf 12550758539) (lf 1135043456143425656) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 855787289937690684) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 1153049061244076102) (lf 7449927727) (lf 7449927727)) (lf 3441021))) (node (node (node (lf 1006739467) (lf 1135002772535476270) (lf 1006739467) (lf 1006739467)) (node (lf 1466531) (lf 9371864826031473524794) (lf 1466531) (lf 1466531)) (node (lf 14430036119) (lf 7305757406889440149516) (lf 14430036119) (lf 14430036119)) (lf 141303956300009)) (node (node (lf 7895918115861830975622) (lf 139653010145287) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100906021037) (lf 9372081023002843512934) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876195) (lf 1153006177068728342) (lf 1876195) (lf 1876195)) (lf 3178761)) (node (node (lf 11611218085) (lf 123157785854010) (lf 11611218085) (lf 11611218085)) (node (lf 1646665) (lf 1022425977399590938) (lf 1646665) (lf 1646665)) (node (lf 1007725) (lf 7674728336952530599984) (lf 1007725) (lf 1007725)) (lf 3211601)) (node (node (lf 103915460059277) (lf 9371873825534146887724) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523106831) (lf 1022431477776384068) (lf 44535523106831) (lf 44535523106831)) (lf 13577312605488510992464) (lf 136348368306183)))) (node (node (node (node (lf 1204363) (lf 125354929586181) (lf 1204363) (lf 1204363)) (node (lf 34637904994319) (lf 7600977388355065577518) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 5460875833932270125068) (lf 62127843434573) (lf 62127843434573)) (lf 9445818464107209818288)) (node (node (lf 918813498284261508) (lf 1026922978548154426) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638441930791) (lf 1117015866581385292) (lf 34638441930791) (lf 34638441930791)) (node (lf 14765605018) (lf 1153003977508569102) (lf 14765605018) (lf 14765605018)) (lf 14020088513050675347516)) (node (node (lf 837756402512576650) (lf 1144040758250029158) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139650796044446) (lf 1022401787338113038) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407277777095) (lf 1153018271965249562) (lf 131407277777095) (lf 131407277777095)) (lf 3326245)) (node (node (lf 7046766629) (lf 1117005967889727566) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 1022420480646676518) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1153042463234687032) (lf 1941613) (lf 1941613)) (lf 3211625))) (node (node (node (lf 1105927) (lf 94566925910060) (lf 1105927) (lf 1105927)) (node (lf 8781442908838841073806) (lf 9150611976940543574062) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609906966728) (lf 6936651388628737638412) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8389599349)) (node (node (lf 7600842263877932630150) (lf 1144026464464650316) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550600218) (lf 1135030265225117774) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843359) (lf 7674539170375017906196) (lf 1843359) (lf 1843359)) (lf 14093884496544902529086)) (node (node (lf 6241296397) (lf 1026915283644481580) (lf 6241296397) (lf 6241296397)) (node (lf 13356277955) (lf 1022413882368851988) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243913) (lf 1153018272636338212) (lf 62129454243913) (lf 62129454243913)) (lf 3473719)) (node (node (lf 3020251171) (lf 1035953269224816740) (lf 3020251171) (lf 3020251171)) (node (lf 44535388872717) (lf 1044959919931719728) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 1153042463503122492) (lf 15906676941) (lf 15906676941)) (lf 3424627))) (node (node (node (lf 1187973) (lf 918829990555516974) (lf 1187973) (lf 1187973)) (node (lf 132503030849681) (lf 126458870415414) (lf 132503030849681) (lf 132503030849681)) (node (lf 48934106587159) (lf 7231916387398939181068) (lf 48934106587159) (lf 48934106587159)) (lf 16712130775)) (node (node (lf 12013756563) (lf 125359359041636) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 1144046261780856944) (lf 4094124077) (lf 4094124077)) (node (lf 15101305041) (lf 8117414150532183326740) (lf 15101305041) (lf 15101305041)) (lf 141304224686305)) (node (node (lf 12013887651) (lf 112160789856310) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 1022425977131155478) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 7674674293757002055728) (lf 136904835899593) (lf 136904835899593)) (lf 3260741)) (node (node (lf 33538393350181) (lf 1008901985585709100) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323533) (lf 1022431477239513148) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 1153049062720471132) (lf 16175194343) (lf 16175194343)) (lf 3383707))) (node (node (node (lf 11476770955) (lf 102258474139655) (lf 11476770955) (lf 11476770955)) (node (lf 12685090995) (lf 1026943872825851962) (lf 12685090995) (lf 12685090995)) (node (lf 1777753) (lf 8560136003903971360780) (lf 1777753) (lf 1777753)) (lf 136905775456441)) (node (node (lf 10268893333) (lf 1080989263820882020) (lf 10268893333) (lf 10268893333)) (node (lf 4228341815) (lf 1022401787203895308) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 1153018271696814102) (lf 1876069) (lf 1876069)) (lf 3293449)) (node (node (lf 56628540203047) (lf 1116994972773449786) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 1044959918455324698) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 8117504237917893689392) (lf 909387) (lf 909387)) (lf 3178841)) (node (node (lf 103915728511117) (lf 1080987067414872108) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920480632667160590) (lf 140752723673156) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 141303419363561) (lf 95668115906606))))) (node (node (node (node (node (lf 155659) (lf 102265185689658) (lf 155659) (lf 155659)) (node (lf 130304812884109) (lf 9371981911925203976236) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040730831) (lf 140752723689542) (lf 16040730831) (lf 16040730831)) (lf 141303419347177)) (node (node (lf 11476885643) (lf 126452763508790) (lf 11476885643) (lf 11476885643)) (node (lf 12013838485) (lf 1144037463137697850) (lf 12013838485) (lf 12013838485)) (node (lf 136904298930391) (lf 1153029266142167052) (lf 136904298930391) (lf 136904298930391)) (lf 136904835801273)) (node (node (lf 14564139161) (lf 1135032459349426276) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 1022418279878557708) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132933) (lf 8117414151631694954518) (lf 130307766132933) (lf 130307766132933)) (lf 3244303)) (node (node (lf 783718705347707014) (lf 123158993813580) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047094345) (lf 1022420480512458788) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 7674692312553558081592) (lf 1958125) (lf 1958125)) (lf 3318163))) (node (node (node (lf 1597603) (lf 126454441500774) (lf 1597603) (lf 1597603)) (node (lf 97318524510351) (lf 9150503890549486485550) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085573325) (lf 6493920523659648335884) (lf 123709085573325) (lf 123709085573325)) (lf 958547)) (node (node (lf 1215997189164187654) (lf 1144016568860000314) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93696104730989123407855638) (lf 9150611993433217990732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 1153022669206519822) (lf 16980386013) (lf 16980386013)) (lf 141304224653501)) (node (node (lf 1812111373) (lf 1135043454465704056) (lf 1812111373) (lf 1812111373)) (node (lf 516157) (lf 1022421578547707918) (lf 516157) (lf 516157)) (node (lf 135805189808295) (lf 7305757414586021543962) (lf 135805189808295) (lf 135805189808295)) (lf 3375405)) (node (node (lf 11879653543) (lf 1035945572643422294) (lf 11879653543) (lf 11879653543)) (node (lf 1679563) (lf 1022435873809694758) (lf 1679563) (lf 1679563)) (node (lf 8389501029) (lf 8117423179721670639676) (lf 8389501029) (lf 8389501029)) (lf 3391851))) (node (node (node (lf 1171591) (lf 123156846125100) (lf 1171591) (lf 1171591)) (node (lf 3288719405) (lf 9371981913024715604014) (lf 3288719405) (lf 3288719405)) (node (lf 8855446076609772716176) (lf 6936669403027247153164) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8121147495)) (node (node (lf 11879456909) (lf 1026933973664432206) (lf 11879456909) (lf 11879456909)) (node (lf 103916399648923) (lf 1135030265761988694) (lf 103916399648923) (lf 103916399648923)) (node (lf 1761487) (lf 6789194534027151147028) (lf 1761487) (lf 1761487)) (lf 17114783935)) (node (node (lf 12819095707) (lf 1144008873956327468) (lf 12819095707) (lf 12819095707)) (node (lf 11953832472922519257092) (lf 1022431474555158548) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642313) (lf 1153035864822644772) (lf 66528037642313) (lf 66528037642313)) (lf 3473723)) (node (node (lf 11611234467) (lf 1080990365010231398) (lf 11611234467) (lf 11611234467)) (node (lf 100344827885064449117683724) (lf 891813887933464632) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007367613317292) (lf 8560280146579838173246) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3449251))) (node (node (node (lf 1384593) (lf 1026916379263352837) (lf 1384593) (lf 1384593)) (node (lf 8855234388183685070992) (lf 1144039658134208566) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104419557713788950) (lf 7010591487311040937996) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2039929)) (node (node (lf 1220755) (lf 131956428808304) (lf 1220755) (lf 1220755)) (node (lf 8389107771) (lf 9371981942711529554020) (lf 8389107771) (lf 8389107771)) (node (lf 123709890961617) (lf 1153030366190682132) (lf 123709890961617) (lf 123709890961617)) (lf 1157564759124345056)) (node (node (lf 10773096719422698307588) (lf 126454441230390) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127007486173379) (lf 1022407285701640218) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052579048063144) (lf 7674692308155511570480) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342663)) (node (node (lf 90673421238059478307651596) (lf 1144008871808253996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 1022424880303865918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040911055) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113260301500421) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 837765192095285294) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893197967) (lf 140752723771472) (lf 13893197967) (lf 13893197967)) (lf 141303419314385)) (node (node (lf 5167751181) (lf 139646432886789) (lf 5167751181) (lf 5167751181)) (node (lf 12684927125) (lf 9372062984415078187066) (lf 12684927125) (lf 12684927125)) (node (lf 16711885001) (lf 8560226075896518934540) (lf 16711885001) (lf 16711885001)) (lf 1121531562716496056)) (node (node (lf 102815008776339) (lf 1080990363332509798) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216672815) (lf 1022425976460066828) (lf 69823216672815) (lf 69823216672815)) (node (lf 1044961022799544484) (lf 1153035863883120662) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3227927)) (node (node (lf 1035923583015338118) (lf 1117004868378099788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270279) (lf 1022431475628900388) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 8117423177522647384120) (lf 1958115) (lf 1958115)) (lf 3457381))) (node (node (node (lf 172037) (lf 138549069389948) (lf 172037) (lf 172037)) (node (lf 131404458762415) (lf 1035951071275302958) (lf 131404458762415) (lf 131404458762415)) (node (lf 132505178595473) (lf 7305577262904345001996) (lf 132505178595473) (lf 132505178595473)) (lf 811091)) (node (node (lf 96216999387275) (lf 123158993625164) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639543) (lf 9150621000632472748108) (lf 8120639543) (lf 8120639543)) (node (lf 15101305037) (lf 1153030365788028942) (lf 15101305037) (lf 15101305037)) (lf 140754468700348)) (node (node (lf 6241624091) (lf 783720903766032428) (lf 6241624091) (lf 6241624091)) (node (lf 4094107697) (lf 1022438071222370318) (lf 4094107697) (lf 4094107697)) (node (lf 9076870067985174806694) (lf 1153025968546758682) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440943)) (node (node (lf 12416524453) (lf 1144031963700510806) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 1022418282294476848) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 8117459208518689669180) (lf 8389500973) (lf 8389500973)) (lf 3375473))) (node (node (node (lf 598023) (lf 1116987274514333740) (lf 598023) (lf 598023)) (node (lf 7583703085) (lf 123157785034806) (lf 7583703085) (lf 7583703085)) (node (lf 14832672917) (lf 1153006176397639692) (lf 14832672917) (lf 14832672917)) (lf 8523800663)) (node (node (lf 1812127763) (lf 123159664697430) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 1117018066946818148) (lf 105015911211163) (lf 105015911211163)) (node (lf 1695903) (lf 1153018271562596372) (lf 1695903) (lf 1695903)) (lf 141304359002353)) (node (node (lf 12819095695) (lf 123156980547630) (lf 12819095695) (lf 12819095695)) (node (lf 15369543875) (lf 140752723279892) (lf 15369543875) (lf 15369543875)) (node (lf 108807751488355205353373736) (lf 7674674288259443916838) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408193)) (node (node (lf 12550791339) (lf 1117024659587399792) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 1022438074040942648) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 1153042464039993412) (lf 7584210991) (lf 7584210991)) (lf 3375485))) (node (node (node (lf 1646761) (lf 1080959577006932014) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 1144050653250650166) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 8117396131735627300876) (lf 135804250415303) (lf 135804250415303)) (lf 13872496543863466164280)) (node (node (lf 1252030384766599174) (lf 138553498591356) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8389107757) (lf 9372081021903331885156) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214430691536) (lf 1153042460818767892) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3416479)) (node (node (lf 11611185315) (lf 139648580960310) (lf 11611185315) (lf 11611185315)) (node (lf 8486466154191170060422) (lf 1022420479841370138) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052578913616040) (lf 7674701315354766327856) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359055)) (node (node (lf 103915728511147) (lf 1008918478260371500) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898083468) (lf 140750239850558) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040714415) (lf 125353386082309)))) (node (node (node (node (lf 1138823) (lf 15033680005) (lf 1138823) (lf 1138823)) (node (lf 26941189349391) (lf 1008908582789791790) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781587041621250719886) (lf 1044959922884509788) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 9445818464107210014928)) (node (node (lf 112711552835723) (lf 918836587491065914) (lf 112711552835723) (lf 112711552835723)) (node (lf 103366039732372) (lf 1026943874033811532) (lf 103366039732372) (lf 103366039732372)) (node (lf 1810587) (lf 1153049057351761932) (lf 1810587) (lf 1810587)) (lf 1007675)) (node (node (lf 12550660251) (lf 1117019159478976519) (lf 12550660251) (lf 12550660251)) (node (lf 140200551768223) (lf 1044959917515800588) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798918) (lf 6789194537325686030362) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195173)) (node (node (lf 3825541159) (lf 123159128031310) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 140752723410980) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 1153035866164822072) (lf 1859755) (lf 1859755)) (lf 3424615))) (node (node (node (lf 1220741) (lf 139648581034110) (lf 1220741) (lf 1220741)) (node (lf 105015105872015) (lf 1144037462332391470) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579089) (lf 1153002877862707212) (lf 132505178579089) (lf 132505178579089)) (lf 2023603)) (node (node (lf 113811198828687) (lf 1080976069681348684) (lf 113811198828687) (lf 113811198828687)) (node (lf 1531963) (lf 1026943874168029262) (lf 1531963) (lf 1531963)) (node (lf 1843415) (lf 6493947549655459119124) (lf 1843415) (lf 1843415)) (lf 14093884496544902529086)) (node (node (lf 499725) (lf 927836091842150444) (lf 499725) (lf 499725)) (node (lf 1441185969646010416) (lf 1022401787740766228) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 57731273498697) (lf 1153049058291286042) (lf 57731273498697) (lf 57731273498697)) (lf 3309873)) (node (node (lf 15637881001) (lf 136354475524216) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 1022425978875985968) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 8117540273311982485564) (lf 16175177933) (lf 16175177933)) (lf 3482023))) (node (node (node (lf 1253511) (lf 95666437537838) (lf 1253511) (lf 1253511)) (node (lf 97318524526737) (lf 123159664312374) (lf 97318524526737) (lf 97318524526737)) (node (lf 14497120404) (lf 6789194529629104635916) (lf 14497120404) (lf 14497120404)) (lf 7986667575)) (node (node (lf 12013707411) (lf 1135024762768031830) (lf 12013707411) (lf 12013707411)) (node (lf 846779546229620890) (lf 1135033564967960678) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 17114456223) (lf 1153022669609173012) (lf 17114456223) (lf 17114456223)) (lf 141304358904033)) (node (node (lf 11476967587) (lf 1135002774213197870) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1022420479572934678) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 7674701309857208188966) (lf 132506789404873) (lf 132506789404873)) (lf 3547567)) (node (node (lf 6862972516324592599178) (lf 1144050655398183032) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323589) (lf 1022421581634715708) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 1153042464845299792) (lf 8523735119) (lf 8523735119)) (lf 3473789))) (node (node (node (lf 1812062219) (lf 1144009971790233646) (lf 1812062219) (lf 1812062219)) (node (lf 1466515) (lf 1008919578711539770) (lf 1466515) (lf 1466515)) (node (lf 16577650839) (lf 7674692288364302270476) (lf 16577650839) (lf 16577650839)) (lf 141303956299993)) (node (node (lf 963853893275631750) (lf 139653010219134) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16980091053) (lf 1022395190134030348) (lf 16980091053) (lf 16980091053)) (node (lf 1892579) (lf 6936723451720333836310) (lf 1892579) (lf 1892579)) (lf 3211529)) (node (node (lf 15369347237) (lf 1026922980225876026) (lf 15369347237) (lf 15369347237)) (node (lf 4899528773) (lf 1022431474957811738) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 8117450194722365145136) (lf 893003) (lf 893003)) (lf 3244369)) (node (node (lf 103915728511141) (lf 1008923975818592300) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920481182758551622) (lf 1022435875822960708) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 13577312605488510992432) (lf 139646903238663)))) (node (node (node (node (lf 1335435) (lf 125354929856612) (lf 1335435) (lf 1335435)) (node (lf 25841409253391) (lf 7896125293534955274286) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513254010252525640) (lf 6936615359831718608908) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 9445818464106941382832)) (node (node (lf 7527046280383705464964) (lf 1035930177802911802) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638441930775) (lf 1135030265090900044) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810525) (lf 1153006176531857422) (lf 1810525) (lf 1810525)) (lf 14020088513050675216444)) (node (node (lf 221205) (lf 1135039056419192944) (lf 221205) (lf 221205)) (node (lf 1144019321196232862) (lf 1022408384407977998) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805324288199) (lf 6936804518712649908250) (lf 135805324288199) (lf 135805324288199)) (lf 3162407)) (node (node (lf 3825606697) (lf 1135020366399242318) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 1022421580158320678) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 7231979464182001549372) (lf 7584194661) (lf 7584194661)) (lf 3228009))) (node (node (node (lf 122887) (lf 837764097616855084) (lf 122887) (lf 122887)) (node (lf 8781505959783715651726) (lf 9298185929530488422446) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8265082710607389065360) (lf 7010438364923710062604) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8121131109)) (node (node (lf 7600842271574581174406) (lf 963883579015348302) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 94905178115550791936065562) (lf 1144037464479875150) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101255887) (lf 8117261028144852451348) (lf 15101255887) (lf 15101255887)) (lf 17249067255)) (node (node (lf 105014032031895) (lf 1035922482899238956) (lf 105014032031895) (lf 105014032031895)) (node (lf 13624713411) (lf 1022418280415428628) (lf 13624713411) (lf 13624713411)) (node (lf 66527500754985) (lf 1153022670682914852) (lf 66527500754985) (lf 66527500754985)) (lf 3522871)) (node (node (lf 3959791659) (lf 1080989265498603620) (lf 3959791659) (lf 3959791659)) (node (lf 59929625501773) (lf 140752723509296) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906676909) (lf 1153029269497610302) (lf 15906676909) (lf 15906676909)) (lf 3252619))) (node (node (node (lf 1253509) (lf 927837189676056622) (lf 1253509) (lf 1253509)) (node (lf 132503030833321) (lf 131956428636214) (lf 132503030833321) (lf 132503030833321)) (node (lf 65426915254343) (lf 7674638245168773726220) (lf 65426915254343) (lf 65426915254343)) (lf 17114783975)) (node (node (lf 801725406134829203) (lf 125359358771207) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 499771) (lf 1135043460572610680) (lf 499771) (lf 499771)) (node (lf 17248821469) (lf 1153024868632461332) (lf 17248821469) (lf 17248821469)) (lf 141303956250849)) (node (node (lf 8338730055520019054755) (lf 113260301500470) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 1022431474689376278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 8117396151526836600880) (lf 136904835899561) (lf 136904835899561)) (lf 3342661)) (node (node (lf 26941055082509) (lf 8412499018511429255212) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1022435875286089788) (lf 121509793800333) (lf 121509793800333)) (lf 17114734831) (lf 3408255))) (node (node (node (lf 13624254603) (lf 117656670355510) (lf 13624254603) (lf 13624254603)) (node (lf 12416606373) (lf 1035951072080609338) (lf 12416606373) (lf 12416606373)) (node (lf 189121973370952) (lf 1153024868095590412) (lf 189121973370952) (lf 189121973370952)) (lf 136905775325369)) (node (node (lf 12416393367) (lf 1080989263955099748) (lf 12416393367) (lf 12416393367)) (node (lf 4228341807) (lf 1022407284762116108) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 6936804516513626652694) (lf 57731139018789) (lf 57731139018789)) (lf 3326217)) (node (node (lf 88858040197222780681601030) (lf 1135009371282964538) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 140752723329050) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 1153035865627951152) (lf 909355) (lf 909355)) (lf 3211609)) (node (node (lf 130304812916909) (lf 1117015864433901612) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300615) (lf 1022431477910601798) (lf 114912858300615) (lf 114912858300615)) (lf 132507192074417) (lf 95668115922990))))))
set_option maxRecDepth 524288 in
private def p30419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19540be85190f2a1e5c3e987c70e861cbc7a68f4510a2146e123851a9e9b21d402e8035007201841228263044606e40e1821105e222927a5c5930c393d2639887469c27384c31948bb860e22ec32c892a9e8b00d401c820d042606e40e482db114a3bcc4464487890e00e45cb848700763d1c4838bfd09fe306a6cac1931755235e113822d05b123262f0842d0c2d22ee17d830712561f962ef86ca8f33177429547739a7e13fc6ca4487890e24ac32c85df0d12185c27088ea8d7b38343a64487890e23242f08617085a23aa28dc1bb0445121e47585d70d2a00ec7a3890709e2121c2ee85e3123221d432683070d7a1f8c3db87990a36122c344451b9e9222340be851a890f23ac2eb86950c2e106421988bb0742121c1fb87730f121f9424586890c863d1435e448786ae3d243448529090e235a7a4c65b0cba235e48c835d11ad3d1e27a855b0a153d16182888c8f1f1edc3c74f438916115a7a0c5d10a2d1be63df86f900a13cfe2118f1d9e3a014279ec27114c93c960288f2502cd3cee32085a709e20a54149816105b6140c34e8f398f1a1f1c3ea4f378452062279ac77d0e1b1f2c386470b8f9a1c2a799c35d15b13cc608080f29e5f10ec038473b8f8e1cea3dec7c70f7a18ca3c0c7bf0f011c0e3e587029e5b3c043a34f2b8eea1c063e687009e53237447080709e4f01440b48f258e2e1bda791c4810df7014437d87829e3b3c7437c4f21870a12042128f1f8f023c763df87769e37011c12147198e0e1efc38c4f19921224340384f17818a01c26f1cde3066d3c5608380709e270964788c5e3047d3c3e19e84509d4317b47504f0d8cbe17943654f0b8d2e0c2c75b4f0989561aaa3bdc7c70ef53c1e08381b31e0b032c0384f038eae1d22780c7b70f31399e34b830b1ccd3bfe137863a9dfb1f6c3a08efb8d2a1adc31682b89df31f743ed86b49def0b9c6f54ef59c1a1f3a779c69705fa399a778c0cb088e3bbe037826c9ddb0d746034eeb9d1e166a774c5a51cf91dbe3e787dd0edd39ae2798e6a9dcf19342e886b49dcb030c05d4ee38b2a1272770c35d0a2d3b7e1a983e509c2114276ec429082d3b6e1cb80709db30e9c254849c9d2f3b4c16b849d04f23a5a76bc5b50dd13b5637d80509da7166424e4ed18b6e185a767c5cb0d691ea63d485849d9b16e4756c3ad1d593b2e349864f0d711bbe37787d09d9310742fd4ec78c821bce37987cf0d393b160e7859a9d8718dc16c4ec186a60f9235dc6950d753afe0ea811b05ad3af62eb86ba9d771f443e9874e9d7317847214eb78ca21ae275ac0d901f53ace2e58eb18ca21ad2134c11705ad0996134806704c93abe2ec86950ca20c3c35b4ead8bc2166a1d5c3af075600a2755c6950d363aa63998ea78d2a19342e886b69d4b13cc28d4ea387463a0a750c3130d953a7e0d581a50a193a7627b84fb03111e9637987a50b093a6e35185850f9e1f743d24e9784f60ecc74b4e998112046474bc3b100513a561d483a500513a4e12785f69d2339bc3f04e8f89f213ec0144e8d8c9e1ad23b5c7b70ed53a2e2d2841d0742023c1e44e89821e044c0144e878fa21f4c3d84e859bc21eba741c5c51c853a062e58e7f8d2a1ada73ec24f0bf539ee0e78e649cf313d42dd850c9cef338c0988c849ceb073c11f47339cc21f6a378c6f10e6539ce19782a49ce31cbc737c7c70f2d39b60e18222849306ec12482228f4f1e9c2c24e6b86ba146a734c0c704d5399e13882b89ccb045c16c46b58d2a1ad2731c4b10d5539863ee87ce8e631edc3984e5f830e17a40c546fb8f5a1bea72ec33d06d9396e02581a70452061a04dc03503fa026a06bc0d70c75396613982d09caf178c051809b0b6e01fc0e8859a9cab11ac31d4e53806e040c0384e518a460e44718452589ee14942cd4e4f82aa05e2726c04d06820e8c1b54e4b85ca37aa724c4f509f20d52723c1a7034a082a205c40b06820daa119c233059e05640eb4e4587160e341f24e438392166a720c107073a38fa718c04b1c6138fe02581a900e138f618c85ed063938ee08e82cf1c73126c2cd4e379c42027471ac1c50b8a38ce1d3859a9c63062c013836e88e711cc31d4e2f8c1e111a716c04d072201c2715c1fd04d938a627b865f0c75389e2e2820a9c4b0b1408e4e238d06184415a806d0ad9388601a809a8e2f1f3438b4e1f834a012c0aa818a8ec31f2c3b04e1d8392084410582d700f6031c04e4e1b8b761ab270cc39b00e1385e2b986a31c2b1f3c37987410f760ae42c086328ae715cc2bc86330572384e3de87c70e8938460f485830795383e0888115005138363ee874088871a541388651058237cc35b443d887a01a42214e0b87420f220f4c5b103d1382634a830d0bb2070c35d8df30579381e13982969c0b13d42854e038b1a1ac2700c70f0f7e1c1a6ffc3a709391d5637887549bfb0e543444dfb84e618ea6fcc6a10af20ae26fbc1771beb13d41a985109bdf1a546fa4deb8d2a37bc37987cf1bd61d0c37787df1beb1ae435d86230ae21a726f5c2bb0c5237aa6f9c7df1be31f4c3a14def8d2a1d043ed82bb0c5a1ae20f4c08f03d137b625586b09bd70af42bc869c9bd30e5c2b647a78fa61e9a6f3c63d0b5a1a726f2c2470bb20c1c19b86b71bc71d346f0c7dd0fb5377e2d782ef0d41159e032806b04d915962b2806f0acd) (ReplayFast.packedGroup 6 0x1d923b1c7bf0f3d1d6e3df875a8e431efc390470f8f7e1c3a3abc7bf0ec51cfe3ab873e8e5b1d5c396476d8f121db23d1c7b70f511e863db87b48f1b1f1c3e2475f8f8e1e323a5c74b0ebd1e1e3a587a28f0b1d2c3c247798e961de23b3c74b0ecd1d663c387a08e6f1e1c39b47258f0e1c9238dc7870e351c7e3e687588e271f34389400f8f96003a37fc7cb0e3d18ce3dd86328b0b1eac2c240518dfe014237ec6fd00a11bde37b80508deb1bd402847498e921d5c3f38e7e9d7b1a5475e42b98d2e0ae2160c69705810aee34b82ba857f1a5c15f469b8d261a6a351c6930d451a8634986a09bcf1a4c6f3450389e2140a282c4f10a0935160238d449e6301247984ee5808e3b923ccc4f70f3120962db88249e2707147894e5f8096397a04dc0c701353a7e27a8e9e9cbb013472e4eb580923ad2796c5d71d19102e026840a9c9f06947274233810e08ca728c1ab1ca1061e02581868313012c0c4418b8096062a0c7c04b031d0dbe026836e86e701341b9436d809a0db21b5c04d06d50dc60268370831b012c0c64179807205e2050c0350141027601a809c82bf13ec0af434389f20d0a05ec047017914be27b852e81eb012407a40f7809203da07dc04901f503e602480f8817f011c05f40b9808e02e205dc0470175027e01a809e814700d405140f3809203ca286c4f50a19143e27a850e8a5b13dc296452b89ee14aa294c4f70a510d5601d83548a2313d42884401808e100274ec5b31e8d1e5e2dc87969c93012c74e46ed80763922007c6ed001d021605c8083010a166a763c2a119f939ee1b784f90c7539962cb859501163a3a6fecd8b066a35aa200c0c5080235126e5c1c5018a032411e8e1f041936fe31a86889a8b021405d4d39808e012c11e4ce18ab61a22661ccad04363562285cdfd0a15315668e812118c5314632e84850d1924ae641813119c121b608f8131189920962f084290c39207e349892a902f00dc01d8f4e8f2713cc2ea86550f251f460e18741861a1d023c9c17d0a311d062ec86f38d26372a35bc03700761e4a34ec6410b4e121e349869c87ff13dc7a943178cb21f92029c0530f2e178c243869300763d1c37987d1062e1d0444e8849037e0c0444286511cce1d243ab87e71d4e1adc47c85d709ee155432d852b1dfa231c30b8529044a0ffc2924741890e0c5c02987970de600ec7a385a70c82207c3a08305060221ea3a0c7d10d26169c320869d0f9e1f743a0803900761d0c6a288170aaa36fa40fc7970fa21a4c34e87cf0fba1d0401d8f4705f61d0c40b84f70cb621b240bc7d11a72212c45d889e8fa30bac170883e862f121c02987970de61f4432c87e5062e1f6e25d88168fa31a4c01d8f47114e2424429889105c2169c320892b11751bce0298797090e00ec7a3803700721f6c6288c5504e60a54155881f0de61a4c01b80350072221442483051a8a338c64281df027a0cdc75d8dde8de71e5c37983051cf62002379c6930c82169c34e87d10fa61d3c01a8039007635146428743066e36fc0ef86f2903f00e41398037052a0aac01d8f4705f60c4440f86930b4e190434e87430fa21f4c3a78337048a3bf44124c5598aa20d40e782731cc93156188883498a31964750472b8f6e1caa436c5e30aaa14ac1148efc8f27122c22946f38aaa212a029c48700763d1c37980530c6a13dc43687e50f263d145f8486d99860c6a029c6f30c6a13dc243803b1e8e315462887e5062a014c3fe47db85b63552029c4f718aa314418a805300c23a7427b8801175a05f441246f3890e00ec7a386f31e5a1acc029801500c23d140c3831b1ea635643ed886910b221b42d3864105c21d0a3edc7db05c2227c0be887a8fb717643498d390ca205f435b88f90fb6169c7634f2d8de600ec7a38053002a01840c38f5318ab3154182830710ad31560298061002a061c62a886910da169c3208d5505b61d0a62ac693006e00e462a888704e63554328829505b60bc41558de5109531566aa82db18a9355601b80391c0d315601b80351a7205f4662813118a934e644286411ead1bce379805300c200540c38f5300763d1c3c986590fca330e26883188f27014c0308015030e00e401d889110ee242448d831b114e0c0c27885d50caa05f46aa8d3905c2070c27f8ef31e5a1462379c05300c200540c38f5318a219643f283150ffa014c18a85df00c200540c38f5300763d1c02e803700722004139829705b60bc413186190a62209440f86410b4e13c434985d50caa05f428c86f30f2531460298061002a061c02e8037006a00e44488877123609cc0be829705e2098c429824718a204c46614f59826231c27abc885110e169c3a14f5583863bca34fc6930d3d3d4e2aa865b0f313d460f7859a9e9b1784216861c9dfb1554730c5dd0c31372e34e8e611df9367e6cf8da89b7f372c27f8dbe8ee31edc3b84f45860e0c0442c4d9f89fe367a754c11f0262311a495c6f30e8120be3ec8755066d1d0e3498ea90d39121e3a1879710a2178c2438555123200dc01c888d1e9a0a5431b82731e8a229445d87490eae1f9c41786cb12553d3e24f8458905f20bc495cea7125520be18b882e9e9b1a1c01b803b08ad3d1617d83050d9624aa45dc1bf05ba3bca3cbc035007209640e2820c8e87121c2aa891910ea1754298803b1e8e241c27888bb111a)) (q (ReplayFast.packedGroup 6 0x28563f187e10f1e277e3c685030cde05847b247b585da1ed242ec63705211ed642e85a10d42121c24f84a10c7a1ed24edc5311cfe093c4a6d0550fc51ed64a687b51432288c1808ed9021637aa3dac1d902ee16fc831850d1442285451385310aa612e41808a25143a1ed41ae84b7143d253634c85f105f209944ef894d20c6276a4a6c6990be21acc1278d6b0dce1b8c2458f37097a25324efca191446277c76c83010216392a42ec5a110ba0b6c350849f094241947de894d20cf0d4c2de8511051e11627dec1171db212f4510485d9ed2127c25090651f7a216c42e8e97022e25327dec27306a616f47de83a71d7e0fb41f280c91c4141965118ed9022e2542831c5bd06a63b7c7de89dc9ed316847b4506182ee16fc10547898f121ec2809d0130fc1417e2a0850320b619ba82ec5410a01416e3c487c2a0b3113c14c455d8b7a0f941f68e050192157c2ae8070a0af084c107816f039600a282ac7a10bed414e16b81170641414608b8ed8a09f3a1435a504d86a61162825c2e10d413f062df8fc0a053158c02980709f8b19ec31d4f2781ee036e06d863a8ecf01e40608e21013a02ec05c856f874617bc79343ef8ece1c221f3c5691f8a15ba1f1c3ef0b160f9a1e9c3e307a6166a528c27903a60b5a39bc5bf0a191bfe1cb85b72051150e19d83468a7b1bf439b825283030c1c17f830314a105a6021803102a614f40c086ff0e2a1bd42a18168a04f409c38a50498ada411e0358492a08b0e6c1cc806f00da1a2415a50438196111a820c065092540fe1ed8446a07b0324222400b81de002c0bf409180ee0244803503b87220dc27e9c5870b220faa793c5c51fa514f6018853d0a663c9a81cc06f00ce111281bc0d91e6140d61be86f8a06701bc13550318b161664105502f8b861ac21e7c3cf07ba166a816c4930cb618ea815c3a707d540a62838354a04f1bfc0c0502581ba18ea811c1a5030d1c06284856e81231c04048502180f60272380c7010e09407e03a80aa817701e406080ba9df737847068efaa03b1a5c80d87a30e8e1f8c77d501b8c5618c480cce7f202f37cc15c5015835e05e276dc03b1db5404e3c6866ea02327a41758a84a01f15c473f500d9e721402805c62d057140261388a5aa00f01dc05450058bb2070c3795003870a3032800c103052d3ffe6008ba70a2a304a38dc71b0df93ff637e87590a9d3fee036806f05693fe6570853515a53fd60338ff48f6b19347538e910f693fde06f80289feb019415a4ff380da0ad26efc38b1bbd3fc63268ea71e823fbe3c687e082cf054c0b34fed83f205e27ccc2d71f320b4a7f5c5af0d413fa60e482d49fcf1ccc34f4fe58bb239fa7f1c19d1da93b0e18981cf1d863a827f0c63d0d3d3f7e0e782d89fbb191435c4f2b884a3cac0484fdb8b5a1a827ecc0d901e93f363228fcc86d3179c33183690a513f5e0e2820e9fab071411f4fd3838a166a338c2af0ce13f46163863a9f9f0eac2cd4fcd8d361ccc35c4fcb8b5a2a6a7e4c07900513f1e2d7869a9f8b196c2974fc381fa03ca7e0c1770a193efe0be82229bcb176c6f24fbd82ee14427ddc78d0ce13ee637c87069f6f16641074fb584e20aea7d9c10101f13ec6298850c9dd7046c08c82cf1dd53ebe03483549f5b091c19b4fab869a11427d4c065088d3e9e13982929f4b05dc7d1c5bf0a213e8617986b09f3f0b740df82bc9f3b1e343a24f9b858a0c727ccc1cf06413e5e78e84209f2b169c320869a9f27072472c4f9180fa38827c7c16f04153e362a98e169f1716bc17584869f1314c41ab85289dbf0e9c2de8ede9f0f11f43364f858b4e190417684869f071ccc2434f818bd214a27bfc33d06d53df62548f371c2e0d4c1ce8493020a11627bdc4871dea0aea7bcc4b31dc93dde2f2865f071e0e7429440af83a202bc11f4f7586aa11427b9c1ab030d3dc61a3874b00a13dbe2dd86aa9edb18fc2804f6b895e0f927b4c2ed0d413d9e1a884a908a1142e2ae850a9ecb0aac1484f638b7638127b0c08101713d7e345839d0d193d7637787c29eb706bc15a4e25874238927abc0ff01e53d4e2d684a10d353d1e0db85689e8318fc29a866e9e77073c1684f3789520d4c228470d8e1a1bd2760c5bd1d813b962e086aa9dc302047724eb7810202ea74dc48b0d21395e2d6869a9c2f16f470b4e3b8b76398a71bc5c1096a1aaa715c4690925389634981c305ce3a6a711c1b50ad1385e1a98e049bf3169c3514de583761e8a6efc33d06dd003e00786f49b97051c71d486d8d263cea3eec6931c2d1f4e3498df8810b011c04247cd84ae372a3e5c0351cad15d601a8e368ae715d42b947c78d2a3792285c4f50a151f163298ee08f7f06cc71144438616110a3ddc13510d91ede0998ea88f6b13cc7a047ad80963cda3d5c6931bbd09262e782488f531a5475b479f80f638923c5c0c71c550af634b82bc8a0313c4280451789e6145a0b4c03102d105ae018816a82cf00c40b3434780660d1a1a4c03306910246016809081e3010407840ef808203ba071c02f01c5029e01f80a6815700fc05540a9807e02a2056c03f01590606021818082ff010c0bf434b80660d2a0b6c03102d90d86022836086c701141b1435f808a0d7a35cc6950d71146627985188e531f4c39447898fa61e2a319c7dd0c651d763d6875c8e471eb439147658f5a) (ReplayFast.packedGroup 6 0x41062da8e629c03401c0678e00848301a482042398482164c11c51778b761ac28bace031cb1459e8b383e4a2e73a3c19e863b04f200a28b8c7d70f1e14128b7c021004a047424e516d80f638828b5c63d0c4145a604b81cb0115110e0e18442a2cf171471083e2a2cb16cc286409f87b2027a3acc7590a99458e2b28df58b7a37d28b0c1f30b35457e1c78070a2bb01dc868515b87b20272886c0c92219084e33b80da841308242c68212a2b3138c30e4e019c0203ba3aec75d08fd455e08382b4a2ab0e441b7515387be02728a8c1b700e1453e2ad85b30c310c5e3698316a29b05143b3514b80f2030404e5149836238b241bc837106a01c281ac0452069451e1398e548027004c00c8070a28b004400b8070a28709fc31d5037828240da8a0c65d0cb60dba89fc04506763dc2717c39b09d638ba89ec1b70ad544ee03e807f0b3544e62848354a1a30fd40544f6182863d827f1c5b921a13f660608e209df718f42434415860206fc77d440d85ee40ba118c40d082a166a113c2270462166a0f5c1411fb1078e0f1857903d51c061cb87009a8b00c402083891fc5103e2078d44a26f13641d6849ca26b064c0a9816a8ecb121422b435f8eca3b54001835ea267111421f91318b6e0fb2041c083044e02f270cc0cb1c3144be03b80a68f6f1edc6118123185544b68968331065631ca896cc65064e319a88cd119026e048c57e512ba24a0cac5eb512984160844063809c96c711845b15127865a0c9c5d8512586620c9c5e1512381023a3a653d0ff194d44860238055048609aa885c5cb083a4192883c533155d36568838bfb06fe30325cad10b1b2a2e5288fc6110ac94476060911b80f202e288ccb6f02422c2288bc039006a084288ad11517820ccc5d7511586620cd45d85113896a0d52888c5c305ee37b2887c4f709ea3fce0db8ff30ad544361ed809ca003400415a510b833a06645c0471b8e3605b2884c03300622e2a883c38707062fd2792c1531e49441628a8bdaa207440c0998123166d440e5a0811f16dd44067f78ea6a1f343e45848131168143e609990f8a1ff005c02a809ca1fb06cc15a4b1f808600fc58f50fb80f202f2723ce47031543e609b8af8a1ef04cc5f150f5a1ea2ef40ca8baaa1eb06840cc8b9888d30e3c23450f3823e2dca878c11f16ed43be3098f46966b2d142308b34a1db17cc5dd4f3581e23cd423f50eb82422c62874c393219d439e3548cb0a1cb4394565854115a9439629a853b1599438e5e58bc5077a2c1a202c40506d9438618d8150a1bf04d460b4b5d808a01045ae50dd8c6a13dc27c847b21b7100c1b64c15983630543358bd2a1b313dc27d818aa1af0cd45dc50d58d861ba2869c1b104194346130861ca19f38dc37650cd89ea13dc7a38e23215d1d663ac86fc88d313dc27c846906dd432e6f882b8a1930f54863c39306a943162ca8caf893a1d2e01b8cae869701443a5834aa18713d427b805b00b215a2860d0c1162a04c45a550c1826a04e457c50a9860242a285fcbd1066a2ef285ecb8509fe2f1285dcbcf066a2eea85ccc1702722c5a658cc17024a32c285bc783090140fe064903ea16b05f45cf50b3819210fa858c11502223a3a857cbd3066a2efa854c305149d38c612c861899632df460b813502722d3458b8caf81aa329e03d8e8e993b13d427b806d00d615a2599c2fd14c91fd6570877f89a226da385c10b0939148e065844488f3172c3228e7e800b01040028c9c86cb1bec23f40e38b0e163411f404f8b7e3812002c045195e11d40218ca3008a32bc002836501fe04047188ca71962148c3358cb2800b00141b280e9009e326c3bf870b01c50d961b28043194601146578b330fe9013e0278101090232c21b2c365008a32bc1c7838b08ad0d960368045195e2ccc0698365194e0a0423c4365808a32bc1c7806f00da01a41b2475d8eba1e0a3fac0f7004a036c293836e86cb010c6518045195e2ccc1b2818b0046056c23cc47901ed0d9665880431946011465780491666148c29390a91966036c33580f70fea0d94038447988f218ea718c06d00d638c2856c1a9031542ae06980fd01ed42a629185270d1135260638e20844308846a450a784f2074c16850a581e6132c07b505d8c7e4172851c0c701960fa2850c6790c75181630686050b353eee18287a9055e3eec3f04ef98ca239fa3e0cef90f8141ee1ff8efd213e069c83d509f8bba155430b509d89ee198c31d509b88ae0f7c22a50998b6a425e17986ac8c433e0c35a461f8c42161c30f50958b6e10cc30b47c589e61f12849c7a11d2542467c58e871d25423e1278bbe82d306740b4508d81fe03e2845c5410cd942262e084b50d610b5603d82d4a10f378477350858d9e1ab2841c3051cfd420629985c91d2541fe0d68262a0fb3784513505ba0b619b283dc0cb04c541e673f90778afe0ae283ac66f0f1a1eca839c24f03c93a4e2d28e92a0e315442ee861687730ee40f3506f8f4a1c9a836c39706a941ae2e58301203941a62a9868ea0cb0d7479687e30ee20fda831c6df0b66156c286828d0d211ee6266843c8d7b0abc17e88bb0d7a0cda3b6c76d0f713f7612783369f7b14c412285f69ecb0d4c74e4e4b8a62385a6fbcf030fce3f72513c5cb144b191435a4a23836e0ad250fc5c51bed28761d38a1987620d523dacf850f69))) (q (q (ReplayFast.packedGroup 6 0x175c73f52999be6489a94bd19923593fe67fc8ad8a4a710a49299208a50b176494252958b9616847c15293837646da948c2ed0d3d4a3e2f18e34a5074a0c4ba528d8d5233322c0c7450fc241e22bdc5810af54a2e4f482e90f8d4a261838a16a50f172c83252858bae28a2941c30113753f9e2ec830705da3f9c73f4ec58bc63b12940c5af05d63e0a8d5c5e3235549fe180927d85fe28da93dc1a704c549e617082dd140149de08d81191d1d40ce0349032a4eb17b471a527399de04c464a52718592166a937c247142148262db8429241149b61758faca4d710a41d183e8a4d316b454b5267849e092c4ee52658d8605427cecf9d244d498e1578a4e9f3b3e743384f3b86263cea294c5e50a5147a612591e8a4c316ec288525f8496173c2fd525d807600e428846718c9619c292dc05500514966252902aa44316bc7c58247037648843eb4fad86063eb292bc5e30641495619a8d1ea4a73f6420b52518376091c903524fa276028270ac2af23420cdc29882450c3515ce170869305fa09c432b85731c2a121a926d17d0c7547160c291c4a49709cc16c4d5fa46e357a924c3870df1491e29883451c0949165028533140d490e32d8528a4833bd47c547a387421e8a712c5ad0bb638920f2c16103c948fe0df824f1f3e04848e8523d8096013429747238b320832388c17f0e461c4291dc941048e254a91cc4bd12d148de1958d70849305f41244fdd9f163aec7ee52359f8225da7eec2eb1fb948ce2e685f69ce313cc7385231883a0f12709c69704e222ec32b8e12a45f0ecc1d8917d005205bc148522d85fe070c15e522b8b561402914c8bb1f3a4682913c2fd1f6948962ee9186a197023c63d5077897a274a3a9c3370ea61d3c2bc90ca8ea70cdc3a9874f0f4237c483b85f6a447173490e47918bde0eb42cd472d8a82169428187910ebe1cb43d981e50afe17da910c72b03cd487e25e912aa43b10742fa521b8ace43f290cd14b02a1485e25e831c9ce3194c3de4519844639c428c51b384ea46ca90ac5e50cbe14aa909c22902bd46ce0e391b2a423162c2cc8210a41f093c35e520d839a06140af520b807200d410443b7876e17ea012c021004a0472554c5a30b3e2aa2904c3a307d538ce2db8e328f33198c3cc5207811e16c40f3520580d601941314e99a3de05bc74c8eeaa40733740988c7aa40316c43d151ff93a2092c4ab51fd839209cc17882d6a3f70bc47c94ec98b9a3b228fcc2e9128947de4e5896d02fa255a8fac3d107c2166a7efc3131fbd3486690812118dd47ce253840ca0bf167c82f51f1a27602728f7d12900f608423c4c59f0a8241743c485f6a3db031c05151eb8b0e16441f24e039c060b5a8f4c5cf0bed479e18891c0a3cb0e7c2cd51dd80a21de420f492b925604d409c8c2ca3ab47748ea8a088eb30e1c3ac51e3819245b28e6c1ad2399478625e89d8a3bf06d413651dd849e091c52451db8a762b9a8ecc20f22963f528ebc0cb04d9475612589e0a3a70b1c24e41899d3e06228e8c5a503cd473e15a8294a39b030c13651cb839e0c4416c519580f60282259c4b3232947262dc861ca38f070c138817d0e7b0a9411187310e793e3e0e38f8ea38b17a411d8fbd0a55470e29885f6a383073c72c40f581a603d28dfc5e304b216e430c820b0a6205848dd51bd8ca237847068e7f0afe3bca7bdc3a70b6e3baa316c69d0f9e38346f086410b4e3dec15e862d0afe39fa8ddc5a70c82140a8dcc541234146de2d582470242079a807c6450c7a1d3c3a686ef1bc2403c24351a18c964682741c3a71d0546d68008290a36705bc0af5013a02611e24a6c5cb0b3e11e42a0894ca3630b840e1869d1dea3bca8d7c5350f2546b617084870f9e383418086511de615fc7c1519d8f9e15fc8ce51ab838a16e42cd51a587220daa75cc5b9075a3ae283ad0750bed0b56050807d05a9468e39687d89f073e0c73f4f2f88723cba814c561205140b627b902ca2d716848d1475d87021d7289fc377227d448602c912086bf01141af4fbb8c8a3eea73dc04d1cf51d263288748882b0b7420a50658c8a45aa7e1c0d31f8541262eb9064a0370e74824457b8af6406a76fc4af1dbd461613891a49df3172c77c516f87124612895c3b122dd329e01a8ca69e830aac89546478c8e3d028bac2f322e945a61d49168a353039c22b470183621c0289cc3972271059e0c98166a0bb167c82e47c58ba61f12838c5b320e13fb60d68fec8f5b069c3d6478b83661e2a8c7c0c1231d410636e90409fb301e47ec40838186020a002c03f000943ee06090fa9eff0e2c7bf4e5d87163972727c0391c9d469e2f780b704851d2618587491ccd46960df830b057145f613b917ca3473e0c77c51a1855e19ba8cfc2591fad467670682b8a3370bdc35651998ae215e480c4f1583663c528cbc0c9014546562e086b0a3271c7c3ce5191871a100c1b8518f80f202ec2f780b8a31b38140bc518b8bc209aa8c4c0c508123ade0a28eb6a30f16e430d51858cd612028c1c0c722d9460606483db204108d611a859aa2ff161c2c9820a817b031405e409f8192027a70cc1b51c31022604480870b35099e06581b50c26099a8adc0c922b545f613a8028a047009c0bc415582aa408a8bdc409018a10fa3aec75d068d1af616e86bc810b030c04243c587420f128bcce870bf5) (ReplayFast.packedGroup 6 0x77c50142a98f8602dc33382a90c7e4cec56982f713e51f262f181c504b24b4a154c5c30f860abc17e80b704e21a5c32586670f921d1439d878d05520a9c1528671234205ec23e853103320e2400089bb08b6117473884ab1e12133c56c86e9266611423e4d07703b21f0c15782fd016e09c43258f55267617c451b933d02f60a9439d873f0ea21f2419b8671234206841c488f111ea14f299ed07726763bcc0dc82b704b2178c11e92fd029e0c7299dc6670f864cde2e191e18dd23c2283bc5c305b637b23e1c0b720ee0b7c8f0874f8c7a0abc17e82710c964cc499787390e9e1f0c15482a7054a0cdc8d0819507124cdc00053398942264a83bc0b7096241042069339241e41da99cc4bd128d000679a800106c94b4e969823ca66f11742b953218b6e4c82997c2e1265d490692088baa66b02ec1064e13816e384c50153339efe4bca998c63d0ce21f0c997cdf10dde3bcc2bc84868583064c16052cf89ea4b3a95ec6392579494617492509efb3b7c7be529b8c9e4a6a996c4f51bf54b0e32692c2a4d716dc9354aa98b422aa250ac63f142945ce0269172a65715f41e353298b6e1862993c53515d14c960478c6ea6470e6421f45298cbe14a2990c4330c394c7e20c83eaa63b05640c7531b8be21baa4a9c30912a54c662dd925ca613018401c803700be0ad414c52fb9be241660e182b89d93168c7644f0b84b208f205bc0b71e15320e79c869a81a309648c340b7816e12ac06840b781a202dc358858b0cce1acc76b84b30fbe37c482c830b0d6609c415b849d097a042c8ca831d19060aea977c23d063541862988419230d416606885c3016e37b24f9c5c30d5a1ac40bb8fc11f4a41643088ff520c208240e5915281a3034417089f281a31f7c6f888bb01a24c2450040d181a218fc977931b15a14bbe15780b705be1f9c3aa87df1be20c2c73392ef066d03463f0873b061609c432582af054e1e3434b91a10ce214c41c48fc126324c6c27887bd01a24bea98dc4bd13854c663f0878d0ce246841c4873b061609c432582af054e1a5c56884f10f7a034498c845d158d4c6622d8f34a62f071c0c35315867a0d52989c2590c354c467e08ad09c6316e42f18e30a61f178420b530d8b9617d2985c4f70bd238d27c3ce1706a614c47c384509f9f17847e742a98086010415452478bea491c1e34fbd9f823ef483048ed88a211541a888ec8f4716b43d1479d8e2e1e72984c4bd12894c160858ed8a60716441f65059a2ee05dc82c8fa4a3374174845834508fa1142641c13b026e320a845c63f211537de1ca845891db03a403848e9868a1162281c63f0b52140a3b4c5c3233516061578d92883717bc7ea40b7816e0b6c185864b04e240642c089f30e764c0c51a82af237a0a943a6817b066e09140ca841b157a17bc6fb8a01038a4c144dc441b85b60c2c8de876911da23a413891992032175c3a48e7f0b0606fc3ef8df11f6a042c09081251db22a7c1e4841b083a14f2983c2af054d4c0e25182b7016e0be416d830b04e2192c2c0873b13e640643598667097a3c2c18e87df055e37c415289571f6a05ec97e81250dc6372297ec1c50bc6096411d5027811e16c47054df786160b6c6fb918493e7192c31e9296816f4bf417b80b70972133c49d40b786160b6c32582f725fa02dc3598667056e27cc3ef8df11f6a042c0908125204d485e29d87c4a04f12ac76c849d0b160ecc78480a10dd2485c64149f388f239fc2eb89f28583054c813816a816f4bf416d830b04e2192c2c0873b2032410498185e105ee277415791bd054a1d340bd893b066e02dc122823d03720b02982c0b704794c0e82092fd05b60c2c138864b0b021cec80c82f713e227742eb82af237a178c49d8749054a1d340dc817b066e091411d9301829e08f2160c4ab075a0b0297fc45d06c94bf616d91851e061f9c78552fb88ba3cd22bad13b0ae94a5e138830b252d347e63281211a3d4be60e2823ca5ef162c2c8861883f707b40fd859aa5eb0ecc04e52f38bba14b2978c7e30bae4802977c1b9048a4182221c5d908854bb68cc8f82a5d7126c77552e985723bd435152c98bba4b228b5c5cb22d54b9e2d0869aa5cb172c2eb8ab8a5c701240238150a5c300ec01a83eca5bf4a1435a52dd85c64612160c30b04e2127408582c10d714b6e0df87488047008c08e4f89874217d47c483f6a5b3036c07d52d79cae4b563998f2ca38b07348e252d3a2960832964c5b325914b461cd843ea0b7150482d905ca4031a5c0df8df387424802160cdf305814b3e27b85651835406618685d903864062966c08902394b2e8d58a00a593154430c4e058b663812963c5b904194b162d79064a0f337847069078a5871744752474185ca06fc2d78740a5830c347f252bf8a822b2a95ec4f51c9e0a4295dca9f157a107456d4deb860237aa8dfc1c5237d4ae6050919500fe127295bd19723da1872330c6610c754ad620a8726a56716d436786aaa5630a0c31d4fbf8376091c7df52af899e2952956c039006e0a5a955c5d707424072954c5af235949b61238a369d773aec93652a7899229ea07ac0fd01e94a961838fe4a5470ba49514ed78d5e3b5c35852a385da28020f2c1e505214a8693389fd048e28c293cc2ed05be2a12808d279202147660e285b904b2476294fc7e10f514a7608b91caa537)) (q (ReplayFast.packedGroup 6 0x1a2c34784e30dcd4e1e31c8294a70b034c73253838c6a122c347538189ea13ec0fb937f835a05e29b9c4f515d213dc578863526e54df65c984ff17f14dee586812116e54de637192cea6ef1a341ce8e22a247036489153738d161dfc9b6c53518354da631a84f509ee15940d593598d1a0e742b4534b96622fb410e8bbca6932f0c19a8bb2a5db0e6422252e1873615fa955c4a91db20e9c2db83e507da10dc8b6524d8b1a164c30c51ad824a04e4627515f826a04e461b4f1787323c5a8a4c5af1df541d6183824b1ae541be6c1832d1b9141562df85530a19404e123824f10dd3f962b0856300e13f461ae8dd29dbb1784026804707463b72739c3a12091399e6488d33024e33aa512c5d71449087e10f87a69bdf179432f923c864b18f42d085cb0c8a37bc7338323064a41d2733cdef0c7a16842e5864508f2404c3f1832f20a937be2d0863d26b23bea581c55524852b862d7934a95bf00e48a44acf85d616bc1838fe5048e06ec9b44abb960641ba213c4a5084e0f8a54ec6a90dd52a0e04e80a30b7244ea39fc04d22bd195e2ed827105fa195c0be85d30f2a1e6c6f886f10e7e3d547398e6c93ff16642c692e0867b0e8c1ec833d082d273e35f8fd08eff1dfc31843098baa0c2240fc2e5037e1fd618687a98bb21bca3bfc4bd139d18c63fa863083cb079454193490c6318c456f81e515061dfc570881f095a422416d8ed902161ea43ef8df1057a06fc20689fe936f3954249481f903e18c48888ade903f2a743bf8ae103ca2a0c4ff81bf05c616c49558abb099e26da3eec5510a19194e12282388ba7194c2e946318efe15c2317c5950766493215fc81f057d18ae31786250c5618c43ee4a61819238ba2bfc4f709ea15aa2b8c1e5150615fc2bc857115c20b843a48a608aff079454182e715c20794541934915c207945418acf0afe29847338f030fb21f9c6f751a58c8246b2567cae103ca2a0c3798acf0f9e37849768e7e959f079454181bf159e27fa80bc3010de71bcc8d28629202d469673f86230de52b3e0f28a8305ce2b3a7a4c5a1090d2b3e34e86a1159e128450f8a9c8d730c0435c452b8a5e14ac1a091a486130c247aa817d1e92088a9b5c1b102f128ce13c81d305b107964db81e526d609cc8e541e594664dcc0f2877f14c20bcc9b65375a276026a9b6cae10ca217649b689ff048e06ec3fa8adf0b5e39fc9b4c7e30fbe1cac37781e702721eaa0f2ca33136e4dac0f2831504e60b4a0f2cae10bb22984328937326da27fc12381bb0fea09cc9b48adf0b5e39fc3e387e305561cac0f25369a6d22b829b9d36d05d227fa735c34f08b11ea63d48a608feb298418287f48ba7174c7354fb18d4e3ec42fb46a38c4a1a8a9b8c3b106854dbe03d8028a6db47f49b5c117136d3a661788e98a6d30bcc35984ab1dad4bb63288a60a33b4664976919d090d4d9e16f82ed15214ab601c80370529473e0308039006e017c8e74e9984e64ab474c536585be0ba44995363849e24ba713c1c905e2389a998c2e126614d8629a87c49d333a648fe521d8b9a48729afc39106d94d462789350a33f16e48cf535d8b6e10cc7b5c3a71ed53a6674c91faa6b7185c30c80cb087d35e62cc83e48ee70abc3b94d3d9af213fc69e527b818608ac93d5101860a44048d053598b9619143eb87d50f9e1e843c68de10bee19bc1948478a6af12847ca521d8a8248729aac7cf1bc24d3a9a9c08f19294d462d58de4a12702dc4b6508ba1261f8a7f7c645144e3fbc845534f860a1ea29a6c7330d754d2e0dd87a6a0171f7c3778f848d731aec35c857f2015367e2b5861e9a83367c6a05349861629829a3c53313914d16759896a8c5b0c0431653438b961aea9a0c5330f8938962508e24a52f12ec3754f8b8ca24a5a75dcebb1f154cfe170922d1dea3bea99ec5e31c654cee08b91fc9d330b3c74c46098c12166a79fc37f1e7d4cae2db8ec4a5a712946ff5087a10e1f3a2c0c3050b014a46245868ca453177c32c850aa3170e3c1b74a7f84963b224bcca7f12f13c1e32e868e99c30d14228450b8b66156c8a78ce10a16185c783868aa2a316b483bc4a10d41419e3208f8a9f3b0e6c8a84a7f897a29fa79cc24f1d913c963278ece9da31b6471b47218dde4a42112c61b0c3e16d43724159834e056411281868e1f064c792400b8e1e1c84005407580ea029a738c1fd230502160618085231602fa709c2f5205d34fe0908d22978f0cb46c949f3818e09b23e1c5b70c36186421986e48e9f0e8c21483e48e9b13d47be8e551e6d1af6050919503aa0b5a339c60322750b061908e58855310a42f08ed0854f46ec79c8f9480031f0c00080b705be1d3c5714001800218fc3e182a905be0a9c2da82af05fa02dc138864b11e223d45018ad3037e1af445d824d048e1d1c3a2876b0e563c0439d878d054a1d3455085b1011e07a40b09135058239e428887170a620d1437b867306f60e1499585168e9b12d48339088854f1f0c15480b715ba483c50140018f860aa405b82af0e9a16d417e82710c9623d44dd8a030d7a22ec91484ab1bda09343a284cf0e761e34153867108fa0e24228845500020a2c22d845d08c23dfc5e38e128e9b1f0c33386e91c6e0aa405b82df055e0bf413884ab1e123b5c2c5849d0216465415d8f9d1c1a11f43a68455066e0a3c1458d3f18e2) (ReplayFast.packedGroup 6 0x186a009c4050de2163c2c49105212e004c1cc8616a20b041c2c78589091643f430c84ed0c35004e0838e1d080a1bc42c7858909ee13ec27c90970c2e186435681b3019643f40c58013228a014c014873f123a43be5d68515180d425e08386390b121a1415a86e5035e425a70ec4050de2163c31c8589183638743428107056a43f40d7861b09da1b9429c9097852e112c35845398d5214e27a6c70f239538767a68e1c941b0bb45064f4d8de206cc5de8f4d06662f8a7a6c28b08ad3c2e2c7859709ee011c78588789e8716242cb91170b1e01c413091872766082a70ece1d0de2163c2ca85970c72162422b803705162f8c9b382d105ae3bac776c2ed125938763788c1b080a1b6415a8ae98206115a43cc895123a05f443c4537a20a2e72202c4fb09ea10140d7817922220a3414485370dce2f940998b4e92470bb457a4537880a06bc14684571e86455a202c537080a2ba49c686851246114422b80371dda1b9c27584af1c3a49141278f4c9c3b165c31c858909ee13ec0ec820b042238740d980c726ce062c1358b87173a08540b44f4d89ea49141748b8717b22ec427f91ed278a2aaa776c405124614dc574938d09ea444436d924505d22e1c5ec84ff15a52ba62028589124637b4378840512462f8c2cb86390b121b8c37393670d0a0b5c22884af23de465409b8b16924714e435486e31dda1b9a29cc28b08b114de56e84f515d2248c27b8af1080a44247a685390a6e14d43bf86851daa1e0c2408bf709fe2e427a6c40514da16247a6877f26f200042588fa115193d363428e3f89be1142202c6f109ea10145748b2598362ff427f8b96880b101427b84fb0366062c37884f518362ff45cb8bad271a13fc6df8ae70a2a11a460347cd98362ff45cb8bad180e145427f8ae6880b1bc431a858f0b2e13d42c484f709f2306c5fe8b97177e13fc4848ae915ce476c2f9824f049636fc6078a051482041c82287cd1c7e2eb411e8515080a301a387c10f0e1d1c562cb858f047600dc16d858f0b2a165c31c858926ce3bac16b470f82263a3a378c4f509ee06dc88786870d061c3c8618c9d1e8e4e4c76d80631e9a1bc414685890d5a425c5f240ab970e165c2c480a3229607641058b2502ce09ac1fa8715042a1c0c055509789ee13ec0c585970c721624847826d27960842847c58f0b2e18e48d48e8f26ce0b4416b8113010208f419046f1a21e06dc3878c9d21864e4c76d8f430de13d360db870f193a430c9c98edb0de2443c776c28b1e851c3e88786830d0e1c3c84b8f4d0c6a163c2ca84f70092011c026891d082e11ec4668eed11b13d368478f4d0e1e425c88785610d0606dc2c785970c721624729828b04ba3f8c35690531426278452682d105d6286c17e8bd6a11f443c34185970c7208547a6828b20a60b449ef50538b2e18e4829831a9e9b1bc43879097221e1a1c34184ef0ac213d427c93a51e851c3e88785610de21a0c34384f709f606dc0c5858f09ea162427c861d26423d3421d835526be423c38784f70092225448e887921ba05f446c8ba716a611845d1508f89ea13e488785610d061bc42c7932106aa06dc2c4861d0876165c69c870f9ca63d0a378d10f0d0613dc27d81b703161bc447988f70e1e23d41598fe491eb163c2cb858904ba08f4062861c8e1f4e4c0db8add221e1a0c3878a0304da423a387c1b709ee2b6456e85c909ea3d1c1ba8ad311ea23c488786830d0e13ec0c5853103b244445718bad21de0ccc3878be505122e5a877c59f216b4e6c2fb509789ea13dc1cd90ee9d1303fc0098f568de31bc427b84fb036e062c85a479b8b2e18e427d84f910ee284c43c82fd14363a2416c46f1a21e1a0c27b84fb036e062c29882fb0636162427b8ad9146e29942ea879302fa425c3cd8ae30de20bb428d8b9d05e2280a85acad9146e299418190b4a7bf06045f853dda28a38829edc39d27a54f660988121166d4f5e2c785890c32187485793d5836e4b829e9c1b50afd43a630a90e8a75713d427b93ab14093fe627a84f71ff14f4627a84fb26fd4f3e377869ca79b165c31c93cb8e960b5c9b353c98b1e13d427c806f03661f0c1aa4f5d89ea13dc0db8f5ca78f426c1aa53c596122f641de8bdc9ebb0e5c2b546478b5629345238a4b05d63bec7ae8646a4b713ec27c805d24b54f0e0bc8289041d4f065b5833516d94efe320922096cf2d9c5b581df15f94ef6030805d04c54eee5dd8b9303be2c529dccbaf170a077c58353b78c6a1a3c307868ca76b2e6c28a8bc8a76700e42cb8589041e05d40648070a7632e0c27f8bb4a75f0f641aa447189ee13e4238836ea75b2e0427f8ba0a75316242c786190c3613d427c87c327521b929d5ca0b0a6a281a9d4c4eb09da3dd29d3c47d08ad4e962578354905f20bc34e4adf83622b7c9d1c39d07cd3cc60a58f30a74313a49cfcc17102e32c2641cc830a014e7657d8b5f077a2d6a9cdc7b10dde1ecc3af86411f2a140424f8ce0a733162425886b10516138c22a53979fb208f2876d0ed182d4e565cb8bbf03be2c62716c1ab1c911fde5c28bcd179600c41c284810f063b5402280430fee2f245cd81ab1c594e4e27a84f7272301a40338568a71f1724848535f89ee13e49af538d89ee4e32922c4f509ee49129c6d1db0a8214cc57951db89ea13dc8ed8aeca71717cc5df53898c6a)))) (q (q (q (ReplayFast.packedGroup 6 0x13d427d92ad05220a4c7f693848df7004c5e0863909ee0a845ce8e1f052110d6024804b08691bc62e485f68a372da45a882a116d9099e0098639052213d427d826700b205e48888eec84cf18e4055859704ce0b5c28d869926cd146e31c85970156099c16b801305220b7c548911127a2445214dcbc3173e0a845ac426785da0b7c0098639255a165c1338a1b05a21c3c1904267802618e4956829301aa3a3c04084f70522387c2c78597047a090c9e8911115220c444ec413d9f8610d2055c4f709f608540c7826706362e7c0be813d01562f5c17082dd15ea444450340ab89ee13ec10a818f04ce0c6c5cf817d00262f0c15780ab027a0a6c16d90590e8e1cac28d8af52222281c123925117662ac476882648a3713dc27d8215031e099c18d8b9f09ea05f457391b10279099e37d91fd0df61bc431c859705ae4e0428d817d09ee085443c8013240a099417982950e2a0a8415780ab04ce1b7c56c426789ee246c00986350b2a1624345868d2052099c22680c70186428c7328ab101a64e7238ac4f709ea05f45738af50c823aec503451b89ee13ec10a818f0df62da431c859705ae1bc428d81fd02422c0228dc6f10c72165c37d82d7270213dc27d8215031e2e04018801317360ab415784f504ca17c438a890b15ce28142ea86550a361cbc73787931d4a0df47fe471584ca13dc27d818f16d2047c0928bad16762ea422793ad0c222eaa37dc4f709f608540c780130df62e6c5cf82c506622e7237dc21509ee21e40be891b0e1e2732378c215002613dc378887902fa246c37d870f06424d2237dc4f709ea05f457385970c720b5c16d86fb16d60bc41798a0715ea04849df46fb89ee05f412391fd140d1bc627b84fb042a063c5cc84f709f608540c78013066a2e6a29bc74b00aa45b221acb5705422e721a8d3d1177904f64bc817d143502ae5798a6f02fa292a009c6f10b1e13d427c8013027a02ac1a88113212a441437d806d06a90d462458dbe822723c460d40ab919a04f43788013141a0ac415986df0d0a0d44251801309ea13e41aa838b07260dd4034805b119a14dc01d84eb0de2165c31c858908aa0a2c0738e8f00e602ac108826d086a4d9c38a82d105ae044c190443597c62f845c38bb116122f741e081df0be63caa055c5970c721d2c16b936717b62e740558bdc86a3233409e801300761bc42ca858906a212bc22a828b01ce247421a925b012a0faa48ec4f509ee01c478c891d124a3bb42998be2941b00ec27a84f91fea1b8c88293c9056a01b402b8355095e23b2466c13d27321624731413d827a444400986f10c6a13d427b88cd00d201b40378395056a1a2436c826d15b22b4c5018add0a66093c5de492395a614cc56e48cd802604f427a84f906aa422488990cf0de2163c2c4828b08aa101434281b30dd2186c1ec90c08f87248c5ff46fb8b1e16246df90fd0c3104f6378858f0b121bec09e87c30c2e1a1437247c380261bec1ca84eb0de218d431c84f70dce306c47884851cf61e7456c413d89ea13e400986fb072a0d542268449119a00ec37883d90f861b9c60c8b4f027a2c623e1c58f0b1210dc78a86190d0a1f0a37dc6f10df6306c6df8ff891e34e3427a84f70efe4c9c57846fb919a13ac3788537172a004c2c784f50b1213dc27c86e70dca17c433386fb071639741aa83f1076a10a430d88d911e2283422783df1e422ba65888131168d28360d985950b120fac22a80c71ca523c627a84f906aa0ed45c88ba7181200c40218f9691b323641c48387181123668018c128df71bec27b8ad88df71b9433384eb0de23ffc46c84eb0de214dc5ca837b008a120447886fa925b13d427c90c89247303428a8ba491b314dc5c680310de230141c486e50cce13ac5ca84eb1746010c79148cd802613ac37886350b1e165c27a84f709f2016c02c8049008e013448e83550f3a1014373847b1dba2364466835d174621e426c8ed9028e090a3ced0ef183514de31a863900261e741ca84f7035e041c15a84851cf614dc27d84f502f2444414484eb0de2306c5f28bad180e1454491479d8a6e13d40d78289051a004c378863509f21a2415a806d06aa426c87c45378a6e06bc202828d09be115229bc1af080a13ec27a817922220a24146816100260d1427586f10b1e162427b86e70dca0acc29b879d121a24b457a8a711e860e4c30d8259149a05f41819053173d24362d3864122e23e523cec49f08a914de27d84f5035e05e48888289002613ac37884f7121a2b9c5778f4305da0e2c29b8be28a730e0c1c48bf6880b041c34282b48027004c145840489d713dc27d90ac880b1bc4202801309d614e422b436f89ee13e41b784c706d914e6342910f0a721b922a7c36d17e513ae00986f10b1210142c786192702185c06581b30c6a411427a8457020e2c9478c40139c3a1bc431a801309d6153c3448ff88a9f425c1468037080a2ba436c8667002638742f886f109ee13ec158818b172a153c3ce93ad1e1624b457a8a71211e05f4526825905d22832785c5970b120bac50682111e164f323cec4f505da2bba2a7cbd9170e2e741c184ff226a1e742a750978026115a574ce1d1ff213ae00984050de2163c2c48ae90dbe115c228810309d6425a574c013080a1bc431a858f0b1218643448ae921f9443e083858f0b121a142769097a1fa) (ReplayFast.packedGroup 6 0x146c1538a71222217e69b58290854f14c427a8a67054e058428b451b8156162424f86b114e2224444a858f0b2a0bb45eb8a651dc612f4775831c86a313dc0558a6b09ea299c1a885330a6a29b453786df14c90d460558891112a146c538911121ce004c5e8863917c60cbc1a882908a3702ac27a8a670c82169c28d82db0d3a1f5c3c78501068a17e460b84df14c917e644a849f14ca4e84228451b85da2f8a28bc013027b18e414840ab827a17e405588cc827b04f428b80ab0a3617e438d8112815717e428d8a09027a4e0428b80ab00261f344648bd3270e2eb41578037054223c452548c9946e23dc0898589141223d431a80130d161a349c08639124a40a23e6c5f9002618d4948851b0bf2044c504813d2702163c27a858909ee13e448586171192425421c836d06aa13d427b87cc921717e428d8a09027a4e0405580130c724f4c0318bd3175a0abc1508a4b052a23c65b288f11f85044e00984f509ee1fdc2b281128fef18d427a84f726ee1a2a2fcc51b141204f49c085170156004c27a84f7121617e45058a0d14822f0c5c28b9b0622064c52386e3140a15a43339393193a1a041cd87f6948f004c36f861117a213d427b89d7139a14d44e24a41941613d4055813d0a2e146c48585f9002618e415792ad11e2275c36f8a0505e210d2506c1b504b62812504c4f709f6069c0c548f191e2012c5044a0b89ea02ac09e85170a36242c2fc84f709f61b9c12d818b002618e495689bb1413163c2cb83111e3623c22fcc24505b62904526882f055e292c17885f904c9242e28d80ab002613d427b890b1412286c0008a4b0dbe4e0c8198e229413242c28d851709ea13dc50486e3140a388c34083971c7d281650286e2941304f428d85170e35242e09e851b2702145c00986350c721b9c37286110d1e0a54226871b1215281e3209240921704f428d9381015613d4520831b17da2e2427f8be68e37096417c451b8b1e165c28d871b0ea6242c18e93010026099c85f4a0580264e22485c13d0a361c6c3a982c51216004c48d491d9fb24ee248dcee309be42ba478c6391e991c6e28b891b11e21c6c485c51b140a0c444dd48f18a62004c9c1471b827a145c28d863900264ab44f08a070e3614c400986352212282448d471b8c72004c9568a0713c214c4478863509ea1c6c5d781a312360abc347844d27622ed41c1891d121617c47fe4a09889a1a3a38dc33503421c6c503c0130c72278414a471b8c6a14c4009891b0d1e113438d491b8a62246a38dc013178a0e0c27a82f913c207645c290bd12161c6a502c013269127862cb858f1a7218e427b84fb09f2387c147823d04760c74059814902863fda48ed3830dcd246e478858f0b121b94371861b08724ea2478c0130c6a163c2c4868b0c32044a42ac03709f613e404080d500511d4e2c785970476099c5f64647837e4ba228dc0ab027a146c4f08517149a0b6c32382af149613d452084f7148e004c857869d0fae1e8484085f91491191e4f084f51482004c27b8baf0c8e475485785f98dbe28da28dc51b05e204f228dc01306364d2228bc13d22220bcc42a8517063647541328bb28a2f145c42a8753027a0bcc00986350c7213dc2fc851b1c3e099c14a868b0d1e1b6c22690bf09ea0cd49d88ad28a37004c2c78597047608f418e81430292146c85786a9024a42ea2fcc2f3222210d488880130c6a1a2c36d8a87140613d427b88bb0e8e2b643d08ad321022b7228bc8550ea604f417991110156163c2ca84f509ee159447882af17da292c5768a8f14162bcc3bf85ab117619542e4824f0e8e2ef478087a1045a145c2fc8b3106ae0fd420c8417158121563a988550db21b74157863090ab1d4c09e9111002618d431c84f50b1213ec35588550d161a349b5844b0529233618d8bf090ab0bcc88882db00260abc5478a0b037e22ec3a3872b10aa42bc27a8aed0b5616542c482450c264f4c0f39207072e02341f48ab290ab13d4576858f0b12186430b938121d22c923a9c13d05e6004c31a858f09ea16245e188550ea61c544668bd10c321a2c30b938121d242f4545800115d923362c488550e2a1aac1799111002618d431c84f509f64dac14a88cd08961a32466c2670636004c2c785950b2e2334591823d0c264f4c5e58391082e2f241fa8a7900022b02466c22d215d1c56179831b2222004c2c7859709ea13ec36c86dd1ff22f449b582670c221c523a9c13d00262f0c42a82f3063618d4466875317a223c436d868f15ba004c31c84f5049e2ebc9c08295089a42f45694753827a0bcc0098bc30636215446682db09ea13dc29885650db62a1c56e8271049e1d4a466c0131236099c466491b802618d45e893730d164e32466d1110c6a163c2cb84f509ee13ec9b585651ebe388c38a485585e60c6c888801309ea13dc5038a0513da00045058855141214cc5e8891d1c46246c8574855a22221540098639255a18d427a84fb119a1b642b0856326d6099c47a868d00e2249608282949237444448d491da222004c31a8f5f12371b6c50148cda222004c31a8bd1275621e636c868a8e5f45b424e4715a72e4ee237dc14901bd10d69c991de84cf13dc27d81ab031504f61338bd70df6004c31c859705ae2f0421a84f7255a0a44149870f1c3e04f237dc6fb16ae004c5e08435063a04fc0a491150c72)) (q (ReplayFast.packedGroup 6 0x59e26f8bfc829308b487981331ce22f62094c4fb09f200d49b740e1834e08ac72440b9a1e602e40988135161a46045fc40b981c200bc31c84fb09f213ac5d0804302522ed40ca832d17ce052410a821b1652011c0b3817f006a030403c80290df602e20bfd37b02cf04a45da84eb174200bc0218195065a2f9c0a4821b165208547b080c1045905265fa816702fe1be438385950b1214f419981d902922ff45ec8b0d1fb22ca48978b73232a0b141f286a905f1059e28b8bfc829313d427d81d903be40545c54129845a094c59481b309d62e84021817f005e13d427d8fed018e2e2c0c9812903fa39c41318b73042a01dc37c8707014d04a627d84f51fda2e2c2758ba102921c5c5ec816703b2352403d812916e5094e116832302662f62116c131161905fe1ba822c829313ac0178ba10086052428086f709ee13e41ba822d02fe094c5fd837d21b62fca129c1b70d0e4b820bfc3750c6a18e427b8bf706f643740bf422d89ea13dc2e48bf482931c1407f82a717ce14e41298bb5086a153c58686f11652052411680b9003a03ca2a7c705054e2f9c29c8253176a153c1ba8ba1008600bc27a84fb1fda2e2c0c986f68de31c1429c80748a9f10d40d980ff00923a240388149006a2ca403a8b0c886b13dc27c80690186032c0638b2917ea2c3480f83f107ea153a129cba1032a14e40218735005e1bc437e86f7048a03fc02484f509ee0dd421a8bfb036e3d1c34180710be200e401a939504a51bf65d08043005e13d427b86f706ea10d489e8bfa8de303fc03382b5174200bc3788bfb086a146a378c68317f917261c28d9517ee1a1c89e4539854e2f9c29c86c317f914e610a814d06410a9e153832d1769145e27a84f70be217cc5fd86830ac90a9e5fe8ba1008600bc27b87bf054e145c5fd4501832a06645da850117f5146e021851783321bda280c4f509ee2ff4341911e88e305347e142a789ea13dc1ba8435054e2fea21ac3750a720df42388bf286a318e49c08292864701e404d42a7836a18442b4417f9cf62fca0b2c243141208fa0a9c30510ad04b61828a0e822744947a08bc0816718d49b4868a815714d4299877e802704b40558303002602ac17d879b12b1004e0098639255a054c05582fb0b1e165c27a84f709f602cc70f823b04864f4412c825504ae3fb402391fb0226281464e8e191db616542c483e9025a02ac00982fd02fe29d419190e28167004c31c92ad025a02ac17d858f0b2e13ec27c8291052a0b6c0b291fb05fa058c454817f047e02cc073802882ff13d45458153152219042d384f712f2091412c8a8d0a6617242fb8e871e9105960098639052a0a440a980ab05f6163c2cb81650096282411f885505b20be20b2c0130c720a54148815301560bec2c785970476090c023835082c70bf44c0415382a604b40558163053a0ca45d68a09177d058e0a9801317a5054e888812d01560bec009863909ea13dc0a98163255a0bcc4bc8a8b13da0c0c4c08a1b02ca05fc9c089e082ff165c27b817f141210d48d38bd1276a397485e417f8b1e165c48e823e82c704b405582fb0026165c31c82d10606286c2c785970c724af414893d10475054e05582fd025b05fc153812d01560bec2c7859702c628240a98a13048622540098a0504b24f4428b93d10c720a5431c835190aa235c17c42a789ea299c0968a710b4e058c12284f714d614c40bf911f0c221a0453685c9216905fe0968a7101560bec2c7859702c628240a98a13048622540098639022609644f393d105d62f9417c829510aa0b62096c16300264444096843517a6059619580aa825b05940b1911127a202ac17d858f0b2e28240a98a1304862254009863917a20c8c60d8be30d520a5460b8fd910aa2c5c0968b7c82cb13dc53584f514ce004c31a85310a6614d4536887914dd058e00980ab02c60cac5d74163865a02aa0a9c891112a02ac17d85970c72060416c870f12dd02ae00981630156054c85740ab82c602ac2c482db0d5a0bb4538415382c62f94055815314e229942c481631cc5054e0b180ab09ee29ac27a8a67002618d40a9868b26da29ba0a9c1630226184c29884f50156299c32085a727022824447889300262fc45e98b97175a1a74607819b02a61f5c3c7850106fe1bf4392817f042a0c6c1628b7f0242488458c81fd13cd058e27b80ab14d613d453383510a620a9c16d851b14e2169c34e87d70f42058c12286110de229b20b1c16309ea02ac533851b14e20d4429882a705b61a743eb878f2376058444a85970b1208340b2874b0156004c48d8a6482cb02ac27a8a670a3629c41a88531002618e443641638156225427a8a670a3629c41a88531054e0b6c34e87d70f1e46ec0b080130c72279c14a85970b1e10d41338163048e284c11e885505f2472c4b7416389ea02ac533851b14e20d4429882a705b61a743eb878f2376004c4f3864109ee29ac9c78a6d0c1e05940b184350b4e14043958267111e224c5d98b9917720dfc37e82f90e4a0b140bf92932781146e153835104ce02ac44a84f50026163c2cb863909f644444f3936b086a146c38a8bb305e60a5418d823d1fb221540928b668e2b0d4488884350156279c1538531049e091c5368a130ea60cd438a451b86a2444421a82a70d52004c85d44358c2210d2153c351015613d4009863909f6) (ReplayFast.packedGroup 6 0xbc1aa838b179201141b2846116aa047c0948b6c86a301dc05c892d089e0d440cb86fd11b21b5c05c8077089e1fba1a8c6350d1e163c27a858909ee00bc3a98b4906a219ac30d87c28daf01dc05c81970dfa18d4347892d093e163c27a858909ee00fc385866b0c62241448b84af096202ac45c89290c2e1b5c2d4864100260cac755470b96261c2c59647ef817201dc028878522de2d24589811f086a2de20cbc59709ea162427b84fb0322065c0d081a3033a06645d78b85173605e49c08e46832f064427b84fb17a2065c0c58baa8dfb02e437e879b80ee04c42278b4c8dfb02e403b86fd0262113c59f46fd8c6a1a3c03b80b9125a236409886fd089e2d2237ec02d00ee13d427c866b0c621bf42278f23008a2d1205cc455017200b409c8121026e30445bd8be102920a2c5978bcf007e1e6c60b83890cd6068c791479b827201dc3cd839308aa04dc5f0828b0c1e42ea05cc0770f360e4c22a84f509f20d5405c8b15024a04ec57e8b0902920a2c57b8b07007e1fbc307833516091fbe5838b130c6a13d427b8b170d1e0e2433581a30c623c8c21987c3922602ac480479b81721e6c608813916251e6e03b84f509f2162405c859507d60d541c5839706ea17243e1847f0f061fbc3f8813902762c3c5848045051e1e6a3f8cb15180600b409b804517c23b5414581a3179d1fbe03b84f509f216242ca83eb06aa0e5c02d803b19611f0e03b84f509f2162405c859507d60d541c5806d0f851fb657f828d160d1f0e2ca849d0f861f366018139161d1f0e22d846103d62bec09c8b60817302e422a46f18de22dec08f8b4a8de3049409a8b36854f302c09a8b46817302e403b85170b1e1654771814902521d2c026837b21fe105c1da82a716621cd437888be854f013409488d9054e1f0c29f87790f0a10946048bff16be118423f453f807a13d43e685350a7e1fbc02847cd807a13d427b88fb0fe2151402847c389ea13dc2a0853b11f50a9e02688d9054e1de43c2848118122cb460083f5083d0a9e2ca858f009a105c025803d11b2162427b82a70c3643d402887ed0fe61fc43e687c2854f04a427a84fb1fda39c45ca82a700a204ec0188b86911f223c092812317c10c8e0248322911f2dec09d8b6e854f30445c982a716c102e603b84f7017239742638dde90db0e1420f8f1f08fd02e643684f509f201dc1cb8355076a145c05c8bff111e06dc0da885597920cd45db40b990da13d427c8077072e0d541da80b90a2e18d427b8893112a15fc2b4888f16ee04a43a5847b16be118442a88d0912b01640db81b50e964f02449c86d09ea13e403b839706aa0ed428b81251816223c0db81b52175223e27a84f70afe15a433385f11e4121e686b8bca90db13d427c8077072e0d5405c85170b2a32bc6048059008e01348618edd0afe2cb460083f51186215636f84ee8f371e6c58b8b1315fe06741b247cd8be62c841fa8bb68f7f01140218ba28f3700c40168afe8efb06447248b948ea700bc0188b388e6b304c5b18c048e4b13d427b8aad155e1504551471b8c2a1baa38ac0cf1e691c4e3418f5c8e170f7c8a54705836e394a381c37d0c611bf61c593a48df7163c27a858909ee15949e9861c8de330341fa8c048c1f13d427b86131c45172627a84f906aa0e5422a454f8b4e19043a1453998364e2c607451789ea13e41c993ae8a0319042d38c82886b13d427c807b07be3ebc8a941298092036409441678d02159205cc4f509f20e5c9e3407782ce2dcc03b80b917f1059e03b85950e1501de0b3807686f718d4024804d08f5094e0238fc8845b185482140778b2a01dc5fc849d017302e45a1813b02722f645868e7105162ed419a8bc480ef08b403b80b9168618d424b8b730896048c0908bd9161a0f6c064828b0d1a38bc347422d81722d0c2ca8589045a2fe424e83e5027203546538b0c845b2ff403b849716e6048c5ec8121161a2fd433380b9168600dc27d84f904a62fdc1c2822d0d062f141bd8b5b0092034c014828f00f212045c5910916521e0c0cd803f1da90dee0678f3509ee13e422d846122aa2fca116cbf70cce02e45a1863517f61a3c116828d16b62e2c153cd45216d094e05c844b168501de318843501722d0c03b84cb04a6114425582a684a700dc2ca81050926016c22590b1093901de5fe825317e601dc02380b91686215421a86e51dc62dcc354812317b1094e21a80b91686163c2c4836f08d201a41c8838d17ee2fec1be866b0c2e2f1414586e517b24224888813704a501de5948435002602e45a1858f0b2a0d5c1bd83f1098e105c07a8b5b00ee2dcc24b8451021b04141cc849280ef033c03b90071c021c1405b871302190dee21a84d906ae02e45a186350b2a0dec23d881b08962fe424e81390e962c321bdc45b086a004c32284f508da2fdc228837b08fe127c24b84ab0efa2dcc381912f136226e431f8fe6886b13dc26889b30992134426689a309ee13e41b98bf3086a02e45a180f516b613d4230835d17ee266408284930a6a0e745fd4435939226ac1ae899c86fb13d427b90e48647034c74742a78dca2ff2129c0a3161908b605c8b430c6a03f4069822d0d1e0a2c0798bd90282048c5b9422d81722d0c81b844b16e604945fc422b81a63cc20c9c60f0ac905fe1ed91968293011c42a40b981722f140a483351769))) (q (q (ReplayFast.packedGroup 6 0x3a342e888870cb61554440875389161b7c3444725909a0ffc42546fda6aa183a1b4c6fd10910ad66f08a2483cb128c24e41698c8e0ad4456875303ca18fc3078645006e00ec37888eb0ee605a424f8e570faa1e34392875303ca1dcc02f80370076018c1b4849308ad1dce37888eb118222043b987df0dde4d5a3b9c60f0bae191484143698a6214d41b488e283cb079430747538c1e079430780390076237498c85110e2623ac29f85bf11ce18f424f88471f8e41f43e746698a1e23721c5c305055e0cda15ac60f0d661d4c3728753007237d402f803b00c21e043c2838b120e223415a87728717183c3c087850c7a191429880391bea1e6c3e187970cd20e2c42488c705d61efa3e1c05d006a00ec031844509520f8a334c03900762c942f186688f7f175c310479b895205a23c2c531007237d402f8037006a00ec03189030f3649ac055891506d2124c3c2479b80ba00d401d806309520e9c89983e28f03018403187810bc619a42bf8c1a8f0b12a4229478180c6017c02e8037006a00ec254845307c6124c3bcc4c708891d5e27083e28ea700dc01d84b508b11c969d3866c8e2700e401d87118b661442334c4a913fe38ca307c0370076183c334416980be00dc01d806302d2114a240c48107d91c2e25186b68cd319a4479470985f24c2237ec79711f91bc601b803b0956116236bc59d0b4e168492e88fc8cd313443ed4647806e00ec307c45909b6115a2e4c5a10d4114fe01b803b08b1145e2e2820c89030e8c222445f85e6355221acc2b024232e2213c4d10239108e44e93191149107e442931911190e2e2d385af10910df61788d5486f316bc32343658db21aaa1b0c0350076109a1afc04b008e16642c8824286a30e2c98a42a79cbe3f540c3425383e23e420f5c03509f613e412941938c6a064c23d419d80060d1422b419799c2000a0c9c38d21b9059e1cd860e81df1c4407740b9826a049459e874b16d501de0c881a1034606741a88bae80a313d427b8192800701dc0018449089a014428b90c080a3065c0f581970b1201dc0018449089a17242ca83eb02ce00bc05c83b500a20a9c09a8129070e2eec8768b61034210940208f1c83d7059c03b80030892437a0cbc00300ee065c3438f5c832f01dc001839509ea13dc0cb85650d0243320cbc167005e02e403b800308920e54226858f09ea162427b85f10c3a1a042b5806b032206ac0cb8e5d0f7e07ac37c835f06f20a9a1afc16700ee000c2248135180507ae05c80770006112422685c9076a1ddc0f5842506f221520f5c0b910f1065e03b8003072a138c0b4c4c70925059e0018469017201dc001844d167a11245a585c9076a2d140b48b4706f2059c212877702762d0419a8b3f169e1c4c5a681a1206a0a243a94167817201dc001844d167a13d427b85f10be62d3c0b38b4c82d301dc001844d0a2e112486040b980ee000c224844d2182014473880b9169604ec5a040b980ee000c224813502662f82028c0770006112422686f0800701dc05c84f509f2000c1cb84a906a9000e001819702d20142070c4f509f643d47f68b9480a3000c028819901c207ac275819686a3165c27a858909f64f0c5c141eb967604c4580405181c2000c0cb8b4d00a20a2487b416980a213d427d8fed09d643d2070c003032e0a34028c4eb1729000e03b80b9089e000c5a480770172047c5bc8051086a2c4a028c00302622d22001c19700ee02e449688d90dae0d7c15584f509f2000c1da8355089e01b4028836106ca116c0708af9166a07ac9ec40e186be0aac1b0836500da047c22d80e102622c3c23081eb15f503869ec8afc80a302e403b892d11b2065c36b84f909ea000c1da844f00a20d54034835f06a20aac2c78595086a452c04e841700e60384017811f0df22dd458e870721a1038627a8b45166e2c6c1fa915d0e0e1c243c086f90ef211fc2408031118a108c22f866920bd01461af8077125a1bf45a3802f06c9000e05c8077125a23640cb83510dae000c1af82ab02d20df41b080e100a21de4090841f089e2d1220fc92d089e0fc45a38b37084a0fd42f98b1b167a030e0618eb681c30d7c155836100a21de43c2878701c10df603b892d089e0f7c5a38b4507ea452c58d4169817201dc49688d9032e0d4436b800306be00bc02887790f0a1e1c09880e107be0d9479186fd0cce10942f8853b0e49038603b892d093e13dc5888b0f084a0fd42f885f315ee2c6458284df018606cc13680e104d611fc1be81d922222c0410a835d02d215344868ad686c300bc018802d0fda2be21afc4eb0f7d000e03b892d007613d41af86fd083e1ddc3bc8781090214fc001844f168a00bc08f805116ea00fc5ae91231655000e3ab903500060d8429a88db095e22c237ec45b00ee24b45ff846116be03fc0f58b77023e113c5a3435f88fe1e0c436835f17fd1b5e03b80b9125a13d427b84f91cba0e2c6ef83f106aa116c22783b507be21b4574435180ee02e449684f509ee13e460683511cba0e2c6ef83f106aa116c1da886c86a302e41a8879b162d0d46602804500ee02e449688d9089e2d3401786d6832f01dc05c892d11b213d427c81970dfa0d446098b17089e0f7c5a68355005e0e2c60280450daf0d9439a8129023e2df21a8c0770172065c37e892d11b213d427c844f06a22f345838b3f07be) (ReplayFast.packedGroup 6 0x17c02e803500760184031866924d60d8478c89210dce19042e78d3d21210c56008824d11960c5408b84231db222f2211c01102d2093443b85db006e00e470382f110a606ec123841f0b5e4ef4349803524a2023c1d08aba862b004441a824d806e00e470382f104e6473c1268423062a0c5c184c16920260c244264423806e00e470382f1049a05a43fe82470ff109362688169006e00e470382f1277a00d43fe88010606108c6138c5b058a0932211c1310242332c1628cb6883f1bc432388ea80a71bc4369805286fb227c299889c861305a4809824b10710936098811f1885054e0e18308802300441be874108460adc37e87a904960c1c0b4805d00c20044135837d263217640a986b3007200ec18d8d3b1ada09343d7845f10921e6c20f445f8b3e13fc8f4424d88461bf42ec8de1082a0932211c6fd0f52092c183816900ba0184008826b06fa17640a986b3007200ec22f8741084620fc18d887b1a7635b475784ff21151ea6008837d0f52117c45047a986fa004437e85d90e822134444879b85ba4b6a1bec1530022247c37e824b06fa00d40b4805d00c200441358c63006e333c37e8153123e41d435980390636381c16281271a391c2e01c803b24ba143c2ce91c286fb004435986e70e161b8a111c3c11ae900461be86fd02a6091c00886670c8a4a943f3875504464c2416d838b1119088e37e830706fa004432292a50fbe37c40ec8169277a091c0a98037006a1ea43cd82f30846088c7cf811f184d1ea61be82e90dfa0df40088645254a1f8c2d581bb048e1cac0ec8169277a00dc0f387a9026233223d4c037044704c409c928d199d004637e837d048e0c1c0dd85d902a6004495287e30fbe1cac3988df104461ea498c87c712061e6c17982db114646dc7cf47c782a61bf4183837d037617641238011254a1f8c39882230f5207640b493bd006e00d436c87bf999e04c463147a982f6249c1ff891902fa2232008c1530ca22234326865106fa07640b485b500221b6483d8886802316d498c86fd060e0df40dd81d90bb205a40088015120624542d584f70bba1e6c17982db1146075c8f2901c86fb0df4984837d02a61d94428920b0b72091488b87a9039222923d4c7650dfa17640a98169006e005401c8061061a0a640c3888d05560ffc32891c712311d962da876486fb1bf42ec815305b61bc4428837d03861d24446437d82a60df4452479b8b6a4c243b2c6d90d591d060b4805d00c20bdc135920a8dfb05a40a986f110e909360b4824d107115f61738571861a1ea20a9c53f093e191c0a985a10d6600dc01d857d0ae21d9437e87df0dde3e5435088dd05de3e9442346fd8c8e233c3278ecf02a515f6323816910c614fc24f81530c7a4b9c3e78de11d5e22020a9c1530c8e239a126ceaf1079054e3df81690e26054c12687db107109363df86fd0e26054c2d685d9049a212444e81bb05ca1fba126c7bf0dfa1c4c0a985ad0c82093441f82e10fa1093617786410e821a743e78de11d5e21ea0a9c273255a0aac01b80391c0e0b6c37e816900561f1c3f4883910d21e6c0a9869d0fae1dac250808f0c8216b4940882f0afa175c12683c91e7e0f2a3e3c273255a0aac01b80391c0e0b6c37e87ed10921f1c047862324411fb618385d904e64ab415580370072381c16d86fd0b5a19042a7882f1f06091c327884b213a21123dfc03700721efc1788e068f7f00ec7d285b90dfa16b40b487bf0fda216444e85d9060e19047c1865110f51fb601d8fa50dfa16b40b48f450f5221a48d288568f7f1a6401b803900760b6c14c930900a61a1422b479b82d200dc01d86450c9e21cc3b288608f03177458146fd8dfa05a401c803b0f7e1e6c28887ed10b622cc42083070c82169c3c082db05e2401444b47819aaa1e0417088968fdb00ec01b84a908b11ea60e187a88f7f1bf40b4805d00c222dc426826b007237d447e86410dae05a443780350412389c16d87d111411bf60b4803700721efc43788b71bea23f432087411142381c13982db255a091c18386fc8f7f1c4c0ec8169006e00e43f68e0704e60b6c95682ab0f7e216c4598247060e20ba3f6c1d90fda1efc44b47ed8b5e0b940df87f50fd91fbe18686f28fdb05a401a803b10b63d1493586f30bae217a3edc86910b2215c32092a88f870b9437947bf80764aaa3cdc5b70b7221023cbc03b1d3a0ffc47c47859d9e1ccc9734781806e00e49058299048a1bf6155882e8d6f0c141278de31d6519a601c803b0b7a1442307c5cb0bed0d962da836486d3172c749416986d21bc40b443698c8e22020b4c1690dfa19a41b486b70f0223f430788b30b6e014c36f88dc8c1f183c182803b02d200dc3b288d30c1e12843d587cf1bc23b2a3c0c60f02d200ec01b803909ea143c74e8553121e0bac2e892db114209cc7e284568d6f00ec4838e9d123d19a601c803b0cd21adc4838fa310a11ade3078037007616843c088491d661f7c377837d113a3d3c82546698c1e1e14759860f02d200e401d87df0dde1eac3b9849f0a621adc33447858b4a172c32880390076241c287830513b51e0601d80390a2216fc323884686d305a401c803b06d23a7428885bf10991dce2e58e931d0a3aca37ec6fd0e1605a237ec6fd0a7e127c7ca86f111d51bf637e8169007600dc3b287cf1bc2183c43f8f251112)) (q (ReplayFast.packedGroup 6 0xa9632882a489cf139c991489f84e60bcc701488b911624f244ec3b1076600a244cc27502f1225e2da82f31bd922562518dc8912712ec4fc42bd83860c3415e4891a5323aca446c2df1bd5222e25e89f891131ac4443c58b093922161d8862e9103065c31d487f868a000a43dd3051f6921e60bc82908ebf18fc3af89de876f172c0df824f06020b7420a8869203a1ebc1db4877860a194417082710cae46643e7904a90eb0bac0df901690e719643f28f0d26b21a2a036c06d1f5106de0d881b7052916c62d88e7c90df154470241959bee1152077c1c5262d002e1488275030d002627a863a800f06540058707014e001c00480ee8e9b18dc3a68e170cf63cda436c2df1ea906b60d682908073155477e909f247a1a2c3448399020e00e2434c1bf0b96093c95a91d090c717742da859a90c316c4395876b011e384242fc34f01ce00a21d2c3a506851b5624586d50cb21a3242dc02d0062093c0f148598ab63f0242bc07b02391f4e28482948d3f0b841808e7f0fbe37c4377869f0c521f4a42ac02d00660e842d1841d078d214e3e28e911e591fb62d1841d248d0c3e18787ec90a316d436c8f08909f16d46f6484d8b7e072417891fd02ee287c8f740a99f7202a202fc0d500bd004600889e086470044191484b80223c5a387c0110e1d21260088fe48c5f0044317473f80221cfa423c0112451211600888ec908700447e7484180224baa41fc0111c1d20f6008922e907300447bd483580223cba417c01122f9205e0088f14900b00448b94801802242c23fec01120ad1576008855c8ff3004473247f580223a5a1d5c01107551fce0088e948fe3004474747ef80223902014c011005101c6008807084471fbc1118d7d077a35da111c3c304451fbe6308c5f077631723f6c17d0f911fae6b38d6507ea32923f4c5df24ad1f6e47480028fa319046fc47c98ba63a4494d47c780220e647824423884605523d4c59f24391e8e32593068f3716e43e447138bc21c4a0b4c41d02d114ae2d391a482c70c140b143af8b2214aa031c27300c501761d7805c8f2f0bac8a4474182060414348472d85c648fa392c0891b951c4e1d192528e1718fc39647098d261e8a37ec63f20b51bc62d290728daf0cd491b46698c7e46e232bc3052379191e019913e8c67012c89046258b4648c22e7c1f92305156600892771dc5155e2c3858b082d14fe05b88068a170bcc8bb445f809a0124242865d08f510a67b786811ec50e5e1cb83530ad50aa649f893706ba24e2113c2a9104a10a42db83a30bc213e427b800322aa0d1420b926b2146446c12c8fd8810b089c0424453855220940da84290b6e17841d1920907ca031c1a280031d463b1413144238022178c70f865b0aaa38c42858e4e883f0be41638294877303fc07980f908ee036a1c4c00316160ef45f4437d8ab239821b0c0111f390c5619d837706910c268ad910d08a50936139909c845b0e6411641d18b9a1e843b8841d1f1105a61d085cd07ed054e2508ae2816b337c0988c7e80c70bc41484061866a2f1a02fc145023901760e880b50115014e20e8a76807700440388f15036a1a2a01cc0110196386478a868a806f16cc2ad850c806b0fd4056402b8aae185a00acf551dea379a008c169002a004426887fc802b00d400a805d002a00d401d8037107e3e9444e841f002200e42dc805326120b6c34e87d90eaa1f543c6873b0f9e228c32084f10fd61a4c01591cf10f609bc32582af260e0a948d086710c660cdc0ca838925fd005601c8011083e0b8417f80150b72014c02f863d239e09bc82c8f030fb2205c34f405f802200e400a85b900a600ec7d28903083e46c44454015807217c401b8011006a05a400a806100be213c18b8187107a0c6426a84d70e4a211432b884280bf00d437886670e1100e601a8063100a017c125803880bf00dc20f803b00be2132031c41f0076018c0a9803904960c2402fc8891f4a46c447e403985fe107c17081c30dae017c01c4153806a2262031c4c5002100de01a803705fe0176181887a806f00dc0b481d9277a091c20f82eb002200d400a806100ba2274320882f030e21ec15788a300c622842e790910a6248541be406380c205a400a8187002200d418b86d3063205347638d4a80bb00dc0dd8247083e0bac2d78169002a018402e805f1df61a7448188fd030e22140a9879680bf1f3c3ec8e0d0eaa0ae419b826f05564ab202ec1bb083e0bac2d7805d1fba121c15587cf255a383413782b880bb107c17585af0c52416478187d9007314fc24f86a0806f00e417f8036807300e401d850f0a6214442d986690376091c20f82eb0b5e00d434988a1112e173c38590910f621894377872915c20ee43504037807200ec28885b3083e0bac01b805d2482222202ec0390076143c29885110b66107c314863d20b21dfc3a385531e0222243c9890e806f00e401d850f0a62091c20f82eb00bd004601a841f002205a401c803b10ee229c17082ff00ba214c123803712121c4c28789210a62017e2e7870b21221ec431492fa80bb004402f805d007601840318fa51e3200de20f80350022229c0b488772362224201ac41f006e00e470382f10022093442985af02d221dc16d8035117a1284928872b0fae1a8201ac315002209340b48877006e00e470382f110a6091c9de841f0de2) (ReplayFast.packedGroup 6 0x13344dc86a10fae265c0e889868d4b1bac3528dec93bf1a0480d49019202002a489c06f208d17de00585f71203112c24b84348bef133400584a9001613a42f886a908923e94480891309a21b0c16d849f155226e435087d70f42265c53c85cd13be17da545d3d915f2047c57e4a79936614cc4d84a6d827204946234a47850a38a2490c921066a0ccc6684a0d826e31324fcc33518c9002e266800a879b11a4461433f986204e4674400b948e1a047e0800a83f7092c17f82df1ac5002e360800b148e19dc247848b0be20cfc1e6844d03f50f3624585f1087a1714247844500aa1f6c22c83cd0c760d344fc859a8ffb04c409a8c88867f002c5238677067e1ff422681f7141a16242ca83e521fe32ba506c67703ee18ec06b88e704e620f681884d110ae12723fec33f0d86291c33b848f0fb629ac22c84d1143a12748128f9310ad18ce04b809922cd0cfe0058a470cee0cfc22688e90b12165c2ca83e501ce0a3c10683d1994e12721d4cbb917960ca45f4433f8d82291c24786810fb6014c523848f0fb6002c33b84590c764ac43918a0706aa13448e9912a84270a3c10641fb887a40f42e281f707da165447441f7841229e447341ed888a10f481e80550b8a29b41f6863b069a09dc3fe4053941a1162005ca470cee1a1434086c30d8207b40fb800b0226239a005ca470d021a1433b86c30d8207b40fb85f1001607c41008633218a035c41e859a8017291c34086850cee1b0c36081ed03ee11342f8848b091e148c24892111562035c10991fb0016134424e811d242a3b84043824307c629d4029893d12ce14cc4b2400b834e245c12b800a80a72a2c02988a705fe0b7c6a041f7889a17c4245848f0a4607dc0f781fd11d218cc1f1846901ce07ec5ae8a0904572e5455741fba06e08ac3fc41ed8d821b0c2f88a47091e19dc3ed83a907a207ec0f6833e87a31b0453587db03e2080489d859b22520f4422c43a98fb6123c0ff81ef0b360cfe31984590c76286419f83a9105d2ac62c4859704210f0e1e18c0c955f17c421e939f07862a2c017937c87872c441e18b8e952313d422688e70a212a3e76c92f50939009e90a836b004e061a546c1f10402166a545cab7083a2a5a53cc5890b2e083a53aca7518fa04ec6494a75826e04e46dd4a71a2ce0272537ccdb023e34a2536c58b1f6d29ae5358137026604ec6194a6ba40604d409c8c2a94cf150429d8aa2949b44443754a4b874e0272524c05305fa258a523c40d141d290681284278112109a507c4e326350e3e1c78370805f000c09c83bb005d28360fa91f512390d0690a852906821492505c335065a3632503c5c507d5281609a8139186927fe0988135184127e60e5882e923f0cb448f416382c6256c180896e923f357c09a891e93db39ac01448af99fe36141518d4c8447006c1aa8223115d279e10291608e47162c39149e1868600a2492c68112150c9e4f08d8d064e361a48fc925123d249e7b1839d124d278619583311b45103e207849c93bf0cb419a8d908acf40e48eb40318ace277a017c34b15fd00b60178031005a30924efc2411dde124a0f0c00304122c145d88bbd03c22e0a407c80f138214ec4de49db871e38aa49fc4f50a1e3954485493d927a363468582a11aad24f649e8d01053a33e249ec29f0546353a42ad11d09ae43ea407c541268d20262c68d788fe3202442a880e81bf037c3f8492d849e24ea48dc91b1b0e0ccc6ae492984964d8a493c56d0aca06c493047898b9a1e2237ec6311346192431886fd1361249619a832d19a5248666383311991247e665832b198d24761a280030406081c0fa850d1432166a48dc331066a359a1a0c34106d50f0e0018c0b07860d2e01884ff07060d2a48cc71702d5245e02581a700e10d7e1af882e921b24343184915809601c2489c6810dd5243e49d89b912ea26c45038962846b38f411a831891af35741958d6e9163235c45840c1808e0304038490d8a764afa04fc393013d242e1ce8492813f032404f44818902111a484c69d0c824032483c245066637f2482c5e92479240e19a8d969153141c2e348a78be222a451041df83be229a480c6850dd523f67bf84589127093c449483b849e092c41d409fa28a027a47cc4fb0b1218e48c682948427084c07b48f58192111a09fc13f1d6923ce23a80fa8e9f16dc3a741018202124a478c0331ee123b636186e491d716242ca83e891d30a1431d48e7850e18ea471c1a324911ede0478942886b10d409b87b691bb198c23d44359d5210d2003c21b000d236e090811f186d236646c88db192a0eec64348db877a0f046e748d99b9a32441e18dd691af326c1fa8ce69163335c64d8cc1196a22c466248d3855e1ada467c34d005123360a38ed891974dc401448478da6211a1fdc35d0f8a41841fd40398cb600e2464c1c509ea16fc2cd47c3837e1f0a40fc5af103d231e0df82e50e91212e023884a918b0e4c8214715870a1c52461c5950b1e105a460c509204644e2382c04d07221c1245fd0490be6214a45ec49702a122e665d8131189122de0ad818a9167162435548878956221c78448b185423802456c5e7082d06ae02581ab00e122a6518841d145107860f088a789fe222a452ca8100a7014c53948a39a3a34cc2f98d36914329541858abe861b0c3493e8a86861b4a24186830b1421))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3343fb8491091e1964493803111ae1b2424e863b0b16102c21a81b5091e2a4413a8e5b07cd033626880910062133424585f1087a1a1c1d4409180161964248848f0062033449380910da3112c21a41b7836e0022048c00b0cb21a2c0488ee3081f0a0431d427f818e00ea048c7db091e127422c858b01222872066c48b0be21ee4245800b019a112c4ef41b784fe143a066c00b091617c43dc88a281231b4434540318976282c48d81b709a2033408284931eee276c4858241089611342f8806d001600c40ec804f11b2103c4868cb31a6e325c6ec8dd507ea0242507c121024a3232506d0ab02a1282e25d81b7001617c4066806d020a242c22588a3927e04944514a0580b6015c24941b7836e033426d85f100da002c4efc4d10c5f1334317406d87321384036849291af235c36541b7897603340058241093a0ecc04e81b6819b033422589de93ff0a2c34549df819a196477188e8927f375c6c185f31bb9249e06390ff0075246e0fe91ec8fdf18ec13e868a8d4b1a943f748d78b2212720dbd15f01dd033626680cd001617c40db8659110e099475082f8836f002c24588870be210f4066848f0cb217c417c932d1bf609cc27b81b6914f0cd466b47ef9a62047c674472fa1e22d1a352c135024a32f2066c4cd0016122c26885f1087a1a9436486590fde033405d872f044506de29c81b70ad11cbe2458ab2819b122c2f8843d0922123c397863b04fa1a2c55980cd03fa399a066c1c51a7208f406682072276166c1d8882e8fdf1c04397c5f1087a2acc60747018cb218ec16183188d4b002c24586590d9617ac2f8843d0c5f2acc2b3cceb023e34ca297c11f199d14a692582f889d3333c08f8d1c87c304d409d812519710b461f0813b05a10f866b4813918b1002e266800a8457282c46b402784e61af2005c4e3004e08ac0058241014645b476c422b87c208ac27484e30e5d08de2948a6d18f6048469540cd835608dc0664529824604ec506422b89d2291c1c7828f050a134407a8105089611342f8802709c61afc48989df092624fc474805b16ba436411544e98c5e159c2f880270a5213a435245298bca197c47e85290a5e1c047fa87ee8c5f159c26880270be237bc32f84f709c61bac35486a705e644ac317456789c6009c4898405114e159c2f880271226002c20f89270dd5229e45385f1004e2a72453c56708b118be3608a410c5e1272376ce1f116e0a522b3c027072a124c08384491226002c2f886eb0ace45dc20f45678be2009c37583950dda0bcc35383950892277c35f86c11482159c50e849c90132814676813119251fce09d813918ed1cbe08280270482244c39f89250a52112c22685f10dd6249c4868a748e030a6438084588da3450c2864095812a04e409a8c268acf4ac473c43e1804e17c41f086d1096a170412092ed20550f860138a0e8447088c61881211979088e08f81311895035e4ff8c98812b31840988ccc804f002c2f8848b091e19dc11183e1089a112c2b3903d109618ec06b82750916123c81e880909221a0436186c1004e016403387f30e5d009e7ec93dd13e6015404a823f0fe627840138370909716242ca83e48acf002c11183e1091617c4226844b07c640e4248884b25da015444c867701ae18ec13a87f307da23a42b386850d86038c89681370272499c6b448998b1216541f6441f87860a4a1f0c68104461b3433b868500161b0c3608899083e229c8b68055123612a43ed845907c2290248dc07b214e12a4475c7db11fa409446748a78d02002c11186850cee1b3444c841f114d233e3f988cf13c1229e2548a6a883f385c17c841f058e229c8b6806711d5229e70b841f05f20b1c24585f1114e40e4475c17909f618ea453cae7089223ac6fd48999db2088a1e1c8990531088e005822323da465424585f1087a1b3433b86850d862b0426883a99566246a1afcdb3026e3232168c13718c10a0e16282f884470a0c225844d091617c421e86cd0cee1a14340800b0d861b041e1822306be05240b28265075218e4361859705a213445248aa886bf239c6fd850f0b8e2902111c00b0d02122c34286770d9a0a0c22586c30d820f0c2f8843d064e122c141844d0896002c34086770d9a1b0c36083c30be229d488c85f311ce18ec287822304ca12741d883b306bd088e225848b0be210f424782230efb221424e43c38be210f417c88e9051e165c234924b206e05245ae81650efa229c1e141658b2e0592453c5f104ca229c3be90ed005e4d2a141c6cd0cee1a140058ae1092e29ac20f828315cf1f6c31d4ae18d861b3433b800b086a2b0617c8abb0b2e492a55dcdfb05f1037e31c80de956f20bc1494ab3930e10744cb40078542001a557cc590662315a554d12517ad2936266903c9497371c1958d9a804f3ddc0138528920344ec5254205865a363a0f9c1ff1ea103be3dd8cbf024230ca005c00b09d203bc2f88a4c81df1b0436189010d0a002c22580ef092a044c34281f30b36081414c41f383e60a62480c6850016112c0778203040e07d436093870bef12542cd40ef9202002c27480ef0be22a72077c0ef1201149616f82ed12fd03be00585f71c521a0490a85291bde3ddc22484e90be22aa42e28e4d0a4a0fa40e5882f06ce40e40774aa9801617dc3408449009e1b342748aa905b6179432f849f09a2) (ReplayFast.packedGroup 6 0xe21dbc5a3076d017e040805e8847012c21142e185c218b206ec0dd149105962c781648e3316d43ee41b183622302387c4f710c508b6276822c8e032afc20e8aa08dfb049432fc121162917ce18182ff12b517ae17b8fd88bcb051c2b6c061114635ca163c2c70e1e18ea2b4cdc91b3a0ca46c1455f870e1532143c7fd050d05b6533816c89d73a04742860e84af161c2c6823a84ab095c12a807087c313ac2af83e1024632fa2afc13309d713ac1f08cdc89d70f8408f8d2a87cf168494343e386be0b442f98a7486bf1fcc1af43dda30629aa1e0c3dd11ad0ea644e849c867f0eec1e08c6906563202166ced908790a1e617813919c909e6025815b119d09ae19f8131026a3232119d04f0bf506de2cf85a5111506268d68c95024234d20b6d107154d04f617c8203052902ce09a818880db01b4083829280db0a4c01dcf5b052d00c646d83e71981002e38c816c8013002c2f8803100760354225800900da113405984bb089a01ec2258241021a126c53840b38cb2122c2478a4d109647ac6fd86cb028e215a036c0090076112c036844d0eae1eea036c4cd0076112c004844d07c6122c2f8848f0a461964005889911d2103c48382d08013133401d80090976134408284931eee242c22685f100da002c059850f075102ce01d8105001212ec2498f770062134481b800b1c3e0a34119409185e6171a004c0310076112c06a81050016196400490ff194e4654247827f11d2103c4738063107900262f880b3001600c401d8659036e00242e380910d92035409e84f70e4906de22586ab0d5e1624474413d807600c404881b70012123c2f8856903621b2434380b301aa171c135813d0e4909ae018809101660a0a004c0310122051c0db86870916196481b800b0aa6157c00488b7099a08ce2f8843d1566258c6878d5b0542365a048c1b70166123c01d844d0916196400585f11e1a1b2c2c3858f0bd618ec474843d071e08cc711828709a20242119c2870a2106de059848f0076113424586590896041400585f10d160a2c0db828d0502103c275902d1cf608cc82188d9164a1e74551423384d60782059c03b020a002c2f882330d0e09e4364856d059a16242cb93930fee02cc56f820c859b002c018803b046617c413c856d028e123c32c81050c760b3414388e90412388c0da8def00e2095c18c456d8d9200c401d80d509ea16fc392427984661a1c24786591e1a1b2c2c38593152221cc71190d284671964345828b081e0a34558403b8062125c2f8800b006200ec13c82330fb61c042b68f0d0bca197c812873700f61bf471047378b8a1c92380c03b006208cc81086fd8976090213cc031092e09e2284c82f052d135e362863a84f312ec01d82791c2e134423e8459068a1bf213cc03b04f10ea64078ab31bb109e60188241204208ca0b8c73702e227b2119c031092e002c20541ed9b3a0cac6e4403b897600ea0c4c13b19bd00ee2f8803b073229340f6818900760e6432c8031001617c413c86c90752133424b8459087a40e43ed88fd07ae4e8c1198e38875300ec01885f1099a125c826843c84f33c3436584cd092e10f422283a906a64e420f6c659006200ec1cc85f1141609e426686c9088a125c02a845907ae21040f642798be21ee2135cb25112507b624b84cd0fb6116421e83d7148106260c4868700760e6400585f103da410c06581b5121a09aa0f6c5f1001600c401d839903121a1c13c8659099a125c22c843d20721f6c1a9927510e61c040f6427989ae051c21e9039143e21ca0c4c03b073217c40c484cd0a4506260188507001619640c4820922861a2a0c4c00b0cb21fba01dc031092e00c432c818909a21f6c81288570cb200c43ed8a47007600c40c484d1140e196400586cb099a163c7e2902510ae125c03d919504f2388402a88ea807700c424b8659140e00c43ed90250016062426885f1007618ec16688568a0f125c3ed403b89221a1c1ce86590d96125c2c785ed00763f1422c9025149245fc0d885088817457c9394189831200c40058507074e38dc20582831439141e0c486c909a2281c32c8031092e11643ed90250c761c941668507004a41b20c4c4d1140e1a1c32c803100161b2c4ef85870b1e17b47e29025001600c481b849708b213347868a6d1566009408e906d003e062449e896294db126c24b91d314d5292603d82c70239281e0188497140d291e166863a940f196401887db204a1344503863b04e6215a503c031140e287624b8a6a940f002c32c868b0062125c3ed8a06941700c424b8a6b0016196434586cb0b1e281e13e863a93bf1b2c24b8fd28adb0e742b681b122c518be3178cef024a3302493c11f026634b2486c7f724ea09b246bd13b1c41228e1958d608a13142443947bb821a11341f140319db200c205cc0b917751b4660c812516fd03be3dd80ef024a04e4611462f823e04d469a40df808e1d9c03c80de88171714503844907d10f0e1e19169105d083e2e2820e87cf04c462743a98b0e4c0a154c2a30542364a0eecd0d19f60a746814091956636d46bf8dd11a8e0774154403b818e39a402c803a8063024426880310896136c2f8806d001618ba018c4bb006103364838dfd06623582018c0310122090424e8ee30b1616448f88236812300c40058659091e124406689270da2002c2f880910d0e)) (q (ReplayFast.packedGroup 6 0x2b8c477830124f215b44008b171b55056e2678497028a051c08582e702b62c4e6f58ac882b71b9c1738b13145208e402588010ada19fc0d4863b02b60a040594b1382162c4c400856d03f62c5e33f86870fdd2c4e70488f6962323f47c04a29946e28a496a87b4961f39c4063908920412c3676e90fe917322e4090811f185905be17c827502de0a52585c6770cf64d6a3dfc4f10c82389451b47618ec21efa583c67b25ed1fd62c78fc4816702cc3fa8dbc960b0e9c8984b039a5a249c0928cdf089636f257ace811df2193c52b444388862b8a55cd0ff110929365628add14be28c455c830f15a92496526892515e902be72f80ae9603162c2c886168efb112c3be43ab87562782444c4ab1111248e4918ad8854f240424e415b8472056c1538e5f1ce90a9e0ad82a705f1049e186812692974b948324949842614a2480c58b0b222402195cdc5065636622f9c5f312960bf44a44afd83aa022a57dc1b50d1d2be6001834511312bde31a868e95eb162c2c8861a95e71b943c086e695e316847e5467d8cfa18ea557c58d0b26186a4fccaaf066627e2198caf11a320cc468b4af186664952577c6150dcd2ba67d5802895832af45318a35061e2b5a554c7e10f1a1f8c3c7919a953b4b9435a4a478b4e49a24f3ca73154202dc52946498c922b220a9c15315412326422809c918b279c1e0c0c90782465a450cddb1a2211846e948759db24ae242ec0e70751201609b813b19291fd6059813319dd1f062e0902a8bdf17bc464474f819240821d7c65b075d19ce3398d488e4318f47e6466f8c8a1f0433746b1948e27521f1d06d218e186a08cc19702310c9e327865114ad046608c83270e2645dc35886af211240bc22885870b1a16d437492b906a213648ba8dfb064219e442e86751c9e1c842ab91cd07c626d2193c3270231118e96d8a5e864f45dc3589089205e11442c585b508aa12741a880d52572118c2678147028a0c9c21e82df06be1d3c48f83010272369a3a7cc7518e6307c1fa88a088c7118c26c47218812231411e4713822e1fd2193d0890d62133c357858b0b6a10f422a849d1dae22940a383270cf2103a231c3512256047486380810aad046608c86e708c61fd408b89b905da26ec4da89a30b9616846de87f5022e193c34f8f3714ce26c234fc4a1130d118e08c86e708c61a7c1768dbd0e262a1c0a98aa1119a2ccc6d547139b7a1c4c53d8a810c9e12842d085cb14e63cdc5338a7c8e272b046de469f958e2a145718adb0c9e0c0416f85cb1cfe36f43ef81251be2489c531446382321b9c4dc82ed1b7a26ec560897488a716842e58874867b1c0456e411988c61fd408b84d908c61fd434f87212546045c1d681191376268c49d864f159e253c99591952196261a08cc3ad08c61fd434f87210232046c08b84a1067a1b942298986867b12844c385e10b6e48243a787131c8a3f6419e914110091c8608b89b88d3f2a74231caa908c6133c34f8a7b150e2a1453b82ed1e5a1f7c3778fdb0fa229cc79b8a7c8d3f2aa4267846305be29b4574869f15922afc3908aed9efe1142390cdaf0f023cca34fc3011b4e21dc0a6814f1bd6341c6558e010bae3af434f87df0c461c82574cac715c60c046d38db7099e11447bf814d1b5e11846834ab18b5e21d2231caa908c62ac44f48a7b150e2a1432784a1159e29cc50b92ab1db22b9c1a6883e9563118c554927915622b0456481531542133c76c92ab028e044408a81411efe0d340148ae7146e0bfc6d28d0508c23682573c1cd26792b8656f85af0f86175c2508a9295bf12844f74ab1958e2b8c55884cf15792ac6500830125361f7c6f888bb14c51ef62508a9688c72aa493c84cf08c629ec5438a8514ee3cb43ef86ef0e8b1a7453e84a11e6e29ca231caa924f21a5c5588adf1592054c550928f1db23cdc51b810b028e050456982ff245a2f546d28d050c821d1422e84631e7a1ef256fcab124f22b060928dea95632aa42679279158e2b8c55e830125361f7c6f881251f6a298a554d27909b226e44ba83ad093a042c6f589ba954f16b4832484185662102551cf2721c110c621b843100e12a763fa8eb9022e136253ac1c7005129c606a92cc94db1b946de4a678c821882453c8a7150903160629322949b162c524c5910c39291e849897e8697000c1a58647171905962cb858909ee13ec0c78e1f266a0592505c097119d281e543800114c9277e1e7861c927b2b4c53e80b714b5229e4538ae2923f2a840478a02921b2b7454080b714bd242648f892a920f02dc4b148fb8bba22dc6cf460187d618042cd48eb80062c549dd83bd0c2a302a37dc58f0b121bec30b46d795020c0456e42058dae08146af48db95c618b456948d7873a0e6430d48c1873245ea45bc39d0732187a458c00307060ddc60248a7816e298a451c497151509768758b7e84b7096c12e8070913b0be4449c25f04c201c2439c5ad1f05218e50188bb14c9110e5428a350886298a420c2b100e1008e00f8022907b13d427b880f21711ff65bd813915f91e763ce88fa8fef045c17c47f38b4245e42e447dd9986086410e8ca2824f338c64281271a5d0d8e19d837706c505760ae80288ec3229c19a8f588eaf34fc63847378ec20d8a078c8b1023e33d46918c9f000e3452067c0cf01e11c9638192ce8c5b169c48440398b6a) (ReplayFast.packedGroup 6 0x112474e8ad309e22b8c50185af0d262a842678abf074209cc6f2929d146d088e0ad844b024e03ac76c8222824f03ac571812f14060bbc224849f0922056c0938e9d15a613c43e887d7083e2a1c76c8fd915c6280c2d7869315420284267801d157e42941d081511bca0c4451b441f95a61f443e78e0d10c5049e097808d01d62b8c50182ef02b6049a097d33b025d049e76c8126825f112c22480eb15c6004c0ad8a87083e3b6455084cf092a2afc1118e9d025d088e56e84cf059a1c04111441f81d62b8c54382e70892004c0ad808d1db22a8409384cf092a3a7455f812fa3561efc569412781d62b8c56e85a1093e2a842678abf0e020e841e4876b0fae0aea075c0eb024e056c0974127883e10a4093815b08c6119643a818888c719dc7718dfa883f10a409380eb02b6118c76c84491d3a112c24f848f0922133c232843515160b6c19382731bf64a74816867f250a0a543b0937f14660bec73f87df0dde107c52386a088cb465c8f680a10c3e007c343936b04e60a52231c44b0852049c0ad867708ca3b642314465951637ea231c6770d021a14224844b0146019c47c8dfa88534cec093441f95822b1a1eed27f25110d0e2f1825923910cb666f811f1a590bfe327864d1585049e075815b024e04be36c8886824f133c075815b024e04bc43a82f9046d04be24e83b11dc63b64247805303120bfc4804053893a16442cc858b1dc63b6424786810cee014c3be88e911ce43fc108405381de014c1f0412782b63b64075844908963a74093901105f22c0c21a86850146019c20f41278896112424a815b1db2123c24884cf01d616e4097812721fe42cc449909f0c3e0e3c424834305fd049e54591ab0636049a17fc26100aa42cc04991c90c3e20bc3fa412f899e056c76c80eb08923a742258495091e1244340867705fe4c8c097825f04b2224c79488ef10ca226c2d3857c825f461c2f1812e85ff16e4130812f0bc646ac30d80c9151504be17f831b025d0bfe8a590b3230e163c55142c388c627f215ec0ef0d5210d213cc921023e0cc212dc6371e4d04be18688b881d7123c0ad8ed901d6221c44484ab0d0219dc771849d11d216440778459123a21d2075c15b099e0b3476c848f09221b9c0758279099e4b9417d86bb0fbe1bbc3f187a10dce0b3476c8b03025e0c44161825b205a293415e8abd14fe2a7a15eced905764cec24f8875235904be17c812f15b62af454f92bb1d92159c1458902825f0aec34e849f0f7a18bc2268fa481d704bc15e80eb05b63fa495142bda576370c1828a6281d74b9423e80eb158a2ad454a841d0942370c19687f2825f11f415e812f24f203aa097ca85257604ba15ecac5156a2a5453d841d025f0c046e140eb95e24b943278a9d0c421f843ef86270ef61bbc23382bb01d648648d6412b8fc61f7c3b58df120b204ac09782e715b62af454f92bb0b46382a15dcaf10d41096e5188a3502e328a4515415b82e2004c47b815b028a125c267811706ca2afc5438ae305ce096c50182f905764aac226834d1efe0f74535883f23c62b9c93687ea8577054c48f919518f5096e0b88117150e056c24b836515c60b9c2678abf028a051c0858f13146e070c91682ff0bb61d1c78187d904b63d9434e8ad284b72b8c0a98aa10c561c220b8c15b10a2045c93c8117099e056c2478491028a051c23e82bb150a29ec44d8a770c9e175c0b889e90b5e2b3c7968621142e1f8431386410bc6096c11c8f110ef6119453e914f01c63a7c0e6835715e6062a0b8c11714f6193c44d81150222125c0ad8145028e3c4c50b92a50fbe1bbc34e8a7d0ab63a7422681708577126c267815b021637ac1808ac711de2af494d88010fbe37c415e8f9f259628d213cd2a3267649e20fdc3530ab9056e08584cf022e056c5628add0dae2a0432792e51cfe0b7c3ef8df1244e297a0adc15b022e133c24b848f028a051c0fd889b14f62a1c53b88011e5a1f8c3d08279048a148c5878ec90f8229ca13cca7b14ee3cb43f18f010576285c125830704f204ec6b842bb81c608e47848ded02f61a0433b85d311d22c444bc427984960c1c6b88d630d2e35ca0fdc15b099e125c24781fb0a462c3c3e0827900261c041af826b089a23a421491110cb619ec48f8923191d09e619382df02162a743f187df0e5637c418092270e5a44444f141fb892e056c16f81150222133c0a28147021607ec30788d106022004704934314561f7c0718df11e120aec33b8efe83f707ec00980e304723c246f686850cee18ec47488fd04f210f4380822a83f7004c51b927f03f6092c6b98d710d2f19dc09a88e91995183e32784cf028a051c0858a9d1c121f7c6f883f301c608e4784804b0cee200431d826f06020aea1f9d2271421056e08b810b02b62b7436b8a811dee2b6a0adc117099e125c2478491028a051c0ad824507e629ec5438a8514ee4b943278f2524f216843f186210f421904764860f14fa392c53943f38dce042c1f98ae311de49e434b8e0904aa28d21f9c6e702160b9c34b8b130a461b9c44688f7157e09541f94697a3060be42c2cc7f027236f21f9c5cd05ce168434b8a2924fe070c9168bef195a370c78183f30b09056e3738117099e125c0a3815b14f62a1c54292e50c9e49e4837856d0b421284343862114e6190470b8a7c82b71b9c08b814702b6))) (q (q (ReplayFast.packedGroup 6 0x37c43f1872b0e5a0b820b8c12b02e2229c3184171825e0bec0958adb158e193c74087df1be21f8c395865b0456298c3968ef3140215e40b8422b946a3d54531412b85ce04ac2678ac50c9e04bc17d92e51cfe23343ef8af115361bbc83b412b85ce04bc17d85cb0b420c9c7c1863d0c6204ac26782fb05ce2bd43ef86ef0b9212840b788cd0405055e1a28624825f055c09781d1940e18c20abc12f0c622434097863102ae0744542863d144e1f7c37792e7093e128455482cc83a304bc31888a70b9604bc31885a105ce4192097c053025e2b245438ae315ba0b9c0e88ad904562b8c2678f37157e054c550835d0b921dbc0b4422b95b22b244918ad30d3a1f5c78087c5045507460978a8715c60b9c56e85a1002623dc029865b040a2b4c34e87d70f9e1e847068a651eaa0aec51b85e9238a133c31d8abf04ee07445508ed90952045457442bb8b9a08ae2678abe825f014c0978a8114f63c943ef86ef24f22a143a285c8825f04bc029822b15b62b541738ee70fbe1bbc34e8acd1e6e2a6c25082ba845704bc17f85cb0d6a1f7c6f8822b158e2b5c53192dd05c328042678abd10a614c4299931084570bfc2e586b50fbe1bbc17385c9094205bc02984cf1e6e080e54a8a991526294c429830b0a623f04570416f8fbe1bbc173869d1be2296c3de830b10f504be029812b150229ec44d8a851e4a1f7c377820514fa1a747ca82db093e0462095c05302562b6c52f82e71f1619041028acc82570c9c32d80530b961ad43f187df1be208140978a6315a20c2c13892dd0b3e28042678abd02de110c51a810b1db204aa0b7c5e9261605ba097c3270b961ad43ef86ef05ce172409784a10405081632d85530dce1a22101c2e70fbe1bbc34e8a5b152e231c985888a82e3133c98585e9157a05be0e88a9e825f16842b884cf02e1049e32d906880a71344029407f8b6a246c04d81fd096a38dc03f86150ce621fc1f240b58bba1992029c0b500a6049c44486e51606056c93c4127816a014c76c8127123609045028913025e12ac1868ee311d20bdc31b849d0b32098c14780e7075205bc0af412f8dca00c42258188824f02d40298ed90482133c991812f140a244c102830d05c21b9409388b70062112437d80a3040608ac54142e180a6090405a812f1db2133c9918205061a244c170430d910e12ac54782bc85c31b9417c80310c5e4724101844904571c4447d4205820a112c492849c82af191432440b5822e055c097884f0169055e08b815682df0614332415782ae05bc0298241140a244c2558801022204541158147040908ae2268105051e0a14474840d0e7e098c465920d0cc908160ab805302de12ac58783d882af051c097816f0b6a014c1208a051226133c2558f0905c245b41028395160a40ac7bf8431020e055a102c2e100a609048b68115022205bc25584cf025e16d4502891326460f64226810505160a3c142849312161cfc49288d7155e232c38785e302be0c340bd82050456280c48f8a37048e316a115c22b067e2a5454987c915310f66318892b2152281a170c2f702df045c05ac12f00a6090405a86e524f205bc8b682f918fe04e4536416f8dca16e40b780b3021a113408282e112162c041f2416f8b721b9448982e102de287c738839508b20f6447d861c85c31b9408582412042102c086844d11b23e945508a73153e0b8454b415795f216dc0888115074e1804467827502ae0a521cac10d089a041449283e48623041446b8492816b014c120844b06220e54808916d05f202d21cac4a900a628144008499025e46ac0858631072a2b8c5438aa1146e16b499f439580a628144008499025e46ac12090210622112c1ee831b1ced0c4602986e4825f04bc029824106220e541f98e130dd238dc051818887e712ac0974395822e0c461888053025e1ba4443434d820a276a188c12f00a6090448984cf09564bb43748f091c6e051c0a285c307e609b46b980e32541056e8fe92a2825f014c3188a0504821b840ad812e82df1eec205415b822e133c76c92ed024e127c225856725760cf431e8af10c8a1a6c3e78de11539049e2ac8126825f014c37086310482133c97692790622056c93c80530482281408a849b025e0fcc8b3844d072a0d340598493107e041c0b743f3a042102c22688d915420c045394311892e112c254856725762bc44a5833c825f126c0a38dab025e0be409a813919c63214226863320410b3649e82239efa279a0adc1890da20a9a097cc191b92051c093c2a70311014e268805281d748b41f9405381d6049c0ad805309560d9456e84cf1db221d41668701123e283c6254053824e056c2e184ab00a61aaa093c0eb11ee056c093812f044603bc24784cf1db212743be858b0b222c2a111c223024e056c43a4223825e049c07588f702b6088c077848f0922224c029849d160e1df2111c48f025e124407588f71126049c0ad85b9091e133c76c8053093a42cc524412f824e03ac0ad812f15ba133c76c887502a6088a097d33b02b63b640ad812701d604bc56e8153099e088e38082cd1a620484646412f9db22b8c54382e715ba123c47b815311ea04bc00984cf00a612743be87010b16164433d8db326ea24fa097c6a5099e1c02093c0eb15c6056c24f8449089604bc50182ef024e10d41118e9d15a61f443eb82f91db2) (ReplayFast.packedGroup 6 0xd9c01442c39e1e0dca15fc3030baa3efa15dd1fb04ca35ca15cc4330b6e0faa137c2ed22a108ae09c8135190a338c04d8223851615b210dc2590bc64c82102c5d706ba1f2410d83fc840741ac2fd808d073e4c7a052c0a51d25074663f81211a5904ae17e812a838703fc793416f85da3d22096c307025904ae31e812a82b728943998fe0825709c4095933082a712f400a412f82ee4152095c573265e117439c87a281d71ecc8f4401589a20052029c6370d19005602990510029014e095801500a603ac09781531406247c174909905e6009c8f386d918f228dc318824718b248143088c7d0cd643f46324153802a04bc07585b505ea37b2097c12b002a04bc5718a0305de2a842d6869302a6133c55f83a104e64a7451b81bb24a2176c393872b0f4a1f5c351412fa6760052075c12b002a2b7409780eb1406247c174824f04e60bcc94e802704ca3162097c11715ba2a845718153099e056c55f933b14063a2c3b587d70b9104ae00a81171db200541938273022e4a748fe812b05e62222095c4cf25464b7c3f187df0e561bbc097812b1fd62b3c2508a20825f28044f78adf1fb504ae54f9251146903ae08b82f5111102963d88df10e521cb200ac0a5150e29ec327889b002a014c26784ab08a229dc22a8345000603ac8448e371db23cdc4668fab051629f441f812b06ca05bc3188a172222498c945412b950e3cb43f187a11e02175c54086e90b3e4d044bc865b238a1a3c50b853123d103ae0528015099e014c255845108aa3dfc53d8a7301d616d41b28ded0c62444414589e92572023c8559263187631b42308c6a81d729cc5438a770bae2a0445285a31ce63cb44bc87e30f4216c492f930d13d2285c29885c30bd2490c8f040a581d602940e840eb81d600540528631016e014c255845105be0d14001812b1db2042c704888302de2842095c01505be444426780a50c6202dc52b90a914aa278c4f3857b25e23cb2075c0a50c62005402984cf095611441a280010dd23c242e18a6525ca18c44868a5714aa278c79687e30f1e1dac3d0905d127a16ec7be89e7011e0e843f640a585be00544288015014a2b7453284cf0956444455f8a030b9a16940df824f11761d1c39587a1240e079c2fd8aa1011a10643e040a5802a014c8548327099e12ac88892e51cfe1f8c3ef872b0ee237c405280eb05861cb44fb872d13f6278c4f88fb506ba042c0b48ed913dd03ae22883450006115432d89050c760a1408c40a586364a8413280eb024a35c200ad279014a00545438a85113604ac0298a4f215204bc31886e5055e403c19b824527ae05bc53985ad09421c82097c12f14fa216401b8e9d1eca27a40b0834514e616bc25086a110c21f5a097ca870a9e08144bc40a5802a285c0959279150e293c75787df0dde1f8c3958a850d3a29f405288591eca27a49288a72814b18c46f38222802b00545718ac70256014c4538a630c620c2c097820515ae3a9c3f187df0ee23c046f892dd1402133c12c8ae30ba2178c5638abd07f61f24052817b25f104be531827115c6193c51a9279203100560e182fb025e004c56488f705ce04ac0298a6504e200542f18a070c62080c3eb87cf1e02383415c88bb0372280c99e8ecd0b7209648d58abf07660ec4102885915b20f8c2e991a902f646cc014401594ca0b9c51b80151eaa18c478187d90405070e09781c303a105be2548ed915ce3eac41f40158c7a299413882e7146e00544f3816f1e6e2b4a0e1c12f05ce04ac10187d7038600dc74e8f6502c20d140a98aa110c2216450141c394ca080c3e78e0d1eaa28dc3eb8f01159209c4009805315a619041028ad905fa49040e18a03251e054a101c69d15a63d940a98fdb1541070e1bc8a03099e4bf455f817b0ba505be0e182e709e2169c15f810b099e3b6455f8e25154104be13782ff025e0bec173812b02de18c405b863d14ba23342e8887313cd05be17f82fb05ce08ac17382fb05fe18a48cc90790f9e1a84250816f119a133c101426f825e0bec173812b00a60c9c1028631016e18f446689e70b5a3e0c2eb92ae825f0c9c173812f215209bc31886650dca18f45f88eff233909be854812f02560c9c173822b0c5246640b78859006e156c74e8f6505f2387c6ef8da91aa6133c6d08ae10a2a1a8452e86570f9d05be3208a5b15963a9c0b7887684573e2c52e85d10a9e4a0452d885913c504be193812f05ce04ac02984f72152081431886e50c7a36ac8ce82f904de4bf471885210c7508163c085550cb61a3c32d84f70c76133c1408f7f08ad05c634e84870b5e222a097c2e702560c9c0978631016e28442b8881f0b5a169c4f189e7143e24f2097c2e7025e05c45088a2f1f16174432092db145a21644ee417185ce15c480c85ad0b4e09c45298f6514b504be1ff8155006e04bc2b890190b4e4022097ca110a5628b2095c053025e04ac564817105f62a1c5718add15b20b9c46681530b921f5c3e7872b1e023834267872d157e280c3e285311f82248a0b8cae3150e0b9c00986e7140e18c432d82050d1a1a2429888db068a103c22b412b825e0bec0958a8114f6226c54285cb0b42193c73f87e30fbe1e8437781710b923e5416d901114fa3ef47d28177038e072c1a7885f0a1105c625088cd14e504ae93c812f02562b6c0b88ad705f62b1c3278e810fbe)) (q (ReplayFast.packedGroup 6 0x37d431889b9132e18f40b887d70f4201844da8a79246507b605e828306220a2c17c849b0bbe49c42db863303d90c9e1888285051602f426c84971f360d3c17986ab1ede3b9402f85b50ada0c9c19e8556869f0c441428f9b051e0a2c05e82db05f20b2408d834f07cd0f562e383d508a222a41cb43279de20bdc19343d5889a242c287434f892e136406a849b096a15b4302829f10360d3c1cbc63113721a7c5258d9d0cd6376a1a7c44d069a4c3c1d5927b02bd0cf61a8834d08a10c4624b8310866b1c643324311862202f42058e7122da3fd42b6432b8782187c2ee839723d50c4605e82831c6e4ae420542a38b22162c188429f8bfe182202ec05d075507760ee829f05450c9e1eb8450863f1a5c1208587092a166c22b85b30b6e1bfc863861e85ef395408642a7820a276c485852c845710c46b84207864e363a0ffc5930b1a29c20fac96912a625ea080c46d020102f617b80bd0dca1bac2ef81f503fe125420741ff83ea0bdc05e86e50dd6177c2dc85f705ee02f437286eb0bbe16e417886bf148223b40e282f109a218ec14285f3117107d617b80bd0dca1bac2ef86bf03fe07d42078e33157107fe17b80bd0dca1bac2ef85b905e21afc52081f391d203ba0c4c335069d02f60c480bd03ea081c0f981ff050a18ec36285f683ff02f410381f5031207cc17884d1092e12542cd86c90bda17cc2bd41f3817a07f410381f503120bc40f9828b050a07fc111c4d5002907fe29184c90446183c44041f38c5e07cc268822b204a1b1471c41f389a203720c4c18d017a07f41788189051617a20c4c18905e20c740b1857a8313125c17b80bd03fa0bc40c4828b03e607fc26582f705e202f40fe8189051607cc00a81fe8447090415341ff9bfe0c74319856883e7062414580bd03fa0bc42f285228313063405e82f70c5e01ec0fa820705e20b6c08e902507ce1a5c2358454817b07cc0c480bd03fe0a1431d86c50c0107ce05e81f303ff062424b80308313088c0ff80bd05e2102c142818901aa1344115c4d72599071e06a81c6844702f420581f3850a0a2c307863a838f177c2dc8426817b02f417b8648822b05740a384cf022a0cf41158dc8831b132c00a415d9bae04e464840bd817a05740c4818d00620a1426584950c7602d40f9418d85e202f412c815d031200c41458757050a07bc12f85b9063e12547e1863b0d2e07cc23586630bfe0cac0c684750cd60a744b5415d892e02f40f782590b720bdc17882db071e102c06a849b08864b3205ec5b1044616e4178818900620a14147820d0e46123c0e381c508c6072c1cd856b104a10dc1ea80bd0636054497180fd01a601c44f0815d06fa46422b5c39b099e113c07392d10c763e9403380550ad6147c4f045b184460bc40c48031051612548d585b08447125c2dc8711028e088c205471185e2125c205828f01aa08342c992cc8e1f3b8c384c003068a46548f1884a8e071aa443a46078bfa181c89d4649871e19221e0c5b713be18740e483c08e03177c2db83c126ea1872370d26f13c51b5e2dc849b1c851aee30e91c90b6e46521e7d1e30e9e07241e746a589921b92349cad915a614d446d429d8d260a7c14e8c39024233c2349c6930542314c0908d128d47258c181894e883f107c68f46979d5a1362349cc3f024233ca325c6930c9619444eb469392d619144b7410191ae0402339c9b91376056c4cb465789ea13dc2b286e90e06306a326c6e50b0b20142c2464985b60f9a221c6051fa6110a1f3c631136a26e41f389ba888718c44a789871372110c4dd4633930e12844dc44438bb22a9a06bc44301ad18ae00f8017003a072c42146278b72177c8f880c91fc51886372832c8c1f1b1c2b64601892a07ca154cd59055234322f4c31d0ad9176e24b80b28b771afc3608a408b630c7c2b6453b8c06182c96644679c6e14ea196c32d124e119a2beca1d086915ee671811f1a5d0c260ce83088ae70f6c85944e784823b64273456791ba22b426c455d921a1dfa2a7c5b720550ca619484548a773dbc7ba4533956626d2291c0d510ad11d664b81211a6d074623a81d08a431edc4c745099266251c49880b7128512f610080c723e20e9c54643d383ae0f4a25ad26b089e482224cc971016e2572110c77f12d2274c05b897a84330864110448fa49a4b1a151c2a31aa111d60918137189d11be0e48f9088bb11744578d050542354a233c123198104d666781351b05118e2c68f4a81e313a407885668893031c224445d915e0a7c14e8cf68893094c8f84443827204d460e44318272316a214cf73244a063a20fc123026e31120aec04908ee11d41d2815d0c750e3e2658152843308641c743eb9b0a0fac6b1440f83ea081c2cd433d914a0c0419e440d83fa1e2c57d89f286531f6c72a4095865202521fdc46f0c750f761ee8a6e87e7349408f8cd887d732a468280071aa50e3e10e8ca0825b0c040964331871e0cc21eec123026632f21ecc53b0a8228e2194c329061908861108ca484a7031c12983d2861344ec18443958bc647621c7c12113f100e636c85dd00710b0e1c782c286cf191431e8784866b0cd419f434f869e04e40928c42869f346c0908c60867f348409c812518890c9e09c8c66861b0c3466a813118dd0c3609a813918510bfe07782c512550b8617692a5159e1f7c9e7888a859b) (ReplayFast.packedGroup 6 0x25617c8e310631018601184fb0c6a00443f284f70f5a4e040308e710da1018600183450b2a16241f68ee305060b140a38060810f0be4030c79b063100be9eb80228023008c00183450b2a1624008802f0516018437286150d520f9448d90c080c32d3c08f813116fe39c458c402f804600449c0801300060d142c785950b2e18e42c482951412018437286150c220bcc3548b9507ca246c04380890292051c58f8243025a2fb45f4802f17d5022637e87fc810f0c7431892830712279a030c02300224e0431c82950c6a163c2c480610c2e1bec9ed839108f6005426c88c3044e452c0a4825c80c3008c0088a092702059c0304085892e0972030c003068a13d45b28bd3175a2c941508a5a8023008c9eb86e522221aa4008828b00a31c3c860401180464f5c37282f30026163c2cb8011044a0144133806104760212030c58f0b2e053c9774051863a0182008c02327ae1b9435482f32222004c04380110102064c00a401180464f5c372911105e61aa402880870b1e165c27b84fb029e0c6c69c823d00224e7c0c581970322019c234891316ba134c99183b50695021e009831d032e02062c78597010208fc042c12d2691020600183450b2a16247ec840907da0312030d283269101764b484f709f6063c0fa829a806b000c1a2849708a100c69ea861c804700c405e805d0d7e008c3548aba804700c402e86bf004602f401a8fd903e5017605e80351fb2008c01886e50d520af41458285051e3f6437282bd01ce3f6402383a91da6057c93d8188806b00d4018805d04e60bcc33086e480bb008c01880bd05f21aa443a8031017a0be4354803500460af4145833f099601743184035806200d417980f8806b00d401880bd05f21a9c01180810d821afc93280db010a44ec0308e20810b00c40408023006a499405e82f921560af2040c031017a0be4354802310ea00c401a80bd05f2008c15e8a0d004600c405e82f90d520af4073828f050a1ba43538081010a18442868ed9093a11447698a1900b601a403783a92426098a042c6e91db21274228863b0b220ec419a83e281031ba4489824111d20204301826304520a9c33240818546127201ac031017a0be43548023226e1afc474887501dd008e0188023006a0bcc35240358062008c01a8145229a02f417c849700be1a9c24d84c7046a3adc770892b1fea025201ac023099600c4011803505e61a9c2dd86e90d5202f418e8081051603540ff85230a763c440b1822b040e18c415786e081030bcc354832904ee09f406e853b1211008e0188023010205148a69189008e00d417986a700be00942dd849b105e1ba434b86a908aa065422c902b1226124c1aa8085155e041c3e94035817a0be44e786e48047045417980310d5202f4011916d04821154016c0150a45008e08a82f300621a9c2dd86e90d52008c22a801503fe1a5a011c11505e600c435385bb0dd21aa405e891304822814011802d050a035447480e9069a113417b890b010e022401a88ca810f02d43744035844a38e40e68262805b051c5028241122616ec37480d7032a124c083830d1212184430a860304c620241358089042a00fc08884cf1c7223f40e6828713da00d40bc8707005a238a011c5bb0dd21a5c0ff819508b2124c083830d01ae126c0128023140a1ba426c86970be20fc42f09209010e0d5441781d709fa0a5410a81b11012068c18e89090c2a105c135918b015a0e1c28987070ec6152a08ac031017a0be407cc6e501e31afc6fd406180ca03da018c03109960054018c115006101761578962806300c4145805d00c202f417c82731fbe03e4078870104ca183c6fd40f980ba018405e82f904e603c405081d505b21b1c6fd40f180623f0c145805d00c202f417c82731fbe1d5c6fd8e290d8e14a44b1931d053900c602e84c900ba018405e82f904e63f7c07880310e0209942748929247503c603080bd01e203e403280a3006103c602e8061017a0be4139862f00623f640bf80a11236028c2668e29004201a40338ff506da1bb4078405d80ba0456030888680bb017408a84c7093e0b6c339863080bb018476c80bd05f209cc08a817108963f0c31d849509b2018402e8fd902fe028448d81d505b2199419085e70ace149c11e405d822a05c422780bd05f209cc147863b0c86018402e85290b1a073c4dd851113720b844a7405d82e20a3c08a844f00c2039c05e82f904e618ec26c805d04e618ec24a84d915fa1994190920d10360b341d5405d808e104c3328321241a01720b8c0611db2045405e806100620be416d80a11236028c01081d5063e0f9a08ac0bd08ca018603084cb00c213241888061022a0bcc24b85231c6e131c35585b5087a0574559855c822b125c0308311050a18ec321909d017a0be4164828309363954147828b05b6114408a8df502e2126c1a286310d2607b42a783e683db0f5c1f38ec5137224ec567894e822b15b41cb81b5053e37a2030c06109a2018405e81ed1c6e465424b82f30d5616d4267843d022907b603080bd0fed05c6738856c80c30c4414280bd05b601847388523232a45b48f1849705e60b2403382410c7611448fa86c506560f9a030c32700c238dc24b84cd256610f4299815c80c3125c19380bd05063c3417c8311093603a4147828505160b6c0f684cd0c761b14938859d07aa)))) (q (q (q (ReplayFast.packedGroup 6 0x23cc13a8299006201441f0876700920f7c1d283c300520cb40bb8e0500fa4cf402f406380220074018805107723f0c13c405181b2215a018c0311f8610d2018c4971f8629aa00ec011006200742ef806300d2014413991fd05ae0b4c35e807d0d8635241e0406989a20072028c031003a177c02880c7150616dc89d84bd1a91014600e803100c63b64028801d0062177c03f4051802200740188767010a018c03485df019a1b0c2928ed91506019c043924f0142038c00f818700a1021e2dc8f8f072a10a40284085803a177c01880c915063b64031c0110bbe02141e780f104e6177c35d91830b9e097c8008062810b134403d85df023a148c24d8277204a0a5c35f85cf118a1aea02fc5fd0c0e0f4a00ec01d0996017a03fcff51505017e00a801c804b031c1298a82803b00740188011004a09cc8fe8ed90d79009600e8011063a058c44486e50a4a36aa00ec031002201ec0128273003a051c087826926760b542c6859308de478c8c1861b00aa00448538273119e37ec239851f0cc9007601282730062007472a849700f6206c02f9183018e097c464405f806201ec0128497003a09cc72a845122b6004476b86e508c61aec3f48e58803b017c24d8497229a09cc00884d90bc22c341e7801d0231017e24b805e804b0634012405f80223b5c37280b2804b00c403d8011092e04740128523003209dc55b8455032a041c4db403180be134401840698b6a4212018c0850c6e00c4008807f086a03a402f90fd083e177c03487e50c16004411b84950b36056414e8962810b00c4008808500bd01fe0088031086a017c03f8281010b18ec35f81d080ff0044018833080d3004436181d080bf004401881d1109e1b92018c497006101461f5845d04322842018c011006213440088a6b01aa00c402892b30bbe161435f8dfb259a16cc48740518bbe1b5c0e340319dae1932011c63111c214d4472401d9caa0d3498784d88023008c2c48011003a00bc04281291dc61aa4784401d8022008c00e803100fe014202ec14b1f8500c600e8023222200442c785890062017c354817f0c3900c6011801100ba0074888858f0b2a165c31c84f50b1213ec0cb86a90062186430e936b07360a541918e3722f600d4045401d8022008c2cb863900d24e0404281fd1ce2026c294801d029a3d5c2388294810b008c008805180a203f406990a480a3228c02840698022008c2c785970b1201440348129010a021c294817f11da1872043c3230126025c04380950dca134426480f4812b163c2c4861925a21872043c4cf098e03d2042c011004601740ce40698022008c2cb8069010e2a2c238852880d3008c008849700a1017e0948ee280bb163c2c4810080a318d431c8ee3206e2202008c023002200bc888805d24360174145828900460044017911109ea13dc2b2865700a21aa424b8a8b02fe14e41118003068a13d459289be80a301741458023002200bc888805080bb008c008802f00ba017c354849704ba38dc48d405f8046017431c8a0927020a54008802f222209942c785971166435412181490bd6022202ec023002200bc02e86a9215d01760118011005e0bcc88884f509ee159432b8003068a163c2ca85970b1222cc86a806907ca017c2f5870921fe08fc0a8939f101e017202fc0230022195c01788b321aa0bcc2c785972182022402f823f044613d427b8565107a0172034c2f32222163c2cb80690bd61c240648e21047e054400b805d125202e2034c003068a16542c483ed0f7100be37587248023008c008802f051601a488886cf2566125c545817f1ff61bea034c02f05160044011859700d206cc04288a303fa39c406382f904c60c4c2944085a18239c47714069805e008c2c784f50b1213dc0348ff30c3501a6011802f006223b414585970c7201a417882d923c6125c8604069804600bc14582890022163c2cb858905f208343ed91810612132426684e68063163c2c480310c3100be008802300060d1431a85950b2e18e42c4802f0d9e23b403493810e36021417882d91ce20fa424b8881012a135450282c6812b24ec31988eb130d0216011863900d24e0414a8011005e1b3c476871b05f207f41308259010a125c26884cd01ce02fc40d87f8810b162400183450b2a0fa426886330be62faa034c023002200bc36788ed0b1e165c31c858900d2186c133800705b2125c2ac806180b601642bf40078b2e163c11d82f900c2021442a84d10b2e163c11d8006810b125c043406185f2000c1a285950c7216241f2806121fe431409e4069802200bc36788ed0046165c31c808500d2125c16c406985f2134424b806925fa021c88e80078be62f0c5ac8b9f1766001c59340878b2e1624106828f1515021600884d1004600bc00886cf11da165c31c808505e20b6438490c1099204340cb40858c720be4030813d0a463b8a034c4f709f605940c78409083501862cb8589041a0a3c860402f804600bc04280611166125c4434061804618d42c785890c2e1bec1c893db08f60054034805b036a13ec00887e509ee1eb49c08061010e07f473882f91d86098a043c6350fca000c1a285950b120fa424b8087099a46a476180bf0ff102160118095222222cc0bf8084812b008c01781670c6a00443f2806109a2025405682f102fd02b6011863500221f9404a82c504b9) (ReplayFast.packedGroup 6 0x4e0038085002618e427a84fb092e44647f68077052100b6065802c805f18e427a84fb21f23fb414b402d8732205a009c02f00d2004c01a8081222200b40bf803b222901e629a8a14807713d4146803a805b01a401780350102162435685890b1e186c00390d5005900d6009802f00d202042c486ad006a001c0818a22805f001c017808500d223b4016402f80d2001c2c7858900fe00ba009c013010a1624888858f09ea021c03e861b00f2025a043c00709ea13dc2b2808b00f318e403c4013810a18e41498069033a0214043858f0b12041c04a88d70136004c0d78f42813716242c7861b0b2e13d4105809782fe00ea04ac0890127001c375408b8c720a5a044c0070b1e1624017c619005d021e042819d000e13d427b839d227a4452016d127005a2eca03ed11100f902160348081800e004203fc00709ee13d49eb856480d3137426d806880fb18e427a84fb26d60a5a03cc013052501de0d9900080d3125c0344073826e2c62034c07300d24462039c4df00d206743a58be502462dfa034c4df092e09740ce84af000e163c27a858909ee246c30e85650a721dfc1458c1480c70b941bc405f8776303a021c59709ea162410693bb111500fe001834509ea13dc592879c80770784199800309ea2c245c381df17c500b6893833317ad004e00183450b1213ec0d7918c800f001c01d8003068a18d42c785950b2e18e427a858909f6010c1cc803f005a017c88c814908960fb403186850d0208b414881f7231a393c033823d09021b4c00990531cb20202031c007007e00b402f844b0b09017e016803f000e112c447874b08be001c01f803b005a112c447874b002a206a016c007007e041424280e701ee000c27b84f9000e12148c5803f0086112c01687cd06ee0a3c1a285950b120fb40198b5d00be1a0411690b900ee018c37b871f0629018e001834526fa13fc09c8afe80bf00fc14580430c6a27fc0b390ae805b001c01f803b090a017c29b82f10059017e01f800708963b8a01fc7db114613dc27c8007007612148c580430732000c0199181221a40fc2b980c9002e01cc03c849107e22124038807d1162064401f80a88087001c242803b002a010a02ec003068a0354225807e8087001c031805d00060d142ca858907d2010c01d844b011205241e684d90d860c5c366805e80870e3c003863500861a2c031858f0b12185c00183450076165402e83e905164464356814908960f3402f405d80ba018e03184cb00d101fe4258ca680d300ec00a8063800e018c24287db092e0214881806922221c0a034d103000e02143428043007601a426c83cd223a3f6403f86e6810b001c24280630c6a010c34580070076141c2c785890c2e1cbc04283cd1db214ca042d08d01bd010e01d818d000e1a043438c51000e010c02e8589020a1a041ce803b0c6a163c22580e701121aac0a483cd09b21b2c042861d0b0a0b1408e8017113902160038009007626d202fc6330a66302a02ec00700060d142ca844b01ce212c1e84043871e018c00387db092212a40038681073a00ec31a858f0b1243fc8a5827f079a18749c990210a661cba01ac63909ea13ec02f4007806a067400380430092034c02e87f880870e3c31a80430d1a001c04491190d522bdc0ce803b0b2e162404293b702ce1b9c3618948810b010c00386350d1a2bdc0ce803b09f613e404286d30ac2158c1b7847b01ce03a426c88c3008e01c40588028810b022488c86a90b120b6c24f85310b2e1b9c36184cd1292091400183450b2a16241f489b9132e2bc435087d70f4248cc4da40079dc6010c57b86350d1a18e427a84fb000e017e88886a90bf1001e02180070c7213d427d82911fda4452003c63500861a3457b805f071e001a02fc3db14c1001e0218af70c6a1a340ce858f0b2e18e407381eb00be1b4c361840d05b208fc7168fc3000d017e0ce804300763f0c57b86350d1a1b9c2b0856306de11ec26c88c303d603940604043833a3b8c042805f0b1e165c31c84f709f6010c88886a90d9a1b647ec82d700260ac485689f3047a414c0968b7102462f5a021c05f033a0a3401d85970b120a2c02183db02fe082c30a87b915dd010e1c7805f0d06000c1a28d950b2e18e40ce828b05ae199c01984f709f63f0c85680e1008614947918bde80bf067402f80858516446202fcee3007606340ce81030c6a1a24043808500bd021e1ed80c921fe0d82042c58905161ab202fc6350d120674146828b1db2017c063819d0c6a1a2438285970c720b5c081803b0b1243fc8a59029118614cc2928bdc80ff163c2c4931280fb2c7408f8b1a80d3165c31c86c305b204f2021c04300822d4a01dc4a30075018e45190c080bf163c2cb85890c3a082c9c980a280a3130c0a9403b8916065a018c05b00aa111a012c011004a00742688fc307720a4c31b84c925b1009602880310076132c00e80110062050485583e1004a161c30186ad0c4100ee01884cb003a42ac00e8031028200441f0803b095a188201dc011003a00c40a08051007611dc13c8ff522862a0c8bf80a28077004400e8031028209e407f825b0075014601884cb003a00c40088141215610d2018c01d002200c47e183b91f4d00c6008801d00623f0c1dc8299052609dc079806500a2028c0fc806280a3004400e83b91f860a4c13b80f300d6)) (q (ReplayFast.packedGroup 6 0x36ba07bc6d3099a16e43c0855507fe3bf484f81a704c20e3448a83410e8207bc0f8857c814300dc26489ba806f26d401b80a10b721acc09d80f710a226e44ba8859136214ac4b1413b90a226e432e8859015e26c44b1852b12e9028601b89b50c6202844838974814321344d88963014226e42558e12814318c434c80a1129e3abc3f187df1e021bbc8d78f95136618cc2ee80b081430bb4359869d0fae1e3c34c82f10dca46fa01bc9b5127600dc31880a113720bbc31e816502590286050889712e900de4da8851127600dc4d882e9027605963e78de1269e258a01bc2e91d3a00dc7b2834502c2261c09a88610fae21443d589b8826b127c1b28632814324ec1718135014226c409d87cf1c1a4b744b1413b8d3a26e2050c0a112760b8c0df82b70d6600dc0b08963250646143a38f030e561f9c0f48ea7130e3e344d9413590a20286483863080a747ec49d402182e204d40b281350042125c62a4021826a11f41c7813b02da347427481231f8635ac67e801102ee35fc38a845b08c235ec23e849505161a44029802102fa038476c80a082fb1474208903a80430e440109141010d05de001839b05161a420b8cd1d02db125c09a416786fa0dc20b2cd81089614ba09dc4a3026b360c09a813b024a04e46b58d1d18c60a2c06a81650f3e15b20b2c1351b06049468e813b1ad60a2c2f24003a21a05fc81f85730b72000a0afc17d048e06ec39e415d894613ba07dc6df0866129424584ee81e3121478340e58baa05f428c403581ca03c401a409b813603ea07fc48501fd056e32e808682b319047a441518b4a093c08ac72b0f4204520a7c5a3244505368bb902f1115052631e8645252905160a9898481ef072407b413d8d9a1da209bcf3715224132087c181021d04b62d7848682530c1449841138962138c35782f30962138c35585c31c6e38ec82084890916120c23e8153097212ec95c912b09c20d5446c815d131a00ec089898e822b1bc40b08fb082273fbc4c440ab822602ac52185411489044e51e83d91475043e096810e8223072c53a410f94260bf450d41098166100478941078a62488a081c00113c903e62ef80f9256d01ce03982f882030bb40ad40ff8cba1a3407ec27d010d000e001862a81f3000c31340f780061a5a00ec00300390096001802481e7000c1fd40f18006094a072c00308910386001840e81bf000c0e140dd80061fba06dc0030cf9036600188e681af000c99e40d380062a32068c0032141033e0018a40819b000c71c40c980060ee2062c00323e9030e00186608183000c2ba40bf800638d205ec0030f2102e60018e328167000c8d540b180063a0a057c0031bf502b600191468153000c11840a38006450a04dc00301b5025e0018766812b000c3e5409380063952045c0031c850226001859a810f000c31d4085800647ec2b78320810316342c9861680ff2604000896e80fb178c068403b8076274a03bc2ed23f101ce2dc81c504b2084c8cf406981d20422030c5cb269a172202fc9ab1e5a267200fc0a323da019c00f405d9d66257a021c98f083a267200fd14b0142028c11c801f015d00fe4be830b12d500f6322864f135500ee4c9841d134100d610091ec805f0b744344023895a1f02009c4e11181002e1398974800f16bc3e140038016001c01a800309ee13d401140038016001c030804d0096004c0018345180a00bc1da889901c2191a017c00b000e00d40098197140a116c0178055002e027401d402f800e018402688b1009600f4009800300662ea46018c1703320cec28a87370de9002e009803500161f6c017803b800e04ec09c8011161100be00990c4801700bc01a8013000e000c01983450fb6041402f8c170706002c425889907320434064874b08b601c45bd819108da2d84020870d019d002e009802f0fb6041402f8c17006a00ec1cc8043001600fa021c013045a306201fc013005e1f6c02f8c17007e0a3485d400b8026000c1a280c90e9e42cc8a5919700e22dec1f88b2f03b206440ba900726fa002c5c9403f8026000c1a2937d008500ee009802f0fb6004c605805f006a000c2348c03007e0ef458a805d007500fe001833b0026302c60b8383000e163c27a858909ee00fc0b683470c361c7c3ba842107e20fd459780c32296197c5bd405f8026001c27a84f727b60e7489e90ba8077004c0038011111d00d601a84e1005d00d601a803a807f001c27b84f502da2a940558aac807701a401f8003005e138c02f858f0b12185c00183451b2a004c425800709ea13dc60d8c0f02da001c00184f509ee0eec01d8aa5155a1ddc055875b0a863012034c02f000e163c27a858909ee4f6c8ac8564807f00bc00984e3183100ee1dd8424806b13dc27c84b709720dca017c197002700bc888801300aa005c7108034805f004c00b802f221a00d601d8007002200d2017c02f0076001c009806100ae163c2c4803f0c36020447690fd022500fe017803b012500be01d800700260184008803f089600bc044403f800e0184026804909ea13dc1bd88d100461cd201dc00700260184026804b00b613d427d84df09b6137437d803b0a7201a401f8be51fda01ca034c4dd000e004c03084df09b6016c37d803b0a7201340259381007d00ee1bd800700c2013402484f509ee235447f891101561cd201ac4972231) (ReplayFast.packedGroup 6 0x386a056c4bb0011005e00b8110805b005c01640a5802e2172050c01703f5027600b87128137005c5054091802e2102039c017023101c600b825480b7005c4f04059802e217a02bc0170f8d015600b8884809b005c74c404b802e211201bc017107100a600b8834803b005c729401b802e00a200cc071002f01cc00a805100e6007402b805500b2016c4148813097620dc00b88331e4a1f7c37782ed0b92056425080a0802f012c24b8019002e047400d84b91022007441480370046203420e82f306bd012e02b805500b2016c0258051097620da025c051009612e4408404b80e6204c00e8829012220ac51387e31e021e8490b8827003a20a4026804b03ca3b642c8880d0a5a168c083409180e60fc4409801d1052012c0f28ed9073e0ebc406910b104d01ce25b8030808f176c19640318996002200dc01d0062006c02a805b0ef100c600d84e50062007402a805b097e3de4220401b808e005401884e109ca006a023c015094e00c603984bb00e6027425b809b0ffe1394018804b008e1f74048409b8062012c0238239048a01cc25d84b70123015c02c805500b6027441b88130c9e024441985a10832026a04ec05100e50246039801d00a220a2039c01d00aa016c2228073003a133c4144073803a015402d8445099e007402a805b088a01cc26680310832015c0258019002e011c02c811d106620dc40380a50b42172c17385710fe6194c3ff4073803a015402d8445099a015400e80310096011c02c86e723f609b411c80210fba20ec43840318122051c00e8829013a015c02c805500b6111404884cd106e006400b811d059e00c417d84072686033403987df0b8216f43fd86ef1066419c411409d8122006400b809d023a0b1426e84e509c216148ad8450813b051c048c01d00aa016c0488ed909721102048c01d1db200c201bc05700aa016402d8e1327b9006e00d805b08cd00760488497006e12e402884b7013a007436f804d0f0220444098fd1104d007602880ad003a2044080882a813b00dc02884b9102200dc02884b7102600640488017006e014408e8055092e126c04e80b7057211bc9ae80c50bba02b4413882b1dbe208c29a8852816f0074250880c813b00742508091002e00dc25b84b9092e0154026801b00b61e0407d809d116a0514455835d09160a1c228906306a900de05685f1031a00da056c04911ee0144024805700b2015402d88368123012402b805500b2016c1c78837071e00744018091014b128476c880c8123007404887fb26aa1eaa048c01d03b202443ff8eaf0fbe1bbc7ca80a523fa14fc41540a5904621643fd40a1901a3b7c4114049897613440044015802a002200ec01d11de00740288832803b12ac82083650092007204dc5cb046502460e282590bc634e2045c5d71561021629880f080e70e8c2e2808880c71954125879301ca39bc2bc80ea80a717341d0841d07f100e60e28259233e02ec788402f8b96169412781bf082a0b7401787af0405002e0dd81508013002c0048975007219640574039801225d400580390be2004413980af1e761afc363894f0d46092c15d4009801613244d1896300720024318812b241e26e4888893a8013258c17e8039001613344cb85cd00c614c4004813d00a50026031800b0992196404d82df12c60bf415b80390012268c40d808704ee2214039868d050209f42be8857065901ce26486c30d821a0c03982f901c20a144958497117101ce6828da508ba11847288da080c7002c32c82df12c60bf415b803909920024344868f0d86021c13b828104fa15f442b83f280a7029449d400b9376258c0058975016e18c402984d90cba00e42e58eb10fbe37c416f83051f6a22ec49d810b1036221424e849f10ee44444dc40538016258c01c89bb0b963ac43ef8df112ea0b7c77981b910da253c45d893b017a0eb42f785c3136214ac4dc400b92c600e44dd85cb1d621f8c3d0872b0be2206440a82b700a6253c0e78063127624b42d282e91d261adc2fd88d30a620aac15683870c62002c37b871700e613641f880bd23ba0ed4047920703c606f40b0816b052213f40484073815a3c1a031c963007226ec2e58eb10fbe1bbc3f0878d04e621344d886690c62056c26c9111010a26e43198f6880a70854031832100a5018e01c85f1049e076413280210dce26ec4a7830705d20c841798d628073258c4da802500721d944dc80371376206c42389b10c820c5c17d865900e624ec2ef808b12ea09c403186331db216dc067408b936a009401b89bb062e1b4c32c85df1d42253c04585b7074e02241658086811726d401280390eca26e401b89bb1036211c4d8807312760ba44c3863324a2468c3e84039806e26ec4da80250cb200e405789748073258c4da802500e60adc17c8039136600dc4dd86d30cb224ec45d87471e02021c06e827d0a6231444d187c5099a265a039c9b5004a26d42dc803713761b4c0398f09137101ce01b89bb136a0c5c36985b90bbe01cc07c8099018202c418c407385da02844d18037137626d436984cd132e03dc4d9881b108e26c42dc85df00e6185c29887c50f2a022c377854f026a1f42039c2ed0d3202844d18037137626d4266899701ee26cc1ae8317232204ec045828705e201cc18c408b862e16e42ef8495011602cc18c413b98ea048409c8d27092e))) (q (q (ReplayFast.packedGroup 6 0x3743218086807b1b7400584bb071e274a003c6dd0db6001a005c6db00161b74003c77f071e001a005c4df007a40bc01f86dd09be00f400584bb008627ac0339175013a0c82033c9eb23ce2502021c6dd001600fc25d8102807f137c01e902f071e137c01e91770016222c3228129155211e201ec4bb09be1a9c7d091f300161b6c0288508801700f4179803d00161b7426f84b3007e093404e9175113e04fc021863f12d23eec23e898d135245dc0ec919508a20d44174808f01c9010e8bb89bf22ee07648f3826500da28ea01fc6dd09be00f48ba82fb22ee002c322806700522b9402182af0ba218a40af803f1475019e36e84df007a45d417d8fa10b3a09cc005864500ce0abc53480791d4d019e36e84df007a45d417d84b3001607647f8806723ce0994521806d804e091c16840678dba271a021c6dd09be00f48ba82fb22ee002c36d802915ca440475387e30e620afc055803fa3ce26fa01ec6dd001612ec36d80510441002e00582e911a5002e26f800b05f645d400584bb00a2058a005c5a5049e172c01e864509be12ec23c894d09d61f8c01485310a92151c39591771cf20b6c005815102c2216c0e081e3016e023443e828f0df224ac3838131027203bc18e8143014e326201ec4df0976000418081bf007e172c1278479129a1f8c014803d22ed00fe25d80010dba48e201ec5a505b60452017d2970dc50096012896f005e00f44c980230c7a168434d87d50f1a1f5c3b5867108fa002425c84a31342055c228403d804618f42d0802f0d361f543c6896f234219a42988e17138900be32580230c7a127c99c82ed1e9200243eb87d51dbe1e3c3c6919b138900960178023064a150424f863d05da12847a481490f9e0c1401280a112b900be1b380238c62001e0178007007a275426f80230b823e82017c023000e00f44ea84df131e168c0898e13097211444a18521133a010c1a283a11e721db41e34023807a275425d89d712fa008c4c783b723e6250a011c007007a275426f84bb13ae1704011802f128500f62f8800709761a643714007800e12ec4eb85cb00222754176800305e2250c01e8f690f9e37849a2403d8942263c25b8edf007a01ec4e0400792fa12ec4eb801113aa00fc24f84a12256001c4c7403f90ee25aa003c4bb13ae172c00889d50b4225f41738007007e1bcc2c1857112aa12dc25c80bf261626ac4ce837313920d7445f8dc1045e0082003c4bb13ae172c00889d512fa250c01f80068023129c008405b8f9e378425c84b700bd015e1c7896880530e3c4b240259bc23c9452c84cb12c9004e2728013004900660bc91b48027004c15980e91f4d004e00980190562158c3488f0701f21b4c01484a900e500a600c80130ac603e40378067087e133c004401984e6056c014827300b600641c9842b1d3a021c32c84d923ce09a499d826303a6015c43c405b84e610bc0438659071e136202bc273010e036c0688659249a09a426c401384e6004c14980570cfe021a02bc27300da004e139810500ae004c02d80290126043202dc273020a015c00980910b1a16640ea81d30186039c226805a81870e640798493085a13b40b3409184e6041402b80130732024406184e10925024604882c104e6032c08280570122178c0e78f3b047a46247cc40cb83520694148405781f6015a009c0af04e619fc1488677084619ec32c80cb012249343f483212652004c11e40cb84e647ec72c91c1010e19fc33d86770522032c9264091822e13841cc827323fa0b5c52885930b320754048810501ce113402d80f3205a4642048c39905260a5c048802d035e05e47fa8405229d03ee0d981ac81230a4c14b81af0122455a065c0cb20fd031e06386d481f31b7c063869081ef08e48c7823a81eb137c37340c78dbe031c0ae40e5987a31d42308c7881b301a4245849f0dbe13bc063c43b08720242034c6df0916127c22a8e9b0ac6031c01484b7215601a2063c6df09160572050c74d0b7a04da03dc5ab14cd018e7b28f7c808f0e9c05084911e6d004635782f30022487c7728f6f0226114486384ee802b12dc0a24011802a004407f86ae8023004435740418606018a019c0e507e500c617f8a6a801b0774154400589de0022001c0051a5a000c2ed40058006047c66f4003800600c400a8003894616140028db51b7a13bc2268dad0776120c244810500063424020800d06720cec6d884b906d500361bf834711e21c7c0c88775003210940638251004100166de80031a1213846dc8005024a34b403d874f22b60ed46d6875d0702003479a400589c236e40018d0908b611846d88403071a3c3c1b54003808e3f0c0a0814b160634b40e880051b7201440928dbd089e000c6d6803301ee03d423b878301b2021c76a8d430502066c6c540f7a156011a07acdb908b603d46de81251a5a114403d847f22b60e146da40f588b636e4251847f00070dd41c280031b6903ae25c800881cb048c0998cba80b338140b98058813301c40e285c5041e082c04c8175003102c62458450809b02c402640dd85e609cc3af40cf8a660f72066c0cd08b612ec00a40cda54e13042628972818b03d47d98454804717c499b80c5071e008a062c2f52111008e2568e370226115476c84e50a46008a005c2db001500ae2ee8439005503062aa865b0ea502de179850b09be) (ReplayFast.packedGroup 6 0x5e003807b0126136400d801700c2385c7c6853110a601ca00bcf2d0fc63c04245859f268201cc32d805100273cb43f187a10b9a3a4c8f4806526160232003c007005e136400f801b002e00c43e78de11e5a004a018cf8525a6042c0128031111a25da00bc4d91dbe007a003c02f09b2007c00389a71dbe26948438f84800f136400f8edf005e006c79687df0dde1f8c78084d9003e12bc7c289bd10a60d74961880f02f6122c7d582c325a611547b3804501aa00a418787b5002e001c4454017802e46cc04d809900e20a3c28b402f805e26bc26c801f003600cc76f89c48067190401989cd26821e54377816e80670094018c65b015d00be26c801f13020b9c76f92d3138a042c34e87cf1c1a489c4b7401f803e264c2f8803b09b2006c25184a10b4217342f8802f0fae1dac3d09027078a17d44a383450a62013c4e285410162008a017c5c91f2a1eac17389c5128e21344c0401f805e136400d8f2d0fc61dac3f884a3006200cc429898b004a122c32d845100ee02bc00f8127225641b2019c031101614c401989891f8224d4025895c8067402c79640319e5a1f7c37787e30f421dc43b585a1083a39cc0b48ec9029e12847a9835906b606841e28f950c7a0d248c9854c805f168400d89af028a128401785c90f563e541738939134a21344b9402f883a0e843eb87cf0ed61dc43d08de1078a0f2402981691d923af4773821d00ea0fbc1b1401b801200bc00d899b12be0244176805d060a1f7c8b581490dde19044ce826f1332122c79b8982805f12ec4d0401b8976268401789a10062260c048801b133a0bb43ef86ef0fc21e3432280910c7a1a740338998806312ec4d0801b133a02442d6863d05da121c3e78de1005f4d3c4af401b896e00344ca40139d662582006c4a30972122c06c86df0182114472e80c51141002e01780490012251c17683050026003436f89411d6645ac3ef86410015003600482ed0006003414584a3006500364a382ed00060024182800d269e1f7c377826f1db224d2006c4b71d6a3e6c0068895094201a449a92910916011474d8edf0cb63d9c9c881aa802701244a38009060a0bb42848943004a0abc4a080130006128c00d8d931f3600c2009c943055e251c18285090012194426f8013003600c47cd82c91b1e128449a8edf01ae0b84497403190ea0cfa00dc28b1fea00c48b680950642006a009c00909be250c1578947060a18f42848273096e24e40098f991d7e00dc7fa8e210a9e24d425c84a125ae24da01bc2ed1b12361425087e9006e24d2005c88b0dde002c137893480df122c063402d84b2178c1a18675230d008e011877e803b00b422a845107260072033c4af1f0d0146298801e80970bac03781bd00cd00567968014808f17743cc8aed0a5900d62aa80d90dbe03e426d8dc8803f1a3c00f86888067122c22a401f8cf2032c00f80c9008e125c8fe80d101fa0a0402880330d861b042668435017600d47ea804a806747f418e81630065014607e80a3092e47f402a805109a2133c18d809d117a16e487d821101060822023c6850cf201da00fc6850cf201dc2548087050203f404f801f0da6011a00fc6790d0a01dc24b8087050212a405780fd019e15f41c7831d003d027e3428679010e0a0422b80fd05620acc04f857c8193032426580de819f0c6c087803281971a1433c84a300ef021c14084548087010c03b40c3808618ca05fc0430d6102de02191fe8157010c4dc40a7808620c2050c0431059027602186e68127010c4d640918086267a046c04312ad0216021896c80ff010c4ea407b8086276203cc04312fd01ce02189ca80db010c4e8406b80862642032c0431289018602189c280a3010c26880b301e9006e7698a33093a0b641d883b304f6006a025c5f30065011e25d8497099a1344067404580ca01ac252848d009500fe02191f6805f278c0288930802312a4050400b8952011a003c0070016172c2f882e9000600bc3338011007e0da47748029070e0ba412785a51d661adc3f182ad0e563c0442d81e703c606f40b5871d0e2e1e1c28d86f70abe0114961403f8b9600fa008c5f1000e1acc00582e900061b9c09c80510052270c1828060800f172c00381bf05ba1d24014400785d216941278029060a194427585cb1d661f8c3d08ee90e621cac003800b11a61adc42d81a314fa237c3ac8249145a479c004400b802200a4036800b02a60bcc16d824f0b4a172c46986b70ca24b6c54482ab010a13aa036c06d05b6093c2d280110052234c35b865115d60aac275853101e2054c4e1406d80da0b6c014806f849e3acc3f187df0e561bbc8e881390b9101b616d81bb037a010c0378a3f10ce21ac036406f8086076417c827300de4a744e1406f8086076417c8273037a0b6c94e8821103a01b60148067849e172c3b986b71d660ab43f187df0e561e843778ee91ed20e1c09c86f71232078a021c38f001500fe3d78de1004f3ac40144011860a00a2005c009000f0044028800b004e001c01ec4bb00fd009e179800b000e1b7426f84bb007a47cc0898027029a00fc8ea91e7128d00fe25c845113ea0d143c440278976002c00386dd09be45dc01e908923e609cc8ba82fb036e009c174824f007e2aac0478c5904ca03ec8eb91e706be12e401d403f849e09cc2a0870b02c20a4415583370ea2)) (q (ReplayFast.packedGroup 6 0x36008801b001602b400e86290c460bb415b8163233241e43e786a1093e15c418e863d0c82003401489c112a200644488007021612dc6ff80c28033011c01b802d00a900360088a1f01860064006402185da1f3c7068ef30af212843e78e0d0fae1dac77992270b0604841e5401d802218f4320896f138a275c50f85bf1f4a3f04097804513260d1429889cd04de128402087d712b21dac0e286250061006e00484bb0972004400d8453096e00ba00dc011001e005c00084b90036022c4b740118012008400884b70006128c049807f018a009c024804b091622848c8801c800f03ac0034031817a006a011c4b7001100460088021815602b400cc4b7002712e40034011810a0064056831d00260c1400880350011004604280ad002601e4008865104e24064046831d00e6174496d8749001606e4011803d0062008470f809704190046042807904e20064056831d00260c1416d936500660cbc00882a50e764a7a019d36500460b6c00c80ad063a00cc0e2803d006200e4010820b1c3e02a40214033803201e40428013060a194404685d925821f8c3988e6d02f600ca008c17b048a004401d8033806600fa008c1c504ae03dc7eb400380060042006c00d0021003e0078010806b00d4008403980720042016c02d0021012e06c8010803b0074008404981820042023c1090021011642c801080871e04008403da5fa004201dc5f1016d00de059801080670ffc00840319e260042015c5510021009e36f8010804716e4008402184b2004200fc2ed0e85005e00b8022803b1b7c0ae4019817e004a005c00b00c900461c7805700320bb405689d3269e1f7c377869d137e0044137898c80330e3c0364017801a01fa00ac93312fa4b1403c4013815a01ea007c66700de003600784a3096e004c06c848b01f21144298855b001a0d1428089a4802712e4176805f0fbe1bbc137869d131e27042db8016801f275c25b800d135d000e33380030976004c03d84b9001e16742d685a71326005c4e24013897212dc33380030976004c007859d0b5e0054005401788660d4c7b54015815e02d402640138972006c25b8667097602145128305055e1f8439d80130c5218fc152806102f602bc3328551266621ba009c4b9003628943f387550fc61e3c3338003010a0abc26f85d70d2a3eec337847d0a62005403084f108a20d14009859d0b6e16e4282806b008601946f981db0715004e25c866700060214157801b0bae12dc33785311f7611f426f8093144a1f8c78087e1002a01849b08073060a17743f387550f1a013402184e51c29003e176863d090e1f543c684bb0946004c25b800f12de19c48d0847d0a62005622a916502e6029408d8058801f006c00784a30faa1e343eb8f010c7a12ec4d79361139a17744b782af0ce2468423e8531008e00544ac81cf0306061405c899308aa139403e894704e602948ca801905161284992401592de1f643aa82ed1f5a002c2dc804c80270bb431e84870f9e3784512801a801f1f3c6f084bb138a175c01340038006001625c801a8007005400280130c7a000c7a982b50f9d000e25d803d05da000c25183b509420bc44a392b926a5001600a8013097212dc04980ad00f61a5405080a7076a006c1d085d71e5a1f8c3ef878f000a162c2ce85b90b660194030935109e202343d39201038206f403c8085094612740079189232a183407182c50b09003e00d83b509461274062919511b2023c1a28f7f191631047b6835906b603b42a2800e800b005c2ee8093015a01ec00d8f2d0fc21e343f187710fbe175c1d086450d2a0ed4015801d00c213c42d4863f0f4e06e404483b114320dac00f86170a6219b423e84950009007e056807b0bae1a542788f2d0fbe0e842d487a70fc61dc43c780a1014e106421d83f707f20d6401084a3003d008631f85f10a62184c33785030042067c0ed82170a79007e97b92f308a2123448b401d815a01ec2eb90712592154420c843b07ee0d5c97981a722ca02140aa84a3003a08a42c04017812602b403d801b1e5a1f8c78087710fbe175c1d0869500e613cc4298e7306ba14d42e9853108320ff40308081160216cc04484a30586178c6e9808d077e087a00ac013002a01ac2db8433074e12dc92c8f6b0972024c1a2801b002e018c0304017815a01ec79687e31e021e3c31f936100e6177484a932101a614c49158064802b004c00a80170b6e12ec21984a5074e49647b5834505da000c00f8e710939007e219861f0a6218b476089c4802f005425d8992802b12e400b801b003e1f3c6f08014803f005c31e82ed025a24d434e8989109a126200bc01b0bae19142db8433094a0e9c25b92590d6a1f8c3ef87710dde3b0417687971df6002c001869d0aee086c07081fd134a25442ee8021060e08144de401380fe005c4c784bb086612941d384b70972275c009805f0fbe1bbc34e8ec11381005e03f84bb13ae016c137401385da01fa003c01b09b2001c049801300d601ec00b848b083a3cb473987e300e61e8432d8051029d005e03d85f1004628943f187a1029e1ea429880611f823ce40324013800e01ec049801b0be2005c0118a250fc63c0490b8073003e385c030859f0a82004a00fc0070be2005c0118093003601ec51287e31e02485c03987a10a62007c030859f0025007e50f836900c9) (ReplayFast.packedGroup 3 0x38f0002000c00280cd1301001601186b3000e00240008003001625f44ad82af000a00440008003001625f431e80ad13020bb42eb866f002a419429885a72469002e008800f0011000e00484b70976002c00b80130005002e00484bb096e0044009800e8003003400d800b00220bb40008fa5068a00647c5801d004209ba00eca1f015a264a00cc0110036002c0008a1f12ba16b47e0800d056e02b40b1896f003e259c0158553004900060008029015a0044176869d0f9e38346f086b912dd0006006801b00160adc00882ed1f1602b418e801d0002275c8d889590032008c003401d80220bb40148f8b1389))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30419 : (runProg 6 (evenMask 217) (s30419,get4 s30419 0) p30419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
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
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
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
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s30419 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4062 u15 15) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1118,(R Z5176 u48 48),Z1118,Z1118⟩,⟨Z2007,Z6634,Z2007,Z2007⟩,Z2893⟩,⟨⟨(R u65 Z212 65),(R (R Z4342 u48 48) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u90 Z1317 90),(R Z5568 u48 48),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),Z6848,(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,Z3095⟩,⟨⟨(R u68 Z581 68),Z4681,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1557 32),Z5978,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2581,Z7242,Z2581,Z2581⟩,Z3373⟩,⟨⟨Z940,(R Z4978 u15 15),Z940,Z940⟩,⟨(R u4 Z1833 4),Z6350,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),(R Z7681 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4099 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,(R Z5251 u48 48),Z1146,Z1146⟩,⟨(R Z2053 u8 8),Z6727,(R Z2053 u8 8),(R Z2053 u8 8)⟩,Z2911⟩,⟨⟨(R Z279 u78 78),Z4406,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1349,(R Z5692 u48 48),Z1349,Z1349⟩,⟨(R u14 Z2368 14),Z6961,(R u14 Z2368 14),(R u14 Z2368 14)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4718,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6054,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2648,Z7349,Z2648,Z2648⟩,Z3501⟩,⟨⟨(R u4 Z989 4),(R Z5011 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1874 53),Z6418,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),Z7734,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4142,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1180,Z5302,Z1180,Z1180⟩,⟨Z2079,(R Z6763 u64 64),Z2079,Z2079⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z361 68),(R Z4526 u48 48),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1473,Z5751,Z1473,Z1473⟩,⟨(R u111 Z2433 111),(R Z7067 u64 64),(R u111 Z2433 111),(R u111 Z2433 111)⟩,(R u111 Z3245 111)⟩,⟨⟨(R u111 Z744 111),(R Z4917 u15 15),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u65 Z1698 65),Z6130,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,Z7522,Z2677,Z2677⟩,Z3589⟩,⟨⟨(R u53 Z1033 53),(R Z5044 u15 15),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1939,Z6494,Z1939,Z1939⟩,⟨(R u117 Z2787 117),(R Z7781 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4218,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1224,(R (R Z5491 u48 48) u91 91),Z1224,Z1224⟩,⟨Z2198,Z6825,Z2198,Z2198⟩,(R u121 Z3037 121)⟩,⟨⟨Z440,(R Z4652 u48 48),Z440,Z440⟩,⟨(R u32 Z1504 32),(R Z5851 u48 48),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 Z2485 111),Z7141,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3311⟩,⟨⟨Z864,(R (R Z4957 u15 15) u91 91),Z864,Z864⟩,⟨Z1788,Z6218,Z1788,Z1788⟩,⟨Z2709,(R Z7642 u64 64),Z2709,Z2709⟩,Z3642⟩,⟨⟨Z1093,Z5072,Z1093,Z1093⟩,⟨Z1969,Z6554,Z1969,Z1969⟩,(R u117 Z2835 117),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4073 u15 15),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1123,Z5189,Z1123,Z1123⟩,⟨(R u111 Z2012 111),Z6654,(R u111 Z2012 111),(R u111 Z2012 111)⟩,Z2898⟩,⟨⟨(R u65 Z219 65),(R Z4354 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u90 Z1325 90),Z5574,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u106 Z2279 106),Z6865,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3099 u122 122)⟩,⟨⟨(R Z595 u80 80),Z4690,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1564,Z5990,Z1564,Z1564⟩,⟨Z2602,(R Z7256 u64 64),Z2602,Z2602⟩,Z3390⟩,⟨⟨Z966,(R Z4996 u15 15),Z966,Z966⟩,⟨(R u4 Z1838 4),Z6366,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),Z7693,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4108 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,(R Z5261 u48 48),Z1160,Z1160⟩,⟨Z2059,Z6737,Z2059,Z2059⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R Z303 u8 8) u15 15),Z4420,(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1367,Z5696,Z1367,Z1367⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6992,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,Z3200⟩,⟨⟨(R u14 Z658 14),Z4723,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u32 Z1611 32),Z6070,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2660,Z7356,Z2660,Z2660⟩,Z3528⟩,⟨⟨(R u68 Z1004 68),(R Z5025 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z6434,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z7739,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4166,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1186,Z5309,Z1186,Z1186⟩,⟨(R u106 Z2173 106),Z6770,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z373 68),Z4546,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1481,(R Z5801 u48 48),Z1481,Z1481⟩,⟨(R u111 (R u109 Z2439 109) 111),Z7108,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,(R u111 Z3257 111)⟩,⟨⟨Z748,(R (R Z4922 u15 15) u91 91),Z748,Z748⟩,⟨(R Z1736 u42 42),Z6150,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2684,Z7568,Z2684,Z2684⟩,Z3596⟩,⟨⟨(R u117 Z1058 117),(R Z5048 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,Z6506,Z1948,Z1948⟩,⟨(R u53 Z2807 53),(R Z7793 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4230,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1232 u96 96),(R Z5499 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2220 111),Z6831,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3066⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R Z4665 u48 48),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z5859,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2492,Z7159,Z2492,Z2492⟩,(R Z3315 u96 96)⟩,⟨⟨Z887,(R (R Z4962 u15 15) u91 91),Z887,Z887⟩,⟨Z1808,Z6242,Z1808,Z1808⟩,⟨Z2715,Z7648,Z2715,Z2715⟩,Z3671⟩,⟨⟨Z1101,(R Z5108 u48 48),Z1101,Z1101⟩,⟨Z1973,Z6578,Z1973,Z1973⟩,(R u117 Z2845 117),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4080 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1127,(R (R Z5215 u48 48) u91 91),Z1127,Z1127⟩,⟨(R u111 Z2020 111),Z6674,(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z2903⟩,⟨⟨(R Z251 u8 8),(R Z4366 u91 91),(R Z251 u8 8),(R Z251 u8 8)⟩,⟨(R (R u90 Z1336 90) u122 122),Z5586,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u106 Z2284 106),(R Z6873 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3104 u122 122)⟩,⟨⟨(R u109 Z638 109),Z4696,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1593,Z6006,Z1593,Z1593⟩,⟨(R Z2611 u122 122),(R Z7289 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3427⟩,⟨⟨Z970,(R Z5000 u15 15),Z970,Z970⟩,⟨(R u68 Z1854 68),Z6382,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z7703,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4115 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1165,(R Z5294 u48 48),Z1165,Z1165⟩,⟨Z2068,Z6742,Z2068,Z2068⟩,(R u57 Z2927 57)⟩,⟨⟨Z311,Z4489,Z311,Z311⟩,⟨(R u90 Z1435 90),Z5701,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u106 Z2386 106),(R Z7030 u64 64),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z4906 u15 15) u91 91),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6094,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2666,Z7384,Z2666,Z2666⟩,Z3540⟩,⟨⟨(R u68 Z1012 68),(R (R Z5036 u15 15) u48 48),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6454,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2763 53),(R Z7753 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3827⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z4182,(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R u32 Z1200 32),(R Z5430 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),Z6806,(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z402 1),(R Z4596 u48 48),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1495 u125 125),(R Z5841 u48 48),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u111 (R u109 Z2443 109) 111),Z7118,(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,Z3293⟩,⟨⟨(R Z752 u80 80),(R Z4931 u15 15),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u106 Z1749 106),Z6170,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2693,(R Z7587 u64 64),Z2693,Z2693⟩,Z3616⟩,⟨⟨(R u117 Z1065 117),(R Z5052 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,Z6526,Z1957,Z1957⟩,⟨(R u53 Z2817 53),(R Z7822 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4240,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1248 57),(R Z5508 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,(R Z6838 u64 64),Z2224,Z2224⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z4669 u48 48),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u90 Z1531 90),Z5865,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7175,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3339⟩,⟨⟨Z897,(R Z4967 u15 15),Z897,Z897⟩,⟨Z1816,Z6258,Z1816,Z1816⟩,⟨(R u53 Z2721 53),Z7656,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3684⟩,⟨⟨Z1105,(R Z5141 u48 48),Z1105,Z1105⟩,⟨Z1977,(R Z6598 u64 64),Z1977,Z1977⟩,Z2859,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4095 u15 15) u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,Z5229,Z1134,Z1134⟩,⟨Z2030,(R Z6698 u64 64),Z2030,Z2030⟩,Z2907⟩,⟨⟨Z270,(R Z4394 u48 48),Z270,Z270⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z5688 u48 48),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u109 Z2330 109),Z6897,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3158⟩,⟨⟨(R u109 Z644 109),Z4702,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6026 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2635,Z7333,Z2635,Z2635⟩,Z3491⟩,⟨⟨(R u4 Z980 4),(R Z5006 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),Z6402,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R Z7726 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4122,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1176,Z5298,Z1176,Z1176⟩,⟨Z2073,Z6751,Z2073,Z2073⟩,(R u121 Z2943 121)⟩,⟨⟨Z328,Z4503,Z328,Z328⟩,⟨Z1469,(R Z5734 u48 48),Z1469,Z1469⟩,⟨(R u111 (R u109 Z2429 109) 111),Z7058,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z4912 u15 15),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1659,Z6114,Z1659,Z1659⟩,⟨Z2670,Z7492,Z2670,Z2670⟩,Z3574⟩,⟨⟨Z1023,(R (R Z5040 u15 15) u48 48),Z1023,Z1023⟩,⟨Z1933,Z6470,Z1933,Z1933⟩,⟨(R u117 Z2783 117),(R Z7762 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4198,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1212,(R Z5475 u91 91),Z1212,Z1212⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z6819,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z424 65),Z4620,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u125 125),(R Z5846 u48 48),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 Z2452 111),Z7128,(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3301⟩,⟨⟨(R u65 Z849 65),(R Z4936 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,Z6198,Z1770,Z1770⟩,⟨Z2699,(R Z7604 u64 64),Z2699,Z2699⟩,Z3633⟩,⟨⟨Z1076,(R Z5056 u15 15),Z1076,Z1076⟩,⟨Z1963,Z6538,Z1963,Z1963⟩,⟨(R u53 Z2821 53),(R Z7842 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4252,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),Z5541,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z6843,Z2235,Z2235⟩,Z3085⟩,⟨⟨(R Z544 u91 91),Z4674,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5958,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7221,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3353⟩,⟨⟨Z913,(R Z4974 u15 15),Z913,Z913⟩,⟨(R u4 Z1825 4),Z6274,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),(R Z7666 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3696⟩,⟨⟨Z1114,(R Z5172 u48 48),Z1114,Z1114⟩,⟨(R Z2001 u47 47),Z6614,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2882,(R Z4050 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4064 u15 15) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1119,(R Z5177 u48 48),Z1119,Z1119⟩,⟨(R u111 Z2008 111),Z6638,(R u111 Z2008 111),(R u111 Z2008 111)⟩,Z2894⟩,⟨⟨(R u65 Z213 65),(R (R Z4344 u48 48) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u90 Z1319 90),(R Z5569 u48 48),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u106 Z2269 106),Z6852,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3096⟩,⟨⟨(R u68 Z586 68),Z4682,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1558 32),Z5981,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2582,(R Z7247 u64 64),Z2582,Z2582⟩,Z3382⟩,⟨⟨Z950,(R Z4991 u15 15),Z950,Z950⟩,⟨(R u4 Z1834 4),Z6354,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),(R Z7684 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4100 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,Z5252,Z1151,Z1151⟩,⟨(R (R Z2055 u8 8) u48 48),Z6732,(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,(R u57 Z2914 57)⟩,⟨⟨(R Z280 u78 78),Z4410,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1358,Z5693,Z1358,Z1358⟩,⟨(R u109 (R u106 Z2375 106) 109),(R Z6970 u64 64),(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,Z3183⟩,⟨⟨(R u16 (R u14 Z655 14) 16),Z4719,(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨(R u32 Z1607 32),Z6058,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2649,(R Z7352 u64 64),Z2649,Z2649⟩,Z3503⟩,⟨⟨(R u4 Z990 4),(R (R Z5022 u15 15) u48 48),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),Z6422,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2756 53),Z7735,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4146,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1181,Z5303,Z1181,Z1181⟩,⟨Z2080,Z6767,Z2080,Z2080⟩,Z2999⟩,⟨⟨(R u68 Z366 68),(R Z4528 u48 48),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1474,(R Z5797 u48 48),Z1474,Z1474⟩,⟨(R u111 Z2434 111),Z7095,(R u111 Z2434 111),(R u111 Z2434 111)⟩,(R u111 Z3247 111)⟩,⟨⟨Z745,(R Z4918 u15 15),Z745,Z745⟩,⟨(R Z1706 u105 105),Z6138,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2678,(R Z7530 u64 64),Z2678,Z2678⟩,Z3591⟩,⟨⟨(R u53 Z1038 53),(R Z5045 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,Z6498,Z1942,Z1942⟩,⟨(R u117 Z2788 117),(R Z7786 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4226 u48 48),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1229 u96 96),(R (R Z5492 u48 48) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2199,(R Z6828 u64 64),Z2199,Z2199⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R (R Z464 u12 12) u26 26) u42 42),(R Z4654 u48 48),(R (R (R Z464 u12 12) u26 26) u42 42),(R (R (R Z464 u12 12) u26 26) u42 42)⟩,⟨(R u14 Z1508 14),(R Z5852 u48 48),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u111 Z2486 111),(R Z7144 u64 64),(R u111 Z2486 111),(R u111 Z2486 111)⟩,(R Z3312 u96 96)⟩,⟨⟨Z871,(R (R (R Z4959 u15 15) u48 48) u91 91),Z871,Z871⟩,⟨Z1789,Z6226,Z1789,Z1789⟩,⟨Z2710,Z7643,Z2710,Z2710⟩,Z3645⟩,⟨⟨Z1097,(R (R Z5095 u48 48) u91 91),Z1097,Z1097⟩,⟨Z1970,Z6562,Z1970,Z1970⟩,(R u117 Z2836 117),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4075 u15 15),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1124,Z5191,Z1124,Z1124⟩,⟨(R u111 Z2014 111),Z6658,(R u111 Z2014 111),(R u111 Z2014 111)⟩,Z2900⟩,⟨⟨Z225,(R Z4358 u91 91),Z225,Z225⟩,⟨(R u90 Z1326 90),Z5576,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u106 Z2280 106),(R Z6868 u64 64),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R Z3100 u122 122)⟩,⟨⟨Z599,Z4691,Z599,Z599⟩,⟨Z1566,Z5994,Z1566,Z1566⟩,⟨(R Z2607 u122 122),Z7259,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3413⟩,⟨⟨(R Z967 u91 91),(R Z4997 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1848 68),Z6370,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),(R Z7696 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3776⟩⟩,⟨⟨⟨Z35,(R Z4112 u15 15),Z35,Z35⟩,⟨Z1161,(R Z5278 u48 48),Z1161,Z1161⟩,⟨Z2062,Z6738,Z2062,Z2062⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z304 u8 8),Z4472,(R Z304 u8 8),(R Z304 u8 8)⟩,⟨Z1394,Z5697,Z1394,Z1394⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6997,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u14 Z660 14),Z4730,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6074,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2661,Z7358,Z2661,Z2661⟩,Z3531⟩,⟨⟨(R u68 Z1006 68),(R Z5026 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),Z6442,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),(R Z7740 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4170,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1191 32),Z5311,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2175 106),Z6773,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z379 68),Z4550,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1484,(R Z5838 u48 48),Z1484,Z1484⟩,⟨(R u111 (R u109 Z2440 109) 111),Z7109,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u111 Z749 111),(R Z4923 u15 15),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R Z1738 u42 42),Z6154,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2689,(R Z7577 u64 64),Z2689,Z2689⟩,Z3613⟩,⟨⟨(R u117 Z1059 117),(R Z5049 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,Z6510,Z1949,Z1949⟩,⟨(R u53 Z2808 53),(R Z7796 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4231,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1233 u96 96),(R Z5502 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2221 111),Z6832,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3072⟩,⟨⟨Z493,(R Z4666 u48 48),Z493,Z493⟩,⟨(R u32 Z1515 32),Z5860,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2494,(R Z7162 u64 64),Z2494,Z2494⟩,(R Z3316 u96 96)⟩,⟨⟨(R Z888 u26 26),(R (R Z4963 u15 15) u91 91),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1813,Z6246,Z1813,Z1813⟩,⟨Z2716,(R Z7651 u64 64),Z2716,Z2716⟩,Z3675⟩,⟨⟨Z1102,Z5111,Z1102,Z1102⟩,⟨Z1974,Z6586,Z1974,Z1974⟩,(R u117 Z2846 117),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4088 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,(R Z5221 u91 91),Z1128,Z1128⟩,⟨(R u111 Z2021 111),Z6682,(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z2904⟩,⟨⟨Z257,(R Z4367 u91 91),Z257,Z257⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5656 u48 48),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2293,Z6879,Z2293,Z2293⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z639,Z4697,Z639,Z639⟩,⟨Z1594,Z6010,Z1594,Z1594⟩,⟨Z2613,Z7323,Z2613,Z2613⟩,Z3443⟩,⟨⟨(R u4 Z973 4),(R Z5001 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),Z6386,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R Z7704 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4116 u15 15),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1166,(R Z5295 u48 48),Z1166,Z1166⟩,⟨Z2070,Z6744,Z2070,Z2070⟩,(R u57 Z2929 57)⟩,⟨⟨Z321,Z4490,Z321,Z321⟩,⟨(R u90 Z1436 90),Z5706,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2388,(R Z7036 u64 64),Z2388,Z2388⟩,Z3211⟩,⟨⟨(R u16 (R u14 Z664 14) 16),(R Z4907 u15 15),(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z6098 u64 64),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2667,(R Z7387 u64 64),Z2667,Z2667⟩,Z3543⟩,⟨⟨(R u68 Z1013 68),(R (R Z5037 u15 15) u48 48),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6458,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2780 117),Z7755,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4186,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1205 u8 8),(R (R Z5447 u48 48) u91 91),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6809,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z415 65),Z4598,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u125 125),(R Z5842 u48 48),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u111 Z2445 111),Z7119,(R u111 Z2445 111),(R u111 Z2445 111)⟩,Z3295⟩,⟨⟨(R u1 Z814 1),(R Z4933 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1755 106),Z6182,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2694,Z7588,Z2694,Z2694⟩,Z3617⟩,⟨⟨(R u117 Z1067 117),(R Z5053 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,(R Z6530 u64 64),Z1959,Z1959⟩,⟨(R u53 Z2818 53),(R Z7829 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3875⟩⟩,⟨⟨⟨Z175,Z4242,Z175,Z175⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5525 u48 48),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u111 Z2232 111),Z6839,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z540 u91 91),(R Z4670 u48 48),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u90 Z1533 90),Z5867,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7179,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3341⟩,⟨⟨(R u90 Z899 90),(R Z4970 u15 15),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1817,Z6262,Z1817,Z1817⟩,⟨(R u53 Z2722 53),(R Z7659 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3686⟩,⟨⟨Z1108,Z5144,Z1108,Z1108⟩,⟨Z1981,Z6602,Z1981,Z1981⟩,Z2878,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4096 u15 15) u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1135,Z5234,Z1135,Z1135⟩,⟨Z2031,(R Z6710 u64 64),Z2031,Z2031⟩,Z2908⟩,⟨⟨(R Z275 u78 78),(R Z4396 u48 48),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1343,(R Z5689 u48 48),Z1343,Z1343⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z6900 u64 64),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 Z645 109),Z4706,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6030,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2639,Z7339,Z2639,Z2639⟩,Z3495⟩,⟨⟨(R u4 Z984 4),(R Z5008 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),Z6406,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7728,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4124,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1177,Z5299,Z1177,Z1177⟩,⟨Z2076,Z6753,Z2076,Z2076⟩,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z329,Z4506,Z329,Z329⟩,⟨Z1470,(R Z5735 u48 48),Z1470,Z1470⟩,⟨(R u111 (R u109 Z2430 109) 111),Z7059,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u16 (R u14 Z668 14) 16),(R (R Z4914 u15 15) u48 48),(R u16 (R u14 Z668 14) 16),(R u16 (R u14 Z668 14) 16)⟩,⟨(R u1 Z1663 1),Z6118,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,Z7503,Z2671,Z2671⟩,Z3575⟩,⟨⟨(R u53 Z1027 53),(R (R Z5041 u15 15) u48 48),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1935,Z6478,Z1935,Z1935⟩,⟨(R u117 Z2784 117),Z7764,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4206,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1215,(R (R Z5488 u48 48) u91 91),Z1215,Z1215⟩,⟨Z2189,Z6820,Z2189,Z2189⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z427 65),(R Z4649 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1500,(R Z5848 u48 48),Z1500,Z1500⟩,⟨(R u111 Z2481 111),Z7131,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3302⟩,⟨⟨(R u65 Z851 65),(R (R Z4952 u15 15) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1776,Z6202,Z1776,Z1776⟩,⟨Z2703,(R Z7622 u64 64),Z2703,Z2703⟩,Z3635⟩,⟨⟨Z1077,Z5061,Z1077,Z1077⟩,⟨Z1965,Z6542,Z1965,Z1965⟩,⟨(R u53 Z2822 53),(R Z7845 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4314 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1280 121),(R Z5552 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2239 u105 105),Z6844,(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3086⟩,⟨⟨(R Z545 u91 91),Z4676,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1553,Z5962,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3355⟩,⟨⟨Z917,(R Z4975 u15 15),Z917,Z917⟩,⟨(R u4 Z1827 4),Z6278,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),(R Z7672 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3719⟩,⟨⟨Z1115,(R Z5173 u48 48),Z1115,Z1115⟩,⟨(R Z2002 u47 47),Z6622,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R Z2883 u64 64),(R Z4052 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4066 u15 15),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1121,Z5182,Z1121,Z1121⟩,⟨Z2010,Z6646,Z2010,Z2010⟩,Z2895⟩,⟨⟨(R u65 Z214 65),(R Z4346 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u90 Z1320 90),(R Z5570 u48 48),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u106 Z2271 106),(R Z6855 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3097⟩,⟨⟨(R u68 Z587 68),Z4683,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1560 32),Z5982,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2585,Z7248,Z2585,Z2585⟩,Z3384⟩,⟨⟨Z956,(R Z4993 u15 15),Z956,Z956⟩,⟨(R u4 Z1836 4),Z6358,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),Z7688,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4102 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1156,Z5253,Z1156,Z1156⟩,⟨(R (R Z2056 u8 8) u48 48),Z6734,(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,(R u57 Z2916 57)⟩,⟨⟨Z281,Z4414,Z281,Z281⟩,⟨Z1363,Z5694,Z1363,Z1363⟩,⟨(R u109 Z2376 109),Z6972,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3198⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4720,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨(R u32 Z1608 32),Z6062,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2658,Z7353,Z2658,Z2658⟩,Z3505⟩,⟨⟨(R u68 Z999 68),(R Z5023 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z6426,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),Z7736,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4154,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,Z5304,Z1182,Z1182⟩,⟨Z2081,Z6768,Z2081,Z2081⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z367 68),Z4529,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1476,(R Z5798 u48 48),Z1476,Z1476⟩,⟨(R u111 Z2437 111),(R Z7106 u64 64),(R u111 Z2437 111),(R u111 Z2437 111)⟩,(R u111 Z3254 111)⟩,⟨⟨(R u111 Z746 111),(R Z4919 u15 15),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1712,Z6142,Z1712,Z1712⟩,⟨Z2681,(R Z7538 u64 64),Z2681,Z2681⟩,Z3593⟩,⟨⟨(R u117 Z1053 117),(R Z5046 u15 15),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1945,Z6502,Z1945,Z1945⟩,⟨(R u117 Z2789 117),(R Z7790 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4228 u48 48),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1230 u96 96),(R (R Z5493 u48 48) u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2210 u47 47),Z6829,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3050 u91 91)⟩,⟨⟨(R u90 Z469 90),(R Z4656 u48 48),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1509,Z5853,Z1509,Z1509⟩,⟨(R u111 Z2488 111),Z7154,(R u111 Z2488 111),(R u111 Z2488 111)⟩,(R Z3313 u96 96)⟩,⟨⟨Z877,(R (R Z4960 u15 15) u91 91),Z877,Z877⟩,⟨Z1799,(R Z6230 u64 64),Z1799,Z1799⟩,⟨Z2713,Z7645,Z2713,Z2713⟩,Z3647⟩,⟨⟨Z1098,(R Z5098 u91 91),Z1098,Z1098⟩,⟨Z1971,(R Z6566 u64 64),Z1971,Z1971⟩,(R u117 Z2843 117),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4076 u15 15),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1125,Z5192,Z1125,Z1125⟩,⟨Z2016,Z6666,Z2016,Z2016⟩,Z2901⟩,⟨⟨Z228,(R Z4362 u91 91),Z228,Z228⟩,⟨(R u90 Z1328 90),Z5583,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u106 Z2281 106),Z6870,(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R Z3101 u122 122)⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4692,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1568,Z5998,Z1568,Z1568⟩,⟨(R Z2608 u122 122),(R Z7264 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3422⟩,⟨⟨(R Z968 u91 91),(R Z4998 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1851 68),Z6374,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),Z7699,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4113 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1163,(R Z5292 u48 48),Z1163,Z1163⟩,⟨Z2064,Z6739,Z2064,Z2064⟩,(R u57 Z2922 57)⟩,⟨⟨(R (R Z306 u8 8) u15 15),(R Z4486 u48 48),(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨(R u32 Z1399 32),Z5698,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u109 Z2382 109),(R Z7008 u64 64),(R u109 Z2382 109),(R u109 Z2382 109)⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u14 Z661 14),Z4732,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6082,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2662,(R Z7361 u64 64),Z2662,Z2662⟩,Z3534⟩,⟨⟨(R u68 Z1008 68),(R Z5027 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6446 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2761 53),(R Z7747 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4174,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1193 32),Z5312,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 Z2177 106),Z6775,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z384 u80 80),Z4552,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1485,(R Z5839 u48 48),Z1485,Z1485⟩,⟨(R u111 (R u109 Z2441 109) 111),Z7114,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3291⟩,⟨⟨(R u111 Z750 111),(R Z4925 u15 15),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u106 Z1743 106),Z6162,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2690,Z7578,Z2690,Z2690⟩,Z3614⟩,⟨⟨(R u117 Z1062 117),(R Z5050 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1951,Z6514,Z1951,Z1951⟩,⟨(R u53 Z2809 53),(R Z7807 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4234,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1234 u96 96),(R Z5505 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2222 111),Z6834,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R Z3073 u64 64)⟩,⟨⟨Z509,(R Z4667 u48 48),Z509,Z509⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5861,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2497,Z7168,Z2497,Z2497⟩,Z3317⟩,⟨⟨(R Z890 u26 26),(R (R Z4964 u15 15) u91 91),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1814,Z6250,Z1814,Z1814⟩,⟨Z2717,Z7652,Z2717,Z2717⟩,Z3677⟩,⟨⟨Z1103,Z5114,Z1103,Z1103⟩,⟨Z1975,Z6594,Z1975,Z1975⟩,(R u117 Z2847 117),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4093 u15 15) u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,Z5223,Z1129,Z1129⟩,⟨Z2022,(R Z6686 u64 64),Z2022,Z2022⟩,Z2905⟩,⟨⟨Z258,(R Z4368 u91 91),Z258,Z258⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5673 u48 48),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u111 (R u109 Z2323 109) 111),(R Z6880 u64 64),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u109 Z640 109),Z4698,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1595,Z6014,Z1595,Z1595⟩,⟨Z2623,(R Z7331 u64 64),Z2623,Z2623⟩,Z3488⟩,⟨⟨(R u4 Z976 4),(R Z5003 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),Z6394,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),(R Z7711 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4118 u15 15),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1169,(R Z5296 u48 48),Z1169,Z1169⟩,⟨Z2071,Z6746,Z2071,Z2071⟩,(R u121 Z2936 121)⟩,⟨⟨Z323,Z4496,Z323,Z323⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5718 u48 48),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u106 Z2391 106),(R Z7052 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z4909 u15 15),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6102,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2668,(R Z7394 u64 64),Z2668,Z2668⟩,Z3546⟩,⟨⟨(R u68 Z1015 68),(R (R Z5038 u15 15) u48 48),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z6462,Z1924,Z1924⟩,⟨(R u117 Z2781 117),(R Z7758 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4188,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1209,(R (R Z5457 u48 48) u91 91),Z1209,Z1209⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),(R Z6817 u64 64),(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z418 65),Z4608,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u125 125),(R Z5843 u48 48),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u111 Z2446 111),Z7124,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3296⟩,⟨⟨(R u65 Z840 65),(R Z4934 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z6190,Z1761,Z1761⟩,⟨Z2697,Z7597,Z2697,Z2697⟩,Z3619⟩,⟨⟨(R u117 Z1069 117),(R Z5054 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,Z6533,Z1961,Z1961⟩,⟨(R u53 Z2819 53),(R Z7832 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4246,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5531,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u111 Z2233 111),Z6841,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3083⟩,⟨⟨Z541,(R Z4671 u48 48),Z541,Z541⟩,⟨Z1535,Z5868,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7187 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3351⟩,⟨⟨(R u90 Z901 90),(R (R Z4972 u15 15) u48 48),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1818,Z6266,Z1818,Z1818⟩,⟨(R u53 Z2723 53),Z7661,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3690⟩,⟨⟨Z1110,Z5147,Z1110,Z1110⟩,⟨Z1984,Z6606,Z1984,Z1984⟩,(R Z2880 u64 64),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4097 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,Z5247,Z1137,Z1137⟩,⟨Z2033,Z6713,Z2033,Z2033⟩,Z2909⟩,⟨⟨(R Z276 u78 78),Z4398,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1346,(R Z5690 u48 48),Z1346,Z1346⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z6916 u64 64),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z646 u78 78),Z4708,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6038,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2645,(R Z7342 u64 64),Z2645,Z2645⟩,Z3496⟩,⟨⟨(R u4 Z986 4),(R Z5009 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),Z6410,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R Z7729 u64 64),Z2753,Z2753⟩,Z3794⟩⟩,⟨⟨⟨Z88,(R Z4130 u91 91),Z88,Z88⟩,⟨Z1178,Z5300,Z1178,Z1178⟩,⟨Z2077,Z6754,Z2077,Z2077⟩,(R u57 Z2947 57)⟩,⟨⟨Z330,Z4510,Z330,Z330⟩,⟨Z1471,(R Z5736 u48 48),Z1471,Z1471⟩,⟨(R u111 (R u109 Z2431 109) 111),Z7062,(R u111 (R u109 Z2431 109) 111),(R u111 (R u109 Z2431 109) 111)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u14 Z670 14),(R Z4915 u15 15),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u65 Z1689 65),Z6122,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2672,(R Z7511 u64 64),Z2672,Z2672⟩,Z3577⟩,⟨⟨(R u53 Z1030 53),(R Z5042 u15 15),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1937,Z6486,Z1937,Z1937⟩,⟨(R u117 Z2785 117),(R Z7765 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4208,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1218,(R (R Z5489 u48 48) u91 91),Z1218,Z1218⟩,⟨Z2193,Z6821,Z2193,Z2193⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z430 65),(R Z4650 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1502 32),(R Z5849 u48 48),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2482 111),Z7133,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3304⟩,⟨⟨(R u65 Z854 65),(R (R Z4954 u15 15) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,Z6206,Z1782,Z1782⟩,⟨Z2706,Z7637,Z2706,Z2706⟩,Z3637⟩,⟨⟨Z1087,(R Z5066 u48 48),Z1087,Z1087⟩,⟨Z1966,Z6546,Z1966,Z1966⟩,⟨(R u117 Z2833 117),(R Z7851 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4315 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u90 Z1315 90),(R Z5566 u48 48),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2242,Z6846,Z2242,Z2242⟩,Z3087⟩,⟨⟨(R u68 Z574 68),Z4678,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1554 32),Z5966,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2560,(R Z7237 u64 64),Z2560,Z2560⟩,Z3357⟩,⟨⟨Z935,(R Z4976 u15 15),Z935,Z935⟩,⟨(R u4 Z1828 4),Z6286,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z7674,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3725⟩,⟨⟨Z1116,(R Z5174 u48 48),Z1116,Z1116⟩,⟨(R Z2003 u47 47),(R Z6626 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2890,(R Z4054 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4068 u15 15),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1122,Z5186,Z1122,Z1122⟩,⟨(R u111 Z2011 111),(R Z6650 u64 64),(R u111 Z2011 111),(R u111 Z2011 111)⟩,Z2896⟩,⟨⟨(R u65 Z218 65),(R Z4350 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u90 Z1322 90),(R Z5571 u48 48),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2274,(R Z6862 u64 64),Z2274,Z2274⟩,Z3098⟩,⟨⟨(R u68 Z592 68),Z4686,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1562 32),Z5986,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2598,Z7253,Z2598,Z2598⟩,Z3385⟩,⟨⟨(R Z964 u91 91),(R (R Z4995 u15 15) u48 48),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1837 4),Z6362,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),Z7691,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4104 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1158,Z5255,Z1158,Z1158⟩,⟨Z2058,Z6736,Z2058,Z2058⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z302 u8 8) u15 15),Z4418,(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1364,Z5695,Z1364,Z1364⟩,⟨(R u109 Z2377 109),(R Z6991 u64 64),(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3199⟩,⟨⟨(R u14 Z657 14),Z4722,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6066,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2659,Z7355,Z2659,Z2659⟩,Z3527⟩,⟨⟨(R u68 Z1002 68),(R Z5024 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6430,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2758 53),Z7737,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4162 u48 48),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1184 32),Z5306,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2082,Z6769,Z2082,Z2082⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z372 68),Z4530,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1479,(R Z5800 u48 48),Z1479,Z1479⟩,⟨(R u111 (R u109 Z2438 109) 111),Z7107,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,(R u111 Z3256 111)⟩,⟨⟨(R u111 Z747 111),(R Z4920 u15 15),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R Z1734 u42 42),Z6146,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2683,(R Z7556 u64 64),Z2683,Z2683⟩,Z3594⟩,⟨⟨(R u117 Z1056 117),(R Z5047 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1947,Z6505,Z1947,Z1947⟩,⟨Z2805,Z7792,Z2805,Z2805⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4229,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1231,(R Z5498 u91 91),Z1231,Z1231⟩,⟨(R Z2212 u47 47),Z6830,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3052⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4658 u48 48),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u14 Z1510 14),Z5856,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2491,(R Z7157 u64 64),Z2491,Z2491⟩,(R Z3314 u96 96)⟩,⟨⟨(R Z885 u26 26),(R (R Z4961 u15 15) u91 91),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1803,Z6238,Z1803,Z1803⟩,⟨Z2714,Z7646,Z2714,Z2714⟩,Z3651⟩,⟨⟨Z1100,(R Z5101 u91 91),Z1100,Z1100⟩,⟨Z1972,Z6570,Z1972,Z1972⟩,(R u117 Z2844 117),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4077 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1126,(R Z5208 u91 91),Z1126,Z1126⟩,⟨(R u111 Z2018 111),(R Z6670 u64 64),(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z2902⟩,⟨⟨(R u14 Z248 14),(R Z4365 u91 91),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u90 Z1331 90),Z5585,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u106 Z2282 106),Z6872,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3102 u122 122)⟩,⟨⟨Z637,Z4694,Z637,Z637⟩,⟨Z1571,Z6002,Z1571,Z1571⟩,⟨(R Z2610 u122 122),(R Z7282 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3425⟩,⟨⟨(R Z969 u91 91),(R Z4999 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1853 68),Z6378,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),Z7701,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4114 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1164,(R Z5293 u48 48),Z1164,Z1164⟩,⟨Z2066,Z6741,Z2066,Z2066⟩,(R u57 Z2926 57)⟩,⟨⟨Z310,(R Z4488 u48 48),Z310,Z310⟩,⟨(R u32 Z1401 32),Z5699,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u106 Z2385 106),(R Z7021 u64 64),(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u14 Z662 14),(R Z4904 u15 15),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u32 Z1617 32),Z6086,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2665,(R Z7369 u64 64),Z2665,Z2665⟩,Z3539⟩,⟨⟨(R u68 Z1010 68),(R Z5028 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),Z6450,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),Z7750,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4178,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u32 Z1197 32),(R (R Z5424 u48 48) u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 Z2180 106),(R Z6778 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z398 1),(R Z4594 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R Z5840 u48 48),Z1487,Z1487⟩,⟨(R u111 (R u109 Z2442 109) 111),(R Z7117 u64 64),(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,Z3292⟩,⟨⟨(R u111 Z751 111),(R (R Z4930 u15 15) u48 48),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u106 Z1746 106),(R Z6166 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2692,Z7582,Z2692,Z2692⟩,Z3615⟩,⟨⟨(R u117 Z1064 117),(R Z5051 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,Z6518,Z1954,Z1954⟩,⟨(R u53 Z2810 53),(R Z7814 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4238,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,(R Z5507 u91 91),Z1235,Z1235⟩,⟨Z2223,Z6835,Z2223,Z2223⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z4668 u48 48),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u14 Z1520 14),Z5862,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2506 u80 80),(R Z7169 u64 64),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3331⟩,⟨⟨(R u90 Z895 90),(R (R Z4965 u15 15) u91 91),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1815,Z6254,Z1815,Z1815⟩,⟨Z2718,Z7654,Z2718,Z2718⟩,Z3680⟩,⟨⟨Z1104,(R Z5131 u48 48),Z1104,Z1104⟩,⟨Z1976,(R Z6597 u64 64),Z1976,Z1976⟩,(R u117 Z2848 117),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4094 u15 15) u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1132,(R Z5228 u48 48),Z1132,Z1132⟩,⟨Z2026,Z6694,Z2026,Z2026⟩,Z2906⟩,⟨⟨Z264,Z4374,Z264,Z264⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z5687 u48 48),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u111 (R u109 Z2325 109) 111),(R Z6883 u64 64),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u109 Z641 109),Z4699,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1599,Z6022,Z1599,Z1599⟩,⟨Z2634,Z7332,Z2634,Z2634⟩,Z3489⟩,⟨⟨(R u4 Z978 4),(R (R Z5005 u15 15) u48 48),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),(R Z6398 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),(R Z7722 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4120 u15 15),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1172,(R Z5297 u48 48),Z1172,Z1172⟩,⟨Z2072,(R Z6747 u64 64),Z2072,Z2072⟩,(R u121 Z2938 121)⟩,⟨⟨Z327,Z4498,Z327,Z327⟩,⟨Z1447,(R Z5732 u48 48),Z1447,Z1447⟩,⟨(R u111 (R u109 Z2428 109) 111),Z7056,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R Z4910 u15 15),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6106,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2669,(R Z7397 u64 64),Z2669,Z2669⟩,Z3550⟩,⟨⟨(R u68 Z1016 68),(R (R Z5039 u15 15) u48 48),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,Z6466,Z1928,Z1928⟩,⟨(R u117 Z2782 117),Z7759,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4194 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1211,(R (R Z5474 u48 48) u91 91),Z1211,Z1211⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z6818,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z421 65),Z4614,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1498 u125 125),(R Z5845 u48 48),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u111 Z2447 111),(R Z7127 u64 64),(R u111 Z2447 111),(R u111 Z2447 111)⟩,Z3298⟩,⟨⟨(R u65 Z843 65),(R Z4935 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6194,Z1765,Z1765⟩,⟨Z2698,Z7599,Z2698,Z2698⟩,Z3620⟩,⟨⟨Z1070,(R Z5055 u15 15),Z1070,Z1070⟩,⟨Z1962,Z6534,Z1962,Z1962⟩,⟨(R u53 Z2820 53),(R Z7839 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4250,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5535 u48 48),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u111 Z2234 111),Z6842,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3084⟩,⟨⟨(R Z543 u91 91),(R Z4672 u48 48),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u90 Z1544 90),Z5954,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7217,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3352⟩,⟨⟨(R u90 Z908 90),(R Z4973 u15 15),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1822 4),Z6270,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z7663,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3691⟩,⟨⟨Z1113,(R Z5158 u48 48),Z1113,Z1113⟩,⟨(R Z1998 u47 47),Z6610,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R Z2881 u64 64),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4098 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1141,Z5249,Z1141,Z1141⟩,⟨(R (R Z2052 u8 8) u48 48),Z6721,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,Z2910⟩,⟨⟨Z277,Z4402,Z277,Z277⟩,⟨Z1347,(R Z5691 u48 48),Z1347,Z1347⟩,⟨Z2348,(R Z6931 u64 64),Z2348,Z2348⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4714,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R Z1603 u96 96),Z6050,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2647,Z7343,Z2647,Z2647⟩,Z3498⟩,⟨⟨(R u4 Z987 4),(R Z5010 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,Z6414,Z1871,Z1871⟩,⟨(R u53 Z2754 53),Z7733,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4134,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1179,Z5301,Z1179,Z1179⟩,⟨Z2078,Z6755,Z2078,Z2078⟩,(R u57 Z2948 57)⟩,⟨⟨Z332,Z4520,Z332,Z332⟩,⟨Z1472,(R Z5737 u48 48),Z1472,Z1472⟩,⟨(R u111 Z2432 111),Z7064,(R u111 Z2432 111),(R u111 Z2432 111)⟩,(R u111 Z3243 111)⟩,⟨⟨Z743,(R Z4916 u15 15),Z743,Z743⟩,⟨(R u65 Z1692 65),Z6126,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2675,(R Z7521 u64 64),Z2675,Z2675⟩,Z3579⟩,⟨⟨(R u53 Z1032 53),(R Z5043 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1938,(R Z6490 u64 64),Z1938,Z1938⟩,⟨(R u117 Z2786 117),(R Z7775 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4210,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1221,(R (R Z5490 u48 48) u91 91),Z1221,Z1221⟩,⟨Z2197,Z6823,Z2197,Z2197⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z436 u105 105),(R Z4651 u48 48),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5850 u48 48),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u111 Z2483 111),(R Z7136 u64 64),(R u111 Z2483 111),(R u111 Z2483 111)⟩,Z3307⟩,⟨⟨Z859,(R (R Z4955 u15 15) u91 91),Z859,Z859⟩,⟨Z1787,Z6210,Z1787,Z1787⟩,⟨Z2707,Z7639,Z2707,Z2707⟩,Z3641⟩,⟨⟨Z1088,Z5067,Z1088,Z1088⟩,⟨Z1968,Z6550,Z1968,Z1968⟩,(R u117 Z2834 117),Z3882⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4334 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u90 Z1316 90),(R Z5567 u48 48),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),(R Z6847 u64 64),(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,Z3088⟩,⟨⟨(R u68 Z580 68),Z4680,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1555 32),Z5974,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2576,Z7238,Z2576,Z2576⟩,Z3359⟩,⟨⟨Z938,(R Z4977 u15 15),Z938,Z938⟩,⟨(R u4 Z1831 4),(R Z6290 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R Z7677 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3726⟩,⟨⟨Z1117,(R Z5175 u48 48),Z1117,Z1117⟩,⟨Z2004,Z6630,Z2004,Z2004⟩,Z2892,(R Z4056 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30419 ok30419)
