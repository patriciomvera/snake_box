import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s16425 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9297996778346138517550) (lf 155659) (lf 155659)) (node (lf 31339772698647) (lf 8559964868217642598414) (lf 31339772698647) (lf 31339772698647)) (lf 1007725) (lf 1135009369605242938)) (node (node (lf 6420178585566483398790) (lf 927843783054671926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1026930679425286276) (lf 891794096388620308) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8389369917) (lf 1026916379263352860)) (node (node (lf 981886983952621706) (lf 1008908579166224442) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15101206735) (lf 6936804522011184791584) (lf 15101206735) (lf 15101206735)) (lf 3375445) (lf 1026943867054456860)) (node (node (lf 1368103) (lf 138546787582054) (lf 1368103) (lf 1368103)) (node (lf 68725718556701) (lf 990910671586295896) (lf 68725718556701) (lf 68725718556701)) (lf 9060384796) (lf 981871586225864734))) (node (node (node (lf 1597603) (lf 9298140893534214635566) (lf 1597603) (lf 1597603)) (node (lf 11585104750433446215706) (lf 6936768483318561112078) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 8389501005) (lf 125353251864662)) (node (node (lf 14026940557) (lf 113255469662262) (lf 14026940557) (lf 14026940557)) (node (lf 15638012103) (lf 8117288050842128351254) (lf 15638012103) (lf 15638012103)) (lf 3260687) (lf 112155286749212)) (node (node (lf 51131384602653) (lf 9298140910026889052236) (lf 51131384602653) (lf 51131384602653)) (node (lf 52232775721043) (lf 990879885260718112) (lf 52232775721043) (lf 52232775721043)) (lf 3514795) (lf 783713200071098398)) (node (node (lf 1400875) (lf 6124985642184786214924) (lf 1400875) (lf 1400875)) (lf 53332689936415) (lf 837756401169678366) (lf 94561624293420))) (node (node (node (lf 1187975) (lf 1008908577555300404) (lf 1187975) (lf 1187975)) (node (lf 4094074925) (lf 8117459183229922230286) (lf 4094074925) (lf 4094074925)) (lf 15906709713) (lf 86864908501020)) (node (node (lf 84022336846697872777953286) (lf 1135030259721961526) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13893197963) (lf 8117540252421261557782) (lf 13893197963) (lf 13893197963)) (lf 3457325) (lf 102261426962460)) (node (node (lf 52228882915351) (lf 119852807929940) (lf 52228882915351) (lf 52228882915351)) (node (lf 14564262040) (lf 7969840217733447778360) (lf 14564262040) (lf 14564262040)) (lf 3285391) (lf 837756396002263070)) (node (node (lf 103915460059301) (lf 693631314737446924) (lf 103915460059301) (lf 103915460059301)) (lf 6510223393) (lf 918829990421299246) (lf 8265060173910305767468))) (node (node (node (lf 10403029131) (lf 119852807929908) (lf 10403029131) (lf 10403029131)) (node (lf 4094107681) (lf 6125039689778361270292) (lf 4094107681) (lf 4094107681)) (lf 8121131093) (lf 837764092583575580)) (node (node (lf 12416458905) (lf 981886979388637242) (lf 12416458905) (lf 12416458905)) (node (lf 8707854109071898083468) (lf 8117396139432208695322) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3359035) (lf 119852807913500)) (node (node (lf 6509830175) (lf 119854821228630) (lf 6509830175) (lf 6509830175)) (node (lf 53332555817037) (lf 7969930291925018607676) (lf 53332555817037) (lf 53332555817037)) (lf 3416479) (lf 918821191039942686)) (node (node (lf 11879702695) (lf 846753702068322316) (lf 11879702695) (lf 11879702695)) (lf 107598678076773038304280612) (lf 138547391594548) (lf 95663283404846)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927837188803641390) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1396146124410372118) (lf 8117261024846317568014) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 811083) (lf 1135019265344110668)) (node (node (lf 7600842271574514024582) (lf 1008908577555300406) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 98530627489893313900199942) (lf 6936669408524805292054) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139104060407996) (lf 3624304668)) (node (node (lf 51129505521691) (lf 1135009369001230394) (lf 51129505521691) (lf 51129505521691)) (node (lf 15101206733) (lf 8117396142730743578656) (lf 15101206733) (lf 15101206733)) (lf 3539285) (lf 138546787434524)) (node (node (lf 783718705347707014) (lf 828747000475746330) (lf 783718705347707014) (lf 783718705347707014)) (lf 139103053766861) (lf 125353251864604) (lf 8265123216608507674654))) (node (node (node (lf 1220741) (lf 1135002771931463726) (lf 1220741) (lf 1220741)) (node (lf 12685107355) (lf 7305739393590442262542) (lf 12685107355) (lf 12685107355)) (lf 2072813) (lf 119855693889626)) (node (node (lf 10134659219) (lf 5772050486) (lf 10134659219) (lf 10134659219)) (node (lf 15638077641) (lf 792716004097916950) (lf 15638077641) (lf 15638077641)) (lf 3440925) (lf 119852807667740)) (node (node (lf 51131384569869) (lf 1135019264605732940) (lf 51131384569869) (lf 51131384569869)) (node (lf 52232641372183) (lf 7231952430489609371686) (lf 52232641372183) (lf 52232641372183)) (lf 3457381) (lf 783713202218582046)) (node (node (lf 11745468587) (lf 8117234002149041668108) (lf 11745468587) (lf 11745468587)) (lf 52232641437727) (lf 86870478979102) (lf 981879282806980652))) (node (node (node (lf 1187973) (lf 112155823800372) (lf 1187973) (lf 1187973)) (node (lf 8389107757) (lf 1044913185855619086) (lf 8389107757) (lf 8389107757)) (lf 15839592624) (lf 927828389891653660)) (node (node (lf 86871620378758) (lf 138546787582006) (lf 86871620378758) (lf 86871620378758)) (node (lf 1679437) (lf 6125039693076896153626) (lf 1679437) (lf 1679437)) (lf 3522863) (lf 112155958018076)) (node (node (lf 10551960966121102950414) (lf 138546787303508) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 104576584825608357357961290) (lf 8560172056890246201400) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424627) (lf 86867190399006)) (node (node (lf 130304812916909) (lf 6936696424625011425292) (lf 130304812916909) (lf 130304812916909)) (lf 123709622460577) (lf 1008901982968873006) (lf 94566053740588))) (node (node (node (lf 11476787339) (lf 138546787303476) (lf 11476787339) (lf 11476787339)) (node (lf 466993) (lf 8117288049742616723476) (lf 466993) (lf 466993)) (lf 7852564565) (lf 1008900880973791260)) (node (node (lf 32437673631771) (lf 1135009369000935482) (lf 32437673631771) (lf 32437673631771)) (node (lf 52232104501263) (lf 8117414153830718210074) (lf 52232104501263) (lf 52232104501263)) (lf 3506491) (lf 8053751836)) (node (node (lf 88521290481808) (lf 1135030259721961558) (lf 88521290481808) (lf 88521290481808)) (node (lf 68725718605909) (lf 7674737355146901635140) (lf 68725718605909) (lf 68725718605909)) (lf 86870478536732) (lf 918821192247902238)) (node (node (lf 1450033) (lf 5903624714399380570126) (lf 1450033) (lf 1450033)) (lf 1062977070777794724) (lf 8926183478) (lf 1135002771930906670)))) (node (node (node (node (lf 1138823) (lf 95665565368366) (lf 1138823) (lf 1138823)) (node (lf 8120639541) (lf 6936696425724523053070) (lf 8120639541) (lf 8120639541)) (lf 1941707) (lf 8926183508)) (node (node (lf 3288604689) (lf 1135009369000722486) (lf 3288604689) (lf 3288604689)) (node (lf 113263053914246) (lf 8117261029244364079126) (lf 113263053914246) (lf 113263053914246)) (lf 3195139) (lf 5637570588)) (node (node (lf 33537051025421) (lf 981896874993287244) (lf 33537051025421) (lf 33537051025421)) (node (lf 5839167571) (lf 8117414157129253093408) (lf 5839167571) (lf 5839167571)) (lf 3490135) (lf 774706000950558750)) (node (node (lf 3288670247) (lf 972878682836893752) (lf 3288670247) (lf 3288670247)) (lf 1135030266232520908) (lf 9060532252) (lf 9298167906335885885470))) (node (node (node (lf 188423) (lf 5771804724) (lf 188423) (lf 188423)) (node (lf 4094124085) (lf 7674692289463813898254) (lf 4094124085) (lf 4094124085)) (lf 15906676941) (lf 1135032459349426276)) (node (node (lf 1220629) (lf 119852807929910) (lf 1220629) (lf 1220629)) (node (lf 6107537483) (lf 828744801116946454) (lf 6107537483) (lf 6107537483)) (lf 3408159) (lf 8053506076)) (node (node (lf 1302559) (lf 1135020364117213262) (lf 1302559) (lf 1302559)) (node (lf 1777753) (lf 882796792738512934) (lf 1777753) (lf 1777753)) (lf 3457383) (lf 86865042898974)) (node (node (lf 12550758539) (lf 7969669056758351577100) (lf 12550758539) (lf 12550758539)) (lf 6510338129) (lf 86870479126558) (lf 981879282806997036))) (node (node (node (lf 1253521) (lf 112158239719476) (lf 1253521) (lf 1253521)) (node (lf 16912982202) (lf 7969669061156398088212) (lf 16912982202) (lf 16912982202)) (lf 958547) (lf 1008893184392282140)) (node (node (lf 3825410069) (lf 918836586618650682) (lf 3825410069) (lf 3825410069)) (node (lf 121510062301387) (lf 7305631313796454940698) (lf 121510062301387) (lf 121510062301387)) (lf 3506485) (lf 112158239719452)) (node (node (lf 10805829783) (lf 1135026961187029076) (lf 10805829783) (lf 10805829783)) (node (lf 104576584825607806998102042) (lf 936849883871707192) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3252619) (lf 1134993975837900830)) (node (node (lf 8707655931444491223180) (lf 7969741114352389636108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 123709555343520) (lf 1135002772669693998) (lf 1135001672419557420))) (node (node (node (lf 774698310208405636) (lf 1135026961187029044) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 13356277955) (lf 6936804515414115024916) (lf 13356277955) (lf 13356277955)) (lf 8121032793) (lf 95661135872028)) (node (node (lf 50031738707987) (lf 102262635151418) (lf 50031738707987) (lf 50031738707987)) (node (lf 114363102478534) (lf 990876586725834778) (lf 114363102478534) (lf 114363102478534)) (lf 3260743) (lf 6845808668)) (node (node (lf 123156108083344) (lf 1008926171352268890) (lf 123156108083344) (lf 123156108083344)) (node (lf 68725718605853) (lf 990899676470018116) (lf 68725718605853) (lf 68725718605853)) (lf 9060122652) (lf 927828392710619166)) (node (node (lf 11879702697) (lf 5903633721598635327502) (lf 11879702697) (lf 11879702697)) (lf 13208364209366475784230) (lf 8926462006) (lf 95665565122606)))) (node (node (node (node (lf 1335435) (lf 95665565384750) (lf 1335435) (lf 1335435)) (node (lf 12416516248) (lf 720654012013346830) (lf 12416516248) (lf 12416516248)) (lf 1941613) (lf 8926314580)) (node (node (lf 11879456911) (lf 981896874993221686) (lf 11879456911) (lf 11879456911)) (node (lf 5973352521) (lf 6936696430122569564182) (lf 5973352521) (lf 5973352521)) (lf 3383707) (lf 6845530140)) (node (node (lf 33537319477269) (lf 1008918473160179788) (lf 33537319477269) (lf 33537319477269)) (node (lf 51132995510293) (lf 8117504229121800667168) (lf 51132995510293) (lf 51132995510293)) (lf 3440987) (lf 8043555122140730982430)) (node (node (lf 15637749927) (lf 6789041407241773760524) (lf 15637749927) (lf 15637749927)) (lf 53332690034767) (lf 783713205641134110) (lf 1134993975838294046))) (node (node (node (lf 1237127) (lf 138546787041332) (lf 1237127) (lf 1237127)) (node (lf 33539064504365) (lf 7305793436785970806798) (lf 33539064504365) (lf 33539064504365)) (lf 15906480301) (lf 138547391594616)) (node (node (lf 10000416900) (lf 1008926169741606966) (lf 10000416900) (lf 10000416900)) (node (lf 14698520779) (lf 846759199626461206) (lf 14698520779) (lf 14698520779)) (lf 3260711) (lf 102260219002908)) (node (node (lf 18144022421519) (lf 981897976518230094) (lf 18144022421519) (lf 18144022421519)) (node (lf 66526963769429) (lf 7969822198936891752496) (lf 66526963769429) (lf 66526963769429)) (lf 3359083) (lf 1008893184392462366)) (node (node (lf 90673421238059478307651596) (lf 6789095450437302304780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6510321745) (lf 1026915281966759980) (lf 837764096744439852))) (node (node (node (lf 1646745) (lf 119852807913524) (lf 1646745) (lf 1646745)) (node (lf 1532063) (lf 6936669407425293664276) (lf 1532063) (lf 1532063)) (lf 811059) (lf 1134993975837704220)) (node (node (lf 14563877015) (lf 8043708259921224646714) (lf 14563877015) (lf 14563877015)) (node (lf 121510062301325) (lf 6789194537325686030362) (lf 121510062301325) (lf 121510062301325)) (lf 3424567) (lf 1008919572671741980)) (node (node (lf 10671546511) (lf 138546787434580) (lf 10671546511) (lf 10671546511)) (node (lf 120960977551514) (lf 1044936275599802424) (lf 120960977551514) (lf 120960977551514)) (lf 3449251) (lf 837756397881344030)) (node (node (lf 11142328842871013457934) (lf 7305739392490930634764) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 811043) (lf 119855693643828) (lf 94566053888044))) (node (node (node (lf 43433863667727) (lf 125352379449396) (lf 43433863667727) (lf 43433863667727)) (node (lf 46734412161093) (lf 8117414150532183326740) (lf 46734412161093) (lf 46734412161093)) (lf 1024123) (lf 95663149137948)) (node (node (lf 120409073868939) (lf 981886981401952314) (lf 120409073868939) (lf 120409073868939)) (node (lf 53331750412365) (lf 6789194540624220913696) (lf 53331750412365) (lf 53331750412365)) (lf 3440975) (lf 1026940568519524380)) (node (node (lf 1351717) (lf 1135026961187274842) (lf 1351717) (lf 1351717)) (node (lf 53332555702301) (lf 990900775981645894) (lf 53332555702301) (lf 53332555702301)) (lf 112159112134684) (lf 1008893184392724510)) (node (node (lf 3959857203) (lf 7231799294908138962958) (lf 3959857203) (lf 3959857203)) (lf 15638241481) (lf 102263641767994) (lf 837765193974366254))))) (node (node (node (node (node (lf 286731) (lf 918829987267182638) (lf 286731) (lf 286731)) (node (lf 1396146674501828646) (lf 5903651735997144842254) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 893003) (lf 112159112200268)) (node (node (lf 7600770206283894702214) (lf 102260219002934) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1026932878649892996) (lf 936830092662407188) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 114852565098911132447113276) (lf 95664357097500)) (node (node (lf 18143888236565) (lf 9298167921729048674362) (lf 18143888236565) (lf 18143888236565)) (node (lf 123709085573265) (lf 7231952427191074488352) (lf 123709085573265) (lf 123709085573265)) (lf 3391829) (lf 123153356161052)) (node (node (lf 30239724216359) (lf 828739303894351884) (lf 30239724216359) (lf 30239724216359)) (node (lf 68725718491165) (lf 1044953867785846872) (lf 68725718491165) (lf 68725718491165)) (lf 8926183452) (lf 1008893184392740894))) (node (node (node (lf 7158066364012550996100) (lf 1008901982096457774) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94905178115550791936065562) (lf 7969786151448175050766) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8389500973) (lf 8926462038)) (node (node (lf 11879587985) (lf 981897974504865846) (lf 11879587985) (lf 11879587985)) (node (lf 14027399365) (lf 720658410059857942) (lf 14027399365) (lf 14027399365)) (lf 3227927) (lf 113254932594716)) (node (node (lf 33537050976269) (lf 1008918474770874444) (lf 33537050976269) (lf 33537050976269)) (node (lf 52232775721031) (lf 1044923081460269088) (lf 52232775721031) (lf 52232775721031)) (lf 3375461) (lf 783713200205316126)) (node (node (lf 3154485291) (lf 6789068428839538032652) (lf 3154485291) (lf 3154485291)) (lf 52232909938767) (lf 918821194462494750) (lf 837764092583641132))) (node (node (node (lf 1253511) (lf 102261426962484) (lf 1253511) (lf 1253511)) (node (lf 4094074909) (lf 8117504219226196017166) (lf 4094074909) (lf 4094074909)) (lf 15906513073) (lf 86865042718748)) (node (node (lf 84023517438318590189256710) (lf 1135032458745249846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14698504387) (lf 972859989193064470) (lf 14698504387) (lf 14698504387)) (lf 3408175) (lf 102262634922012)) (node (node (lf 52228882915343) (lf 123151745466452) (lf 52228882915343) (lf 52228882915343)) (node (lf 123159866572952) (lf 8117414170323392626744) (lf 123159866572952) (lf 123159866572952)) (lf 3482023) (lf 918821190502891550)) (node (node (lf 103915460059277) (lf 6125039685380314759180) (lf 103915460059277) (lf 103915460059277)) (lf 123709890961617) (lf 95666437783598) (lf 94563772039212))) (node (node (node (lf 11476770955) (lf 123151745466420) (lf 11476770955) (lf 11476770955)) (node (lf 499769) (lf 6789122476433113088020) (lf 499769) (lf 499769)) (lf 8121131061) (lf 94563637493788)) (node (node (lf 14563942553) (lf 1008908577555513402) (lf 14563942553) (lf 14563942553)) (node (lf 52232238784583) (lf 7305757414586021543962) (lf 52232238784583) (lf 52232238784583)) (lf 3391803) (lf 123151745450012)) (node (node (lf 6509830173) (lf 1135026961187029078) (lf 6509830173) (lf 6509830173)) (node (lf 68725987057755) (lf 8117540273311982485564) (lf 68725987057755) (lf 68725987057755)) (lf 3441021) (lf 918821191174160414)) (node (node (lf 11879702671) (lf 8117450174931155845132) (lf 11879702671) (lf 11879702671)) (lf 107598678076771388835266596) (lf 102263507337270) (lf 981880382318608430)))) (node (node (node (node (lf 1138821) (lf 95663283666990) (lf 1138821) (lf 1138821)) (node (lf 3825655861) (lf 693632414249074702) (lf 3825655861) (lf 3825655861)) (lf 811051) (lf 113258623828046)) (node (node (lf 1140973581) (lf 1026922976333217846) (lf 1140973581) (lf 1140973581)) (node (lf 927851487757353094) (lf 7231817313704694988822) (lf 927851487757353094) (lf 927851487757353094)) (lf 1024121) (lf 102258474123292)) (node (node (lf 15944730714125) (lf 927853679062138956) (lf 15944730714125) (lf 15944730714125)) (node (lf 15101206729) (lf 828750298675085344) (lf 15101206729) (lf 15101206729)) (lf 3408215) (lf 138546787581980)) (node (node (lf 92370185240710) (lf 828750299010629664) (lf 92370185240710) (lf 92370185240710)) (lf 139103322218701) (lf 125353386082332) (lf 981871588239163422))) (node (node (node (lf 1351813) (lf 112155286749236) (lf 1351813) (lf 1351813)) (node (lf 12550758555) (lf 7674674275065304383502) (lf 12550758555) (lf 12550758555)) (lf 1941709) (lf 123154228625504)) (node (node (lf 10403094675) (lf 119852807913526) (lf 10403094675) (lf 10403094675)) (node (lf 15638143177) (lf 6936804516513626652694) (lf 15638143177) (lf 15638143177)) (lf 3473693) (lf 123151745204252)) (node (node (lf 85837127663781805736280084) (lf 1135019264605880396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12617996333166656897094) (lf 828753597209968678) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3506533) (lf 8043564129339985739806)) (node (node (lf 11611234467) (lf 666609716973174796) (lf 11611234467) (lf 11611234467)) (lf 1843297) (lf 86870478995486) (lf 1008900880973856812))) (node (node (node (lf 1253509) (lf 112155958018100) (lf 1253509) (lf 1253509)) (node (lf 8389107741) (lf 5682272796012252938260) (lf 8389107741) (lf 8389107741)) (lf 15839396016) (lf 86867055984668)) (node (node (lf 86871553228934) (lf 918836584202731578) (lf 86871553228934) (lf 86871553228934)) (node (lf 100344827939109294114947140) (lf 6789122479731647971354) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3375413) (lf 981896874993221660)) (node (node (lf 88521357615255) (lf 1008926169741606996) (lf 88521357615255) (lf 88521357615255)) (node (lf 104576584825608357357961242) (lf 7674737348549831868472) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473779) (lf 981871586225602590)) (node (node (lf 130304007577741) (lf 7969714092754625363980) (lf 130304007577741) (lf 130304007577741)) (lf 123709823844560) (lf 95666437931054) (lf 981879282807259180))) (node (node (node (lf 13624270987) (lf 1008926169741606964) (lf 13624270987) (lf 13624270987)) (node (lf 466977) (lf 720657310548230164) (lf 466977) (lf 466977)) (lf 7852564533) (lf 94566053412892)) (node (node (lf 50029859676187) (lf 981886979388653626) (lf 50029859676187) (lf 50029859676187)) (node (lf 100949364644900102929465414) (lf 846761398649716762) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3522875) (lf 138546787287068)) (node (node (lf 123156108132504) (lf 8053899350) (lf 123156108132504) (lf 123156108132504)) (node (lf 51133398294557) (lf 8117459212916736180292) (lf 51133398294557) (lf 51133398294557)) (lf 95666437472284) (lf 918821193455861790)) (node (node (lf 3288719405) (lf 6936642382528994508814) (lf 3288719405) (lf 3288719405)) (lf 129757741613220) (lf 119855693643830) (lf 927837185984872494)))) (node (node (node (node (lf 1204359) (lf 1135002771931168814) (lf 1204359) (lf 1204359)) (node (lf 1515688) (lf 7231844330904412749838) (lf 1515688) (lf 1515688)) (lf 1941675) (lf 9060401236)) (node (node (lf 5436219409) (lf 927853678659469366) (lf 5436219409) (lf 5436219409)) (node (lf 5436416071) (lf 693636812295585814) (lf 5436416071) (lf 5436416071)) (lf 3416479) (lf 5771788316)) (node (node (lf 51129237069837) (lf 1008918473160163404) (lf 51129237069837) (lf 51129237069837)) (node (lf 6107603027) (lf 846764697184600096) (lf 6107603027) (lf 6107603027)) (lf 3277145) (lf 6862963501421172195358)) (node (node (lf 3825606697) (lf 972880880249536572) (lf 3825606697) (lf 3825606697)) (lf 138553297944780) (lf 9060679708) (lf 1026907584512950302))) (node (node (node (lf 319495) (lf 119852807667764) (lf 319495) (lf 319495)) (node (lf 4094124077) (lf 7969840194643703595022) (lf 4094124077) (lf 4094124077)) (lf 15906676909) (lf 8926462054)) (node (node (lf 46732801187861) (lf 123151745466422) (lf 46732801187861) (lf 46732801187861)) (node (lf 6107553867) (lf 7305757412386998288406) (lf 6107553867) (lf 6107553867)) (lf 3490079) (lf 138546787041308)) (node (node (lf 18144022454295) (lf 981897974504931406) (lf 18144022454295) (lf 18144022454295)) (node (lf 53332287348821) (lf 972868785286086694) (lf 53332287348821) (lf 53332287348821)) (lf 3506535) (lf 918821190502875166)) (node (node (lf 1417261) (lf 675616916227932172) (lf 1417261) (lf 1417261)) (lf 53332689952801) (lf 86870345056286) (lf 1008900880973873196))) (node (node (node (lf 1384593) (lf 113257751363636) (lf 1384593) (lf 1384593)) (node (lf 138551150198956) (lf 5903651739295679725588) (lf 138551150198956) (lf 138551150198956)) (lf 958515) (lf 1026907583170199580)) (node (node (lf 10268893333) (lf 9298077849736501100602) (lf 10268893333) (lf 10268893333)) (node (lf 121509793849541) (lf 7969714100451206758426) (lf 121509793849541) (lf 121509793849541)) (lf 3522869) (lf 1135019264605519900)) (node (node (lf 10805829775) (lf 123152148201556) (lf 10805829775) (lf 10805829775)) (node (lf 121510733373595) (lf 8117540271112959230008) (lf 121510733373595) (lf 121510733373595)) (lf 3375481) (lf 7527109338470707314718)) (node (node (lf 8707709974640019669132) (lf 6789194529629104635916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 827491) (lf 8925921332) (lf 981879284820557868))) (node (node (node (lf 918813498284261508) (lf 1026943867054456884) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 13624713411) (lf 7969822183543728963604) (lf 13624713411) (lf 13624713411)) (lf 8121032761) (lf 837765192095219740)) (node (node (lf 50031738707979) (lf 1135009369000951866) (lf 50031738707979) (lf 50031738707979)) (node (lf 114363102478478) (lf 6789140497428692369440) (lf 114363102478478) (lf 114363102478478)) (lf 3457357) (lf 8053768220)) (node (node (lf 11208532131) (lf 9298167939321234718810) (lf 11208532131) (lf 11208532131)) (node (lf 53332555767885) (lf 8117504250012521594950) (lf 53332555767885) (lf 53332555767885)) (lf 9060139036) (lf 9298086841542593069086)) (node (node (lf 11879686289) (lf 6493929531958414721038) (lf 11879686289) (lf 11879686289)) (lf 1908841) (lf 138547391594550) (lf 1135002771930923054)))) (node (node (node (node (lf 1597579) (lf 1135002771931185198) (lf 1597579) (lf 1597579)) (node (lf 1531963) (lf 8560009904213916385294) (lf 1531963) (lf 1531963)) (lf 8389501029) (lf 8926462036)) (node (node (lf 14026940559) (lf 1008918473160097846) (lf 14026940559) (lf 14026940559)) (node (lf 13490512069) (lf 7231844335302459260950) (lf 13490512069) (lf 13490512069)) (lf 3227913) (lf 8053489692)) (node (node (lf 51129505521685) (lf 112157031841868) (lf 51129505521685) (lf 51129505521685)) (node (lf 102762974726248130400632900) (lf 936836689732173856) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3473755) (lf 774706004171784222)) (node (node (lf 11879653541) (lf 6936615359831718608908) (lf 11879653541) (lf 11879653541)) (lf 53332690034719) (lf 86870344515614) (lf 1134993975838441502))) (node (node (node (lf 1368199) (lf 927843783054671924) (lf 1368199) (lf 1368199)) (node (lf 33539064504349) (lf 7674728318260832927758) (lf 33539064504349) (lf 33539064504349)) (lf 7449927759) (lf 138547525812344)) (node (node (lf 10201768068) (lf 119853613269046) (lf 10201768068) (lf 10201768068)) (node (lf 13758980235) (lf 8117450180428713984022) (lf 13758980235) (lf 13758980235)) (lf 3375405) (lf 102260353220636)) (node (node (lf 52229017165847) (lf 1008919574282502222) (lf 52229017165847) (lf 52229017165847)) (node (lf 103972048137830297584074776) (lf 828759094768107568) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3391851) (lf 86868264124446)) (node (node (lf 97318390292645) (lf 6936669403027247153164) (lf 97318390292645) (lf 97318390292645)) (lf 6510321697) (lf 94566926450732) (lf 9297996777246626889772))) (node (node (node (lf 1646761) (lf 123151745450036) (lf 1646761) (lf 1646761)) (node (lf 1433759) (lf 7969687075554907602964) (lf 1433759) (lf 1433759)) (lf 679987) (lf 783720896249823260)) (node (node (lf 10805780629) (lf 927843785873408058) (lf 10805780629) (lf 10805780629)) (node (lf 130306960629957) (lf 6936768489915630878746) (lf 130306960629957) (lf 130306960629957)) (lf 3473719) (lf 113257751363612)) (node (node (lf 720663361889681550) (lf 138546787582036) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14698496154) (lf 7969885255928744820796) (lf 14698496154) (lf 14698496154)) (lf 3219847) (lf 8043618172535514284062)) (node (node (lf 11142328842320922066958) (lf 7969822179145682452492) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1876069) (lf 125353251864628) (lf 1135001672419688492))) (node (node (node (lf 81604190059559036492267526) (lf 8053899316) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 55531042086981) (lf 846758100114833428) (lf 55531042086981) (lf 55531042086981)) (lf 1007707) (lf 95663283355676)) (node (node (lf 837756402512576650) (lf 9298140900131284402234) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12396644407632502259728) (lf 6936768493214165762080) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3457359) (lf 119853613269020)) (node (node (lf 55528894341157) (lf 123153356210272) (lf 55528894341157) (lf 55528894341157)) (node (lf 68725987057693) (lf 8117540284307098763344) (lf 68725987057693) (lf 68725987057693)) (lf 112159246352412) (lf 86868264386590)) (node (node (lf 3959873587) (lf 7969669057857863204878) (lf 3959873587) (lf 3959873587)) (lf 15638241449) (lf 102263507566650) (lf 8043618181331607306286))))) (node (node (node (node (node (lf 548875) (lf 918829989548884014) (lf 548875) (lf 548875)) (node (lf 1396146674501828630) (lf 6936669404126758780942) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 892971) (lf 112159112216652)) (node (node (lf 7600842263877932630150) (lf 102260353220662) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1630279) (lf 990873288190951444) (lf 1630279) (lf 1630279)) (lf 16980476124) (lf 95665565057052)) (node (node (lf 18143888236557) (lf 102262635282490) (lf 18143888236557) (lf 18143888236557)) (node (lf 14027448465) (lf 7674674284960909033504) (lf 14027448465) (lf 14027448465)) (lf 3424597) (lf 1135030259721961500)) (node (node (lf 56628540203047) (lf 828743701940862996) (lf 56628540203047) (lf 56628540203047)) (lf 123709890977997) (lf 9060401180) (lf 86869472362526))) (node (node (node (lf 172037) (lf 9298167915131978907694) (lf 172037) (lf 172037)) (node (lf 11585104749883086422042) (lf 792711606051405838) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 7315497005) (lf 9060679766)) (node (node (lf 14027071633) (lf 113257751363638) (lf 14027071633) (lf 14027071633)) (node (lf 15638012101) (lf 8560009908611962896406) (lf 15638012101) (lf 15638012101)) (lf 3277079) (lf 5637586972)) (node (node (lf 51129237020685) (lf 9298167931624653324364) (lf 51129237020685) (lf 51129237020685)) (node (lf 52232775720983) (lf 6789149506826970382372) (lf 52232775720983) (lf 52232775720983)) (lf 3391845) (lf 7527055295275178770462)) (node (node (lf 3959791659) (lf 6936642381429482881036) (lf 3959791659) (lf 3959791659)) (lf 52232909938719) (lf 927828393717252126) (lf 94563637559340))) (node (node (node (lf 1384583) (lf 102262634922036) (lf 1384583) (lf 1384583)) (node (lf 8389107765) (lf 972855591146553358) (lf 8389107765) (lf 8389107765)) (lf 15638077617) (lf 837756396002066460)) (node (node (lf 711652314142883974) (lf 8053899318) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14698504331) (lf 990874387702579222) (lf 14698504331) (lf 14698504331)) (lf 3440943) (lf 1135009369000722460)) (node (node (lf 52228882882575) (lf 6845808724) (lf 52228882882575) (lf 52228882882575)) (node (lf 123159866572952) (lf 846777891324133432) (lf 123159866572952) (lf 123159866572952)) (lf 3359091) (lf 927828389891850270)) (node (node (lf 103915728511141) (lf 6493974566855176880140) (lf 103915728511141) (lf 103915728511141)) (lf 123709890961569) (lf 95666437799982) (lf 981879282807242796))) (node (node (node (lf 13624254603) (lf 6845808692) (lf 13624254603) (lf 13624254603)) (node (lf 499761) (lf 6936696429023057936404) (lf 499761) (lf 499761)) (lf 8389566565) (lf 94563771711516)) (node (node (lf 14564139161) (lf 102261427175482) (lf 14564139161) (lf 14564139161)) (node (lf 44535523106831) (lf 7674692296060883664922) (lf 44535523106831) (lf 44535523106831)) (lf 3440955) (lf 125351037141020)) (node (node (lf 123705863954585) (lf 1026943867054456918) (lf 123705863954585) (lf 123705863954585)) (node (lf 53332555816989) (lf 972880879913992252) (lf 53332555816989) (lf 53332555816989)) (lf 3506557) (lf 8043699237328807100446)) (node (node (lf 11745452175) (lf 990868890144440332) (lf 11745452175) (lf 11745452175)) (lf 129757943210180) (lf 112159112134710) (lf 1008901980485484590)))) (node (node (node (node (lf 1204357) (lf 981880382318870574) (lf 1204357) (lf 1204357)) (node (lf 66524279136309) (lf 6493974567954688507918) (lf 66524279136309) (lf 66524279136309)) (lf 614443) (lf 113258624122958)) (node (node (lf 2214731791) (lf 102261426962486) (lf 2214731791) (lf 2214731791)) (node (lf 109964519030918) (lf 7305604289999667413014) (lf 109964519030918) (lf 109964519030918)) (lf 1024097) (lf 112155286732828)) (node (node (lf 33537051025429) (lf 927853681478058060) (lf 33537051025429) (lf 33537051025429)) (node (lf 15101206673) (lf 8560118000500578123808) (lf 15101206673) (lf 15101206673)) (lf 3424599) (lf 6420241643651337650206)) (node (node (lf 95668787273862) (lf 846777891659677752) (lf 95668787273862) (lf 95668787273862)) (lf 123160135155916) (lf 6845333509) (lf 9298140884738121613342))) (node (node (node (lf 1613957) (lf 113254932594740) (lf 1613957) (lf 1613957)) (node (lf 103366643761306) (lf 828740403070435342) (lf 103366643761306) (lf 103366643761306)) (lf 1941677) (lf 1135030260460388448)) (node (node (lf 10403111059) (lf 123151745450038) (lf 10403111059) (lf 10403111059)) (node (lf 1663051) (lf 7305739397988488773654) (lf 1663051) (lf 1663051)) (lf 3490077) (lf 125351036895260)) (node (node (lf 85837127663781805736280076) (lf 113255469711438) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12617996333166656897046) (lf 8560118003799113007142) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3359079) (lf 783713204634501150)) (node (node (lf 12550774955) (lf 5903633720499123699724) (lf 12550774955) (lf 12550774955)) (lf 6510338141) (lf 981871589245796382) (lf 94566053478444))) (node (node (node (lf 1384581) (lf 981896874993221684) (lf 1384581) (lf 1384581)) (node (lf 139100906021037) (lf 6936651393026784149524) (lf 139100906021037) (lf 139100906021037)) (lf 15570960560) (lf 86867190202396)) (node (node (lf 1677910037) (lf 918836584336949306) (lf 1677910037) (lf 1677910037)) (node (lf 100344827939109294114947084) (lf 6936696432321592819738) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3424565) (lf 1008918473160097820)) (node (node (lf 88521357615247) (lf 119853613269076) (lf 88521357615247) (lf 88521357615247)) (node (lf 104576584825608357357895706) (lf 7969885253729721565240) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3506547) (lf 1008893184392478750)) (node (node (lf 130304812884133) (lf 8117288045344570212364) (lf 130304812884133) (lf 130304812884133)) (lf 123709823844512) (lf 95666438078510) (lf 1008900880974135340))) (node (node (node (lf 13624369291) (lf 119853613269044) (lf 13624369291) (lf 13624369291)) (node (lf 401441) (lf 6789194534027151147028) (lf 401441) (lf 401441)) (lf 7852433461) (lf 1135001672419213340)) (node (node (lf 50031738724379) (lf 1008908577555529786) (lf 50031738724379) (lf 50031738724379)) (node (lf 100949364644899552838074382) (lf 7969876230037792391194) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3473729) (lf 119852807929884)) (node (node (lf 123156108132496) (lf 138546787434582) (lf 123156108132496) (lf 123156108132496)) (node (lf 68725718605901) (lf 891820484667686980) (lf 68725718605901) (lf 68725718605901)) (lf 95666571690012) (lf 9298077834343338311710)) (node (node (lf 97318524526737) (lf 666610816484802574) (lf 97318524526737) (lf 97318524526737)) (lf 13208364209916567371846) (lf 123154228576310) (lf 95663149203502)))) (node (node (node (node (lf 1597575) (lf 981880382318886958) (lf 1597575) (lf 1597575)) (node (lf 1515672) (lf 7969714093854136991758) (lf 1515672) (lf 1515672)) (lf 1663147) (lf 119855693643860)) (node (node (lf 9731956877) (lf 112155823800374) (lf 9731956877) (lf 9731956877)) (node (lf 5973286983) (lf 6493974572352735019030) (lf 5973286983) (lf 5973286983)) (lf 3514795) (lf 119852807651356)) (node (node (lf 51131384569883) (lf 1135019264605585484) (lf 51131384569883) (lf 51131384569883)) (node (lf 6107619411) (lf 891800693458386976) (lf 6107619411) (lf 6107619411)) (lf 3359067) (lf 7600833264370896437278)) (node (node (lf 11342766245) (lf 972880881860149308) (lf 11342766245) (lf 11342766245)) (lf 138553499295948) (lf 138547525812252) (lf 9298185920734395400222))) (node (node (node (lf 581639) (lf 123151745204276) (lf 581639) (lf 581639)) (node (lf 4094124061) (lf 8117414147233648443406) (lf 4094124061) (lf 4094124061)) (lf 16980484301) (lf 138547391594598)) (node (node (lf 83572884127876) (lf 8053768246) (lf 83572884127876) (lf 83572884127876)) (node (lf 13893214411) (lf 7969840199041750106134) (lf 13893214411) (lf 13893214411)) (lf 3522847) (lf 918836583665713180)) (node (node (lf 18144022454287) (lf 113257751429198) (lf 18144022454287) (lf 18144022454287)) (node (lf 66526426882133) (lf 6936804530807277813808) (lf 66526426882133) (lf 66526426882133)) (lf 3539303) (lf 86867056164894)) (node (node (lf 26941055082509) (lf 5903651734897633214476) (lf 26941055082509) (lf 26941055082509)) (lf 6510338081) (lf 86870479274014) (lf 94566053494828))) (node (node (node (lf 1646737) (lf 1135020364117164084) (lf 1646737) (lf 1646737)) (node (lf 16912982188) (lf 6125012668180596998164) (lf 16912982188) (lf 16912982188)) (lf 1007667) (lf 86868263944220)) (node (node (lf 10805780631) (lf 927843783457488954) (lf 10805780631) (lf 10805780631)) (node (lf 121509793849485) (lf 8117288053041151606810) (lf 121509793849485) (lf 121509793849485)) (lf 3359031) (lf 113255335444508)) (node (node (lf 10671579287) (lf 123153356161108) (lf 10671579287) (lf 10671579287)) (node (lf 14765744330) (lf 972878680890736696) (lf 14765744330) (lf 14765744330)) (lf 3408249) (lf 7600896314765679738910)) (node (node (lf 26941189316623) (lf 792710506539778060) (lf 26941189316623) (lf 26941189316623)) (lf 843875) (lf 102263507337268) (lf 1008900882584829996))) (node (node (node (lf 918828891447050372) (lf 123153356161076) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 13624729795) (lf 8117396136133673811988) (lf 13624729795) (lf 13624729795)) (lf 8120901689) (lf 918829986595848220)) (node (node (lf 120409073901723) (lf 8265123232001670463546) (lf 120409073901723) (lf 120409073901723)) (node (lf 114363102445710) (lf 7969741125347505913888) (lf 114363102445710) (lf 114363102445710)) (lf 3490125) (lf 138546787303452)) (node (node (lf 11476983971) (lf 119854821326938) (lf 11476983971) (lf 11476983971)) (node (lf 68725987057749) (lf 8117540278809540624454) (lf 68725987057749) (lf 68725987057749)) (lf 102263507337244) (lf 86867190644766)) (node (node (lf 797232803100295312) (lf 6789077437138304417806) (lf 797232803100295312) (lf 797232803100295312)) (lf 66527500755045) (lf 138547525812278) (lf 7600896323561772761134)))) (node (node (node (node (lf 1335443) (lf 8265123225404600696878) (lf 1335443) (lf 1335443)) (node (lf 11585104750433446281258) (lf 6789149494732342476814) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 7315693645) (lf 9060679764)) (node (node (lf 10805715085) (lf 112158239719478) (lf 10805715085) (lf 10805715085)) (node (lf 14027399367) (lf 7305631311597431685142) (lf 14027399367) (lf 14027399367)) (lf 3260681) (lf 138546787024924)) (node (node (lf 33537319477261) (lf 112158239801420) (lf 33537319477261) (lf 33537319477261)) (node (lf 102762974726248130400632852) (lf 8117540257918819696672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3490139) (lf 774706005379743774)) (node (node (lf 15637749925) (lf 5682263784414951669772) (lf 15637749925) (lf 15637749925)) (lf 53332690001999) (lf 86870478733342) (lf 783720901215895596))) (node (node (node (lf 1630343) (lf 102260353220660) (lf 1630343) (lf 1630343)) (node (lf 68723570860077) (lf 8117450176030667472910) (lf 68723570860077) (lf 68723570860077)) (lf 7449927727) (lf 774706000279355420)) (node (node (lf 1237015) (lf 119854821228598) (lf 1237015) (lf 1237015)) (node (lf 13893198019) (lf 8117459187627968741398) (lf 13893198019) (lf 13893198019)) (lf 3391789) (lf 981886979388424220)) (node (node (lf 52229017165839) (lf 113257751560270) (lf 52229017165839) (lf 52229017165839)) (node (lf 15034163400) (lf 8560118009296671146032) (lf 15034163400) (lf 15034163400)) (lf 3457387) (lf 86869472083998)) (node (node (lf 103915728511147) (lf 7969687071156861091852) (lf 103915728511147) (lf 103915728511147)) (lf 6510288977) (lf 1135001673023848492) (lf 918828887621337132))) (node (node (node (lf 7379454317793767374980) (lf 8053751860) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12483674270) (lf 8117261028144852451348) (lf 12483674270) (lf 12483674270)) (lf 13651140117477859147826) (lf 94561490010140)) (node (node (lf 12416393365) (lf 9298086856935755857978) (lf 12416393365) (lf 12416393365)) (node (lf 130306960629901) (lf 6936804518712649908250) (lf 130306960629901) (lf 130306960629901)) (lf 3506487) (lf 1135020364117164060)) (node (node (lf 2214846493) (lf 1008926169741606998) (lf 2214846493) (lf 2214846493)) (node (lf 1810525) (lf 8117459208518689669180) (lf 1810525) (lf 1810525)) (lf 3375485) (lf 837756400163045406)) (node (node (lf 11879702699) (lf 7969840193544191967244) (lf 11879702699) (lf 11879702699)) (lf 57731139018789) (lf 8926462004) (lf 1135001672419835948))) (node (node (node (lf 81605370651179753903570950) (lf 138546787434548) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 125907840311491) (lf 7969876226739257507860) (lf 125907840311491) (lf 125907840311491)) (lf 1007675) (lf 981880382318559260)) (node (node (lf 981871590588432522) (lf 8412724206189379584058) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 123709085573325) (lf 7969786161343779700768) (lf 123709085573325) (lf 123709085573325)) (lf 3490127) (lf 119854821228572)) (node (node (lf 125905692565667) (lf 1135030259722010720) (lf 125905692565667) (lf 125905692565667)) (node (lf 68725718556749) (lf 972891875030270032) (lf 68725718556749) (lf 68725718556749)) (lf 113258757996572) (lf 86869472346142)) (node (node (lf 93091568025198314593337380) (lf 8117243010447808053262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 128108407095464) (lf 1026922978548154426) (lf 8412553062806469427246))))) (node (node (node (node (node (lf 286739) (lf 9298077843139431333934) (lf 286739) (lf 286739)) (node (lf 1396146674501730326) (lf 7231817309306648477710) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 909355) (lf 112159112495180)) (node (node (lf 7600842271574581174406) (lf 981886979388424246) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 56630687948871) (lf 5903651740395191353366) (lf 56630687948871) (lf 56630687948871)) (lf 16980476092) (lf 1135002771930857500)) (node (node (lf 33537319477275) (lf 1135009369001082938) (lf 33537319477275) (lf 33537319477275)) (node (lf 14027432137) (lf 7969822190140798730272) (lf 14027432137) (lf 14027432137)) (lf 3490133) (lf 8053899292)) (node (node (lf 88858040197222780681601030) (lf 846758100450377748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139103322218715) (lf 119855827861532) (lf 1134993975838162974))) (node (node (node (lf 1155205) (lf 95665565515822) (lf 1155205) (lf 1155205)) (node (lf 12685107371) (lf 6936804512115580141582) (lf 12685107371) (lf 12685107371)) (lf 1941733) (lf 138547525812310)) (node (node (lf 1543675923) (lf 1135020364117164086) (lf 1543675923) (lf 1543675923)) (node (lf 14564335817) (lf 747680007824130070) (lf 14564335817) (lf 14564335817)) (lf 3375389) (lf 5771804700)) (node (node (lf 51131384569877) (lf 112158239932492) (lf 51131384569877) (lf 51131384569877)) (node (lf 48934106488855) (lf 6789194542823244169252) (lf 48934106488855) (lf 48934106488855)) (lf 3424613) (lf 7600842271570151194654)) (node (node (lf 3959808043) (lf 7969660049559096819724) (lf 3959808043) (lf 3959808043)) (lf 52232909873183) (lf 86870344761374) (lf 94563771777068))) (node (node (node (lf 1646727) (lf 1135009369000722484) (lf 1646727) (lf 1646727)) (node (lf 4094009373) (lf 990869989656068110) (lf 4094009373) (lf 4094009373)) (lf 15839592656) (lf 918821190502694940)) (node (node (lf 83573018345606) (lf 138546787434550) (lf 83573018345606) (lf 83573018345606)) (node (lf 8043708269824413548682) (lf 1044917583902130198) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3457327) (lf 112155823800348)) (node (node (lf 10551960966121102983190) (lf 8053768276) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 1794139) (lf 7969876246530466807864) (lf 1794139) (lf 1794139)) (lf 3391859) (lf 86867056181278)) (node (node (lf 103915728511117) (lf 6789122472035066576908) (lf 103915728511117) (lf 103915728511117)) (lf 123709890896033) (lf 981880385204600878) (lf 1008900880974118956))) (node (node (node (lf 10403045515) (lf 8053768244) (lf 10403045515) (lf 10403045515)) (node (lf 499745) (lf 7969714097152671875092) (lf 499745) (lf 499745)) (lf 8389566549) (lf 981879282806915100)) (node (node (lf 1269787) (lf 102262635135034) (lf 1269787) (lf 1269787)) (node (lf 52232238784527) (lf 7969840201240773361690) (lf 52232238784527) (lf 52232238784527)) (lf 3473723) (lf 6845792284)) (node (node (lf 123705863954577) (lf 123153356161110) (lf 123705863954577) (lf 123705863954577)) (node (lf 51133398294605) (lf 990895278423507004) (lf 51133398294605) (lf 51133398294605)) (lf 3383707) (lf 8265060166213724373022)) (node (node (lf 792729753094504590) (lf 5682263785514463297550) (lf 792729753094504590) (lf 792729753094504590)) (lf 129757943210148) (lf 8926167094) (lf 95665565106222)))) (node (node (node (node (lf 1335429) (lf 1008901980485746734) (lf 1335429) (lf 1335429)) (node (lf 8120639543) (lf 6789122473134578204686) (lf 8120639543) (lf 8120639543)) (lf 109412288176133264657432618) (lf 1135020364855738446)) (node (node (lf 3288473615) (lf 102262634922038) (lf 3288473615) (lf 3288473615)) (node (lf 113263121064070) (lf 7969687076654419230742) (lf 113263121064070) (lf 113263121064070)) (lf 991329) (lf 113254932578332)) (node (node (lf 51129237069845) (lf 112155958083660) (lf 51129237069845) (lf 51129237069845)) (node (lf 8265082710607389065360) (lf 7969840204539308245024) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3473751) (lf 774706000816341022)) (node (node (lf 95668720124038) (lf 972878681226281016) (lf 95668720124038) (lf 95668720124038)) (lf 138553499295962) (lf 6845333511) (lf 1008893186003435550))) (node (node (node (lf 122887) (lf 5637586996) (lf 122887) (lf 122887)) (node (lf 1548349) (lf 7305757407988951777294) (lf 1548349) (lf 1548349)) (lf 16980484325) (lf 125353252028516)) (node (node (lf 84672462880915) (lf 8053751862) (lf 84672462880915) (lf 84672462880915)) (node (lf 5302231115) (lf 7969822184643240591382) (lf 5302231115) (lf 5302231115)) (lf 3522845) (lf 6845546524)) (node (node (lf 85837127663781805736230924) (lf 981897974504915022) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12617996332616565440534) (lf 7305757421183091310630) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3408231) (lf 9297942726354516951070)) (node (node (lf 12550791339) (lf 6936651388628737638412) (lf 12550791339) (lf 12550791339)) (lf 6510338137) (lf 1008893187010068510) (lf 94563637575724))) (node (node (node (lf 1646725) (lf 1008918473160097844) (lf 1646725) (lf 1646725)) (node (lf 12685099180) (lf 7305586274501646270484) (lf 12685099180) (lf 12685099180)) (lf 958563) (lf 981871586225405980)) (node (node (lf 3825410071) (lf 8265060181606887161914) (lf 3825410071) (lf 3825410071)) (node (lf 100344827939107644646129676) (lf 7231844337501482516506) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3473717) (lf 112157031759900)) (node (node (lf 10805829787) (lf 119854821228628) (lf 10805829787) (lf 10805829787)) (node (lf 104576584816600607743361050) (lf 891813887597920312) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3539315) (lf 86869472100382)) (node (node (lf 130304812884109) (lf 720652912501719052) (lf 130304812884109) (lf 130304812884109)) (lf 123709823778976) (lf 1135002772535476270) (lf 94566053756972))) (node (node (node (lf 42334217805837) (lf 119854821228596) (lf 42334217805837) (lf 42334217805837)) (node (lf 1441184869865881632) (lf 792714904586289172) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 8121131113) (lf 95661001654300)) (node (node (lf 50031738740763) (lf 102261427191866) (lf 50031738740763) (lf 50031738740763)) (node (lf 114912858300559) (lf 8117540254620284813338) (lf 114912858300559) (lf 114912858300559)) (lf 3547567) (lf 123151745466396)) (node (node (lf 1008894837821472912) (lf 138546787582038) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 51133398229021) (lf 936856480941473860) (lf 51133398229021) (lf 51133398229021)) (lf 8925904924) (lf 927828391502659614)) (node (node (lf 11879702701) (lf 5682272792713718054926) (lf 11879702701) (lf 11879702701)) (lf 13208364209916567371814) (lf 125353251864630) (lf 981880382318624814)))) (node (node (node (node (lf 1204363) (lf 1008901980485763118) (lf 1204363) (lf 1204363)) (node (lf 12416516248) (lf 8117288046444081840142) (lf 12416516248) (lf 12416516248)) (lf 15839346858) (lf 125353251864660)) (node (node (lf 10805715087) (lf 112155958018102) (lf 10805715087) (lf 10805715087)) (node (lf 7047028807) (lf 6789122477532624715798) (lf 7047028807) (lf 7047028807)) (lf 3547567) (lf 123151745187868)) (node (node (lf 18143888187405) (lf 981896874993303628) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933972254741) (lf 7969930276531855818784) (lf 48933972254741) (lf 48933972254741)) (lf 3391835) (lf 774706002963824670)) (node (node (lf 11879653543) (lf 5903597691702104670220) (lf 11879653543) (lf 11879653543)) (lf 53332690034775) (lf 774706006386376734) (lf 86869472493598))) (node (node (node (lf 1171591) (lf 8053506100) (lf 1171591) (lf 1171591)) (node (lf 8389107771) (lf 846754801579950094) (lf 8389107771) (lf 8389107771)) (lf 16980484269) (lf 138547525812326)) (node (node (lf 83572884127876) (lf 138546787303478) (lf 83572884127876) (lf 83572884127876)) (node (lf 13758980291) (lf 8117414151631694954518) (lf 13758980291) (lf 13758980291)) (lf 3227943) (lf 927843783054671900)) (node (node (lf 52229017165851) (lf 1135020364117229646) (lf 52229017165851) (lf 52229017165851)) (node (lf 66526963769431) (lf 7231952435987167510576) (lf 66526963769431) (lf 66526963769431)) (lf 3211625) (lf 981871586225586206)) (node (node (lf 90673421238059478307651620) (lf 6125012663782550487052) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6510321753) (lf 1134993976576671774) (lf 8264979109117012951084))) (node (node (node (lf 1384601) (lf 5772050484) (lf 1384601) (lf 1384601)) (node (lf 1532079) (lf 6789095454835348815892) (lf 1532079) (lf 1532079)) (lf 811091) (lf 86869471903772)) (node (node (lf 12416393367) (lf 927843783591706682) (lf 12416393367) (lf 12416393367)) (node (lf 121510062301381) (lf 720660609083113498) (lf 121510062301381) (lf 121510062301381)) (lf 3408183) (lf 981897974504865820)) (node (node (lf 10671579279) (lf 1135030259721961556) (lf 10671579279) (lf 10671579279)) (node (lf 14765744282) (lf 990893079400251448) (lf 14765744282) (lf 14765744282)) (lf 3424633) (lf 837756397747126302)) (node (node (lf 11142328842871013457958) (lf 6936804511016068513804) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 811075) (lf 112159112134708) (lf 9298167914032467279916))) (node (node (node (lf 918828891648401540) (lf 1135030259721961524) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1613893) (lf 7969840197942238478356) (lf 1613893) (lf 1613893)) (lf 13872496542763149099064) (lf 927837185984806940)) (node (node (lf 120409073868947) (lf 981886980193992762) (lf 120409073868947) (lf 120409073868947)) (node (lf 1712209) (lf 747685505382268960) (lf 1712209) (lf 1712209)) (lf 3408207) (lf 1008926169741606940)) (node (node (lf 93469629776035) (lf 1135026961187127386) (lf 93469629776035) (lf 93469629776035)) (node (lf 53332555767837) (lf 972886377472131142) (lf 53332555767837) (lf 53332555767837)) (lf 102263641554972) (lf 981871586225848350)) (node (node (lf 3691421747) (lf 6936651389728249266190) (lf 3691421747) (lf 3691421747)) (lf 13282128667113555558440) (lf 102263507550266) (lf 837765193840148526)))) (node (node (node (node (lf 1597587) (lf 981880384332185646) (lf 1597587) (lf 1597587)) (node (lf 11585104750433446281242) (lf 6936723447322287325198) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 7315693613) (lf 119855693643862)) (node (node (lf 11879456909) (lf 113255335444534) (lf 11879456909) (lf 11879456909)) (node (lf 14564270279) (lf 7969714098252183502870) (lf 14564270279) (lf 14564270279)) (lf 3244303) (lf 102258474139676)) (node (node (lf 51129505521677) (lf 1135019264605601868) (lf 51129505521677) (lf 51129505521677)) (node (lf 102762974726246480931749908) (lf 972865486751203360) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3539291) (lf 9297933719155262193694)) (node (node (lf 15637815465) (lf 5903624713299868942348) (lf 15637815465) (lf 15637815465)) (lf 53332690001951) (lf 837756401035460638) (lf 9297942734051098345516))) (node (node (node (lf 79791760605869320014184452) (lf 981886979388424244) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 68723570860061) (lf 882783598598979598) (lf 68723570860061) (lf 68723570860061)) (lf 7449731119) (lf 783713199668314140)) (node (node (lf 47832447049751) (lf 123153356161078) (lf 47832447049751) (lf 47832447049751)) (node (lf 14698537163) (lf 891795195900248086) (lf 14698537163) (lf 14698537163)) (lf 3440941) (lf 1008908577555300380)) (node (node (lf 17044242358287) (lf 1135020364117508174) (lf 17044242358287) (lf 17044242358287)) (node (lf 15034163352) (lf 7305757431078695960632) (lf 15034163352) (lf 15034163352)) (lf 3539307) (lf 1134993975837884446)) (node (node (lf 97318390292621) (lf 8117261023746805940236) (lf 97318390292621) (lf 97318390292621)) (lf 6510288929) (lf 1135001673158066220) (lf 918828887755554860))) (node (node (node (lf 9597722763) (lf 138546787287092) (lf 9597722763) (lf 9597722763)) (node (lf 4094107697) (lf 693635712783958036) (lf 4094107697) (lf 4094107697)) (lf 8121131109) (lf 94561624227868)) (node (node (lf 14563877013) (lf 102260353433658) (lf 14563877013) (lf 14563877013)) (node (lf 8707800064226900869260) (lf 7969822186842263846938) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3522871) (lf 5772050460)) (node (node (lf 53328528793629) (lf 119853613269078) (lf 53328528793629) (lf 53328528793629)) (node (lf 53332555817045) (lf 891816086621175868) (lf 53332555817045) (lf 53332555817045)) (lf 3391869) (lf 9297996769550045495326)) (node (node (lf 97318524510351) (lf 8117414146134136815628) (lf 97318524510351) (lf 97318524510351)) (lf 107598678076773038304280644) (lf 9060679732) (lf 95661135921198))) (node (node (node (lf 113811198713999) (lf 138546787582004) (lf 113811198713999) (lf 113811198713999)) (node (lf 918844288368394372) (lf 8117450179329202356244) (lf 918844288368394372) (lf 918844288368394372)) (lf 2072701) (lf 1008901980485435420)) (node (node (lf 981886983952621714) (lf 1008908577958264890) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14027448525) (lf 792721501656055840) (lf 14027448525) (lf 14027448525)) (lf 3244369) (lf 1135026961187029020)) (node (node (lf 774711505958748292) (lf 1135032458745413732) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 51132995575837) (lf 990906273539784784) (lf 51132995575837) (lf 51132995575837)) (lf 8926167068) (lf 1134993975838146590)) (node (node (lf 93091568025198314593337364) (lf 675618015739559950) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 893027) (lf 102263507845178) (lf 837765196256067630))))))
set_option maxRecDepth 524288 in
private def p16425 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf4c1ef40318062030a060c031018101ee017807a80fb00bc03e41878066061a144c03505110fbe1ea83ee897b158425e45038ac2140a290c5610a4912462b3849089e3159c29644d58ace135225cc541097112862a084a089df150427844b78aa212da251c5510945137e27784de89a713bc26944b589de12d2257c4ef095d144629085108a0f148428344f58a4213d2259c521096512b629084ac8a7b150c29e454b8ab2155a266c559099914162ac85048013156c004445d8a9e11722a2c54d08b914fe2a5845c8923151422e440f8a7e103a004c4910011089623e8224843f11f410f422388fa088a241c47909050d4623d8350869311ec1a4434b88f60d2a1a7c47b069d0f861e983e087c70f4c1f14305885a0c12605c2ff15052fce2158bf285c310ac1704071813e01c219fc039067d02d601480b4974f00a45d34189807606220c5c03b0315063e01d818e851b00f41464291807a0a42145c03d05150a3e01e828e831b00ec0c64075804e01d2039c02700e502e601480b8810b00dc0424089806e02225cbc029172d031e01c80c6819700e406540c980720322043c037010d020601b8080810700dc0414077804e01da05bc029016d031601c80c482ff00ac0bf427f805a09fa140c02d05010a0e016828285df00dc1774527885a149a149c093052600fa604c08100d2301e0358416980b3014580826915f53016135826d1669300600f8017058d0bbe04d82ef1801300e0d4809b0142079c0b981d0980301ac0414bff806e00ec0f341b7883e05ec0db430583e60c125fec26904da2c2a5fbc15307a1245607181708da72fdc369891506d624825fdc103022e26fa541c2b505e52a0654189ed05ca2a02509ca13153604fc5674bf98022004c07e4bf797ee0dfc1b7895097ef1bac1b386fe97eb2fd40ae81610e092fd63c881630cb12fce17f844a860b0c142254bef87aa10f45f74bf187e611225f7c18507dd136605f84e50ab213641024b8987e607a422444cf899e13062a184c085c3009c016830905c12b261598b8885f707dc10583d3087a061417d820307e6137c1f784ef0a6929860d38bba842b069c10a49c39592270c0858a6097db06f420b4beb8602112a27dc54309f52fa65f389c902162b325f3c103022e26ea4f4ca5313d2050c5354be583f207f25f1c53117312f860d282331775149e013802b03de06a40e844bf8a4e156425f4b9983ee082c1014b2d898e139a594cb9908b92c9618084468a53012402681f485f700ac0168b25165a0f7459441018a8614a201fc2fb020200fa5efc4e10a35151e2b0854708b92f760fc81fb10712f6e2ac84d88a9315642a4845c97b3038c051805c89ff140418e449b9716135a080c49b0aa213fa07fc101002e03fa5ebc22106a213ae27584ef0a3d14362ac850c8833106407a884489fb148427e4419883210a443f4ba188fa03b41b78ba08f5b13bc2754419883210b43d6453189b613862a18530883311f411e84e10ace157420c842b084e214443c846509060df442e4bb783d60762270c4e1034a08f423e8bb7106d2f565c9855c843b11f410e4bbb88fa2eda5cfc47d01de05b410f840d173d2cae18a839706910d3623e80ef07360d3257bc3d517752a9e05f820887db0a1c1f6449d893a00fa2efc315065903d607a825704b21cf443387e70bbe21ec41b8213017e06145ea8b2b154e09ac06480d515ed2f560cb818f003a032c554826915612f4e215844697a310a4242453d8a7a103a5e7c42d179b0afc20b414982ba02fc03c81488abf10541ad44938926157a5e5c38706ad14562b385148a77123443a433f815a032a19ec33d00b20cfa29cc19f03e903e61d2886681ef1054115835a81eb03d407b853b10dd03de07b886681eb219c07a886f01ef0e9429c40f590ce0d6c1aa80f501f203dc39e869b073e0ea443a8853070e21fc39e88670bbe095c1148837019602fc0ae824b15320f1c179809701012f2618082f4978f0b0415e802287e30f541f84bc5856a2f0229dc2bf10a6096439e83a910cd14e612c873c8933126429c840e8a3b103c0eb853b0ac2130a28bc483081e15742b38538892b125428e42bb8ac2145a15bc2bb056e008a5e1c01f01f913ce2a184f2978310e45d74bbf86260d9c1a444c988662eba24bc4970991097e12f8202977b069c0eb4bbb850e0fc25dcc5310a86143a5dbc1fb04392ed6188832a9767039410c4bb18a2a159c2ae44c78a86131a24ec5410939071e051817080e3009c0e38070817700a405d4baf835a105a05ac0ab01ba02d25d6c2b9082d2eae0708168975300f4150805c974f02ac05a4ba5845203ea22ac02700e1065622c8455081e0fbc29d85610a5d05ce0ca803b02e6062a5d1c1e1032f00ec0cb818c89c7138c2b084b088a311e4201834d043e145422984990aba120a201c47909c213a424c84950aba14741a5834d08a2100c2414ba184462e7e22d834e973b10bc2434b9b87fe120c2ae849909c2151410e840b08b90ffe1ff840508ba08745ccc5490ab213925cbc0a901712e56188833306552e4e2b384e0972303bc1124b8f817e051a5c6c2bf06a92e2e2b084e2842b07e410e4213842a015c1094b8988f60c4c1b4834882db11ec0778220825b091c037812c82d705ac028816c970f0e74157828705d52e160d381a50f39) (q (ReplayFast.packedGroup 6 0x308211cc1f90472324227ec3a709f905261d481488acf0c4c2b3453388d214ca5accb5917050fb621d83ec80bf017c6524ccf81b62e9a666c139027628b2664c11714e10a16231828492af33244ab4ccb862a155a664c48b12a9331e2a384d7040532ee0508076810b08c465d4069813202140348c06893b027c24e4cc58132145a661c0a502e10b6605082d918f933060f2841684e709cc13f4cbf86c61bdc37083750dfd32f615a842b082d32ee0fc8ca3122a07fa65cc42105620db4165420983f6082424d821c996f10ac15a8c0b03bf077c65ac0990a9d0a7614e828a9967036c0b44c8580aa32120bec17d02ed32c604b8be6893b018422a4363893a0d7c1b283630dd5252e37b894b070225ca489c9130dc60df4366491387060e044894b77948a2df41728b768a27053c1ac449d893a1c141b486e2893b0dc41b5895681af035c062433b893a144c19d4caf884e0f9a656c05700a605c2655c05700a605a2628c2a105190a6e04e807284e309c414d827e8297052c6284ca9884e112204ac05f012a01ca031c06300ca105a653c1570a2d07ce21681f2994b025422a4ca384620852650c42716491b4e3698ca119460e041be86ca994732843708383122132861b8836906da1b1a0efc1df082d01a603481df010914b6296899d020e2692290c5210a5d327e008804100e500c62528030859b13cc1664c9d80a6014410c4c9380b2016c10c4c8181aa05440b44c6f81b602ea5f2c21f025612b42744be3815602e25ebc20f106924565c984ca8d07005c0394681844619ee206834e8cf3107413d8bd683e707cc225457197de06145f1456d8ade15c402e456b8ad615b402e40dd81ba02ea33bc1ef089119ce28f87ad043d19c615f82f2833b0fac0ce83e48cb7025c28b463f8886105a2aec2b9070a0d622a9c31506a10cae342848b091e0caa27ac27b09e914ae2158309088d0fb61ea83ec8a13320402a891489e3035c06444d389e215720cdc19b03e90cae33f80c30d0d0a161088be4818710a40618485070e19f4243822f06ba0cac33983f30d0a324c337821103f214ac34083e507ce0a140bc850909a607f2295c3f50d050cae1f98679062611ec2148487045e324c62a865b0cde19c41958b6107aa1a0a195c17902f60f9c34042858cf20c4c3428c9304ee3272061c67b17f619d42148485070e19f4158835d0cf20c4c342848701861a0429583490a32143464983350ace0cac13b828507d60f940ce8683050e19dc1808beb05ea0714637452b862611ec64986830cf619c41ea83a5066a18fc12c8673041e07ec2a9847681870c4c649841d04f6030c295850706360cd433d4c9d88e20c6a24cc4990975326e29e853e8607059c1814b6196c232660fb8c2889eb030c16584f50a55325e1528282992b07dc2484c938cf211b43374c91834a0872647c0a502dd320e02f809508aa01cc63d8081056a320a646c2dd05aa105a645c441082d322621383fc990f0f0c2254c8580a20d0a003c0c1000e061a641c439188d3206071834298ff138429f4c7d80c201ca63dc05f012a020a63cc2bf06b52d860fb820b03f91ede3db824912050ece1998b6516c20ecc58745538922154a63bc1fb0aa131d604c81e30a9d31ce63987dd046e1ee2639c249046624221efc29b07bd1986118824104861982638c1e318df02640fa4c6d81be02ea635c06f025d31a603c899698cf0ccc05983110639319604e807698c703540644c6189aa132a62fc46d18bb082c0fb8c5b816607fa61ec467187930ee1888c3a87c710741f14c5983f208c410f42cf85620b3a62bc0bf189d315621b824d090d314e130820498a302b40624c4f841607dc102446b886e121a1f0c17b08d60f82626c1f70a91312e2068224989310142414c478352105a622c31306950f8e13d83e298872f1c20b445d89be1172620c409069130fe281850a987b10842414c3b817e0cd41964c39817e0a1c1974c37830a075a61ac18517de14c6298820298670f542a442db85b6105a0ecc079087e0762618c0bf0bbd30be0fd821e985b100c10f40d981b20322615c4b50a3d30a6269845c984f0fcc1f34c258456105a070c0e1042d308e1938b78984303a410f4c1f845203fa60ecac3027229120e6c1cd082d10ce21983ea983708cc0d28220983301a40444c1780c611525c8c2b91721040608080c297f70e2c5fd4c15885e1212609c4f10aa514ce13d85668a2f019c0404511855e145a181c30307a113f615983150a5e14cc15d84fd0a220d44176813f065d30461958c0f8a1a1462606c0eb15a52b46568832715a515861fa841d0ac12d6623a847116b12e0e5c18b548acf0d9c2b3829298130aec1494bb19762120a601c42f07c92fee21a848497cf019c041452586c20ac42924bd781860c6c283852a8a8710d41c4848485f30be42a14bbf8136021a5c1c47317052e8618a836d17370ac41a44b91870a0d5228bc479034e08fc28b4b8786262cae15983488acf0c6c28285188ac309ec061455b8836120a27cc4f90a1a0caa2acc099010d0f7e138828c85270ac41ef4035806a0a4a2abc47d17ad154623c8b9a8a9f00dc60441ed83da300a200c2b117410ffe20083fe8a9b11f45c8454388762e1a2a0c11b17f514b608c8be6842b11f410a452588f62caa1efc47b177d088623e82208187) (ReplayFast.packedGroup 6 0x26444c7854716c21554214817902f611dc6138700897332ec675844a85070cd4557426f834607ac61b40d38506034c0ec833d097209640b584c504262f5c6028b4119d60cd413786ee89730cf433487cd06220cd44ca89930971131619e81d9113624643668767041e0cd4262454b922624941bf87048507350c34b82410cd109be19e806f13ba272419a815d0f05034e0ec80d3173a09bc467888911fa083c214827b05060cf4476833504262d1a137cb9d067a1e241098bd704de0cd45a040d3891611842a589030fae0cf44b48311066a264c69288c08153034c05444ed83b21184427889b1a7e1b32151c2a309161bdc12c84ec8a3b0f5421e81850a391f9621484868def1bdc151c429090a07641c64283992e0a0c15184468def122c46089731206088437b47b7849608d4481454b8a961eda39cc25b10491bde35587050d7e1ce437b474d85763102110c23508c20c4c07682208e73118463b46d988fa2e2c6994681846e08c443b4651996e2fca2a5c23704661f5a263c33514e508861b58d1683b307642a1822103b20cf42458877120625a4382821104860cd41098b4119a60952262c131017e05740b58a9f09e22c1a110c1d90a8611f40ec833d09161184382896906220cd4110879104b623044be8825041e07ec67a4221846a086c215813102d62fd40748b0f04a62eb40d081bd0442112457e84e507e609a42a5847683b30764262821317ae131c23d8313067a19446a68335131e096469e4651867a2f5c10984610f061ce4328874d066a090c62e898f1931131e5eb821308c21bdc43588b9067a25741218c5d06220cd4265898f13223252262c46108fa131418984c7067a084c5eb86d9066a263c12d87890d0207ec2a484e51776069c33f80ed0fc91a0641a86810d551e261188d508db31bbc3408862898f1ce43408650898b1e2412d881c84df218c4b28cd10f990766245842b026209bc26384ed176e084c5eb8c0d03b22fcc36c84c5045632f236cc33d026203ac62a86ef0d56344419a80bf01922aba0eccbb7090e08a426280eb03b21b62606c26f098e095c5dbc13102d60cf447686bf01fe0cd40ae8c0c89db05ac19e8bf512d20cd46a444c7826205ac19e86f712ba057419a821317ae2c1a137c131043603fc13780ef098b04c40b5833d04262f5c56f8d4b159509be10d813101fe05ac19e86f712ba0574074833515a507665eb80eb18aa0cac34b86ab0cd207dc120843f00f2068c0f58bb703b213142638bdb09da0814099826e9aa308d434b4d23922a2e0a40ec46110d6207405986f68fcb348c62c87e4903b207443582110109353e3c18d4d84b223b26a5c15d066a1bba6a4c38f12e60d8c58e4d339a66151a63bc31306d231da6a3c2ff056a0b7a6a2c0ef16451a0611a836b01da0c4c23081f90d02346a6a1c24704861eaa68bc47d03f6345c6174d41824626d269fc1f71852317225cc4610f6612e43d54d3d88c2210444486bf097332540fb8243099612e20b7c0e302dd2e1e1af8b86988f10dc6234d138626344a69dc02d00560faa5ebc21117ad2e1e1cc8b868a670c4c2994d39858a01d218ec311063931de11b8c769a6f068c0f581b89a6307ec2338d309a6b0c446194d338816116410e4d3186221542697c15d171d34b608589cc8a7b0abc29e4d2b827e291a288c421087e144225cc20b18b512960768aa4869f2e4c28a831301da0d3a0c3c18709721292552c313154904ae0ae80eb02551a0e028868286b30afc1ac4d2981de2c8c693c4eb18b1349623e81fb16522f82691c1a70441348627083ec9a37084468d4d1f846a069c16745458636141c2a242cf81da346413ec4eb044106761b382ce8043008413e819c9a3b0aec5c5834f869e103411046818d02132a68dc1f918b50a1611882849a3303b459146818a2a2e4c3404ae182062b8268bccf31a2b13941a784090a91344e6798b22863b0cd418e4cf388fa146428f85490f5a102c1124b2386ce33ca27ec28709fa0fb2552c2b3069d286e5918a1b028a2a920e9c411082a074a67ec2b519f9330615a8cc119f9007e00d801f01f52eb62158bac837301bc21281b89a23015c02881f49a0329e44ef8117162107660ec8d010576130a687c4250a79343654f81451429342e5088a99028a2c4a06bc0ad01ad2a860918125162100d61718034942f285c5508145164109861308d099a0e2ae409e89f69a0f04ec09c8a36999b27d45858a97028a283a4facccd156204f44fa4997939e265c0a289ac9a0b04345654d03830a21f2680c313074e33fe159835093e704f44f94ad995b22be2671cce310fe082c4644ce3841e338a67ec2fd05e533ee5d5805301c133e6123871e8abf157c1164ad995b204dc59d4cf789ae081267ac3d5030a331a679c31319e30ac41a74cef80c601ca676c119023a268a675c09f00ed05fe0ce817f04fd2f0e00d8bc299d30154673c05902d133960518168969b2d545578329169905fe0ce805b054a05fc1f34ce3842220e20cec3eb033a05fa670c4e107e11006158840f0a7a1eb428d840099bf018403a4cdd885a112a66dc1a703f6061466cc20303ae335e26384da815302a40624cd585860d52669c2b917813346118817b047224541424ca587ea2fba648c1a9085a105a07ec42d057e2eba00cc019003a03f25c1c1f90476))) (q (q (ReplayFast.packedGroup 6 0x7dc18e83d90a01117621483f6883f102c47f80f107ed102e247890487ef0fdc48343ff86e20f5a1fbc48b12090f8e17982bd18a10bb627d82ec800f128c25b800687c30c041e843d988f60c4c1ec849118de02ec05c8be31312262c0288017020a01cc4c143d9862611ec05983d9130a30a21ecc24318b50f5e18a83a3165507460d481ef03a2079a18dc42b113509e62798cb88443091c69b420d822e2a82010c4310041080e23483e283ff10ac6a34195883e0f82004c48b001104063ca8799095a1cba004c877001203c4276846103f611f41078101046a06541bf81ff04b6080c1ea820d08ba0764059873e841b21a441a8786840707ec3cc896d09b220720ffc461001203c4107810109da08d40ca837f03f611f410d8251042607fc4c684e514c21fa4334881a832b24a448f83d501e61174403825b0ed904060fd847d0e121bd41ea831108ba331c32c818504b61a1a079c1fb0bbe2982078c387090a10441aa4009891603c400486ee81e30024078842901e60c4410781010f0220d4430410184b6257c40a843d0d9903ce078823508c207ec23e80f3041a132c5c9849108162eea079c00901e6218439b80f1046a11840fd81008307083c1024101841e02fc43540f3801203c411a846103f6096c36c84d70a5e1f8c2a5886c81e30024078847d03f613b400486ff01e608bc230820f0db2135c29782050dda02fc327825b0a261bea079c4290d962e7424486f906ba0404078c3110dd90026110878d062611843238367044a002432c846103f61b6426b852f04b61c242a58686801310a4230831306ce089423e81fb020221dc004864d0ca60cd410786d90aaa11dc1f98b251806192413b83a30acd0026214847d03f60c4c1b381010562118412d80c3034e298468983ff0db2139407980f1032a135c2aa85050a9216342c786f107ae0f6410783350012080c23b831b0a6e060c13c83f68c8f1e3418984ed08c207ec10786d909ae14bc10286c9017e191c12d86cf0a9619d23c6c22f0fca1f323c4c37d1a611bbe23089630622083c3c486ef0f191e260fd847d04b6208467a89768ddf118422e83d512ed1b360fd881719b511760fd847d062202fc22e410188c2040233ec2a7061d04061e9854504f6107408044ed891613b2337c31306d20892289c54b0cf913b643b8513091621dc33784ed04b614ac1f98bfb172225dc2b888208cdf21dc12d8bfb10e513b6245887709da144e5fd878889db13b443b8bfb10e21b3415c83850a2513b618981fb04b613b423081fb08fa1a6433783d5030a1bbc2398cc691370c24225478988c207ec44d8b910dfe258c3c4820f046a0c44435489b88c2088432c82a90de9088e28c851f0a921eb4205822290ef123c042487388c207ec23e83130a560fcc27687090dde1a1a435c6d919ed218e17f82f088bb1174102418f831e0d9c1bf8694831f21341b5868c82eb05d40c742cd85ee0b32427c42f1a752106028830e906b348c106481d83f6308240bcb8918691f5e0d3821c83fb08c40fe4783846a1e0a3e6c23504621a723d5cb8b05761eaa33bc42d0ced1f061538c85061d1ece1ca83588f57312c1a8453d884214f2276c0ed08fa118418984ec8f131e3405f89628f0703b4617476788522faa39cc0ed0a7f0dbc67841018a7e11c408044a586d61292382c301079d083623081fb04191b361c286cc8e0306a40f346f7882211220ffc1fb099a2f6c10181ff1a061fa2377c3d518fe2fba366c309079d15161e9827b0a891aae33d83a51812142a34bc1ad03e9148619a8b4689db0dac6798d1509d9083610681ff816608ec0ff4195887a06141ea851d193607a45f88194895b329429084ac8cf70cd41d28c308547004c33d422583f611ec07782a31a2a0892340c42d089119fe10e8bd509050aa61d282a8863b118418e467b808602da334c0b303b1177e0c284e517b6080a2b0c2ff17a51536670850e83a302540e8454b830a2fbc23982028a472e2c2498c490439141e1c0823f1a6113fe213844689db03b4112c67b0449134605f83a501d6177c607834a898b11f40d282af1a1d12b62308560881306640c642a983f611f418980ef05460d44206840916521532151c1fb01de33ca14dc061053507b619a8a7683b311841888335092213fa097cb930a45034e21681d0810b034c0428c5517ae084c24581d9067a25a419a83950a962d4a042c08511da0cd4188884104220cf4109898f132234f2042c48b08fa0cf406982a303b211841098bd7025e10dc256823103f202141888335131e15242a3849109ca15542658ca308ee346c1f986770cfd021621b808503522f340f7844908960aa40f6830e895b034c21b8bd7042611f419e81d908c2213c41a886303f60c4419a898f0d2e151c248837f0aaa140418d847704ee09ec1f983e510e504be5eb821308fa0cf42308681118221dc5ee896906220cd436c898f09ae152410284e5017e328c39c8790810b205c04280b30ddd034e069822f03b2118409787c10f6619a43d5837f18ba02cc2688507063a1f32097cbd70426034c127821b045e0764230833d098a04bc18883351322263c276806f13b633ac6328b3904da2c1a097c8b31232218c037837f18ba02cc2688d4f095a057409744c5867a2f5c10980d304aa08bc23086ab0dde1a5c188833503ee) (ReplayFast.packedGroup 6 0x9c015802d03a61be431841d3809a012c10c80270016173c007804d031217cc17d8634836b07e4651891503f9009e01387e48093121421b824e804f009c026822f03a6213c23f804f07fa10a422481e9036a01242f785ff0baa178c1ec83f50ae1012602485ed091e17c20dac1d30016172424785cc809300a4319848f0c5500a60d381d6804f074c025804902e2002c1268529009a0864427847f004e00ac016804f07fa149c1b1802915f22bcc4e38b03036a0f742cd4029809a012c10c800b049a14a40e9804902e2013c42783fd0a4e0d8c1368029004e00ac0168a6d13a62cdc593811707ba16221b1cb0d04da2cf2170c18504090b3e1b18a3b147e0b8c51c41d3909e012c014804d009e074c31785890c2e18841a083350bb60864059821114e5074e005804b0092013402781d30b9a15ac00580f10b8e117c17085c10b8617141bf8313066a19e41fa85ca83a7213c005800f005a013402781d301e218a421482e10c0e186c311827b03120ff431985f1164a061430683a31661074e0258029009a013c170821903a6180c2eb857904220d04263860483a701340258219005a013c0e9857f0ade09ec10883410a42160a0e9c00b0b3e14a4214802700560b3c1b985f7049a074c5d74373809a012c10c884f005a013c13d8c5507fa0f641b983f516910b3e20e83d3009600a4016804f046a0b3c200827b01e217641a0861f01660cd453e440181e21852167c1a7059e100421e8618880311ec20045a7885211222cfc84f009a013c21483fd08910b861c582e08af3180c38185788b3716f442785b887d3109c1f4457594ce272c0858ad28abb050c09f8aa28a6728640a089f08a4f0dcc2ee820b0be1108e09d8aaa86e7083c10885d2865b08dc3e643198ce60d2a154ca691a5a2b52063c9a514ca041452c400b84ae002c063400d87522d62005c00d0016096c07d40c784ae0aa42fb85e703f6186c025800d009e096c06383410c22169c05f83190c2a0c5407783a5151e1eac23a8cf6863318442f3825b0b4e02fc025800d018e186c0268c790c16085c1d4820f15610aa619683190bfe17c40a4825b0c4616cc154863908ce19bc314855d0c0e08dc3c442a9909e03c4317862908d20aa218cc32d009600a4016804f010a0d0412d8373001217a42cd83350916108c2f980f10bd603bc1d2853315da296c2f2831907162bba1b9c04b001a031c01480270bc617ec2cf8335017e29444d88a8f021615d2196c48f0bfe17c4196862306e6123431c432d8c4618342f8832d17c2149c2dd432d873a0ccc2f8831109ca143419680bf04b616ca1b9c84f0c5e11a41e981fb08fa0c4419983731a4a181c2dd82b5188d17f61438bb48847108c00485ef8bfa213c30044238bde213c2f94239884608e23a4c4690cf11c0e05985d68df3109c1f546ef8c921b8a35fc1bf182d144e24786c289eb123c35f43f7883a13d21cac39507ee0e3a1b1c36316de0b945b6436385d20b9c5b441878a260d8c4a540c1830e0302365c0990d951b660218170829703540a546cf87b223c414388da8d9b036c661437986f20dec4904675814a19d2365c1e3194d1b0611482508473069433f4195887a336a097c195025e08e233ac0d502d1194e32983c1077e2dea329cb1d077a2c62289c51306c632fc1bb89508c9302140a44647897a130a2efc043008e0d022c7cb7f148e0b945bc43458086011c1a24545853e0a9c178453582ae31e224bc07300ee10b4031425f887e07ec0c282050a5e14d45c5849709be298412f8bbc86e711a41b9854483b72a9c66b81da89bb2f7c10244b386d6090c059812a893b07dc236820b198d075e21e81d688b30ea405f8abe88af0c5467f41498e060524480845908ae12cc24e88228967115c22c81491202298445f445788ae139222cc7030292240411d887488af259c4aa83110292240423e88bf03f625ec22b8c3284d3069c21e81d704d203ca22bc46d10e9113e22b844f08b2154224ec8bf103a096c3c74227883a11941b6848283af29840c28b2d03ad01c603180708293096445f8149041621d20a4c227093a08b420981490faa095c41181eb02d61e3c43a824104262b7459a8b01196a04d45134227917e21d4105821302d61e3c24e81490faa1c0c12a815d1596095c11380eb104625c40f58af9085232d45d687030292105c69c81490faa105c5d682bf124624ec0378c68893b05243ea8703048e08ac114825904ae1e3c0b5882302ba07ac57d849d198a2724508806f00f2248c65e893a840b10ec57b41498b1e1c0c0a4897104b21e3c0b5815d01d621d445f8213041608a456541498b1e052412c878e82931c0c43a85df127622fc4b381f7041602fc12b82051046137425981488bbf08a463c458f90ea1c0c4aa80b3035a08b45f1870310ea090c45f8213041629c22c6c74500121d522b3c75900121d222aac2b510c515363ad80090e95152e46a83d711bd14de1fa83ec8a270dec65f4351862a03bc1a84511829a32c2276c3390109136668880c889972b241b48bb088a30dc411f8450896f0e6c56b44a3860219c218fc31304f60d9c18f4491850e2d7a197c54d065d11761c18510883f0e945d0440b9a42146a1fbc2b906b50f6620588ff07ee23bc20f88f708ba2394446890508c2083c5fd848506ba1b0442182130166)) (q (ReplayFast.packedGroup 6 0xc941918a9c8b8328440a18acc8b7b10a463a43c18422082c3a7433987820ce419988668783215c19b885c877b16f41e083bc8b7b0f0458f83b1162d0efe1df85bc877b0ef41d78b1a8b7b0ebc56b45bb826a04cc4fb45b99392044c56645b386661bca2d7c6e9066e1b7a046c08d15fa28545838a9f00022bd22b3c1cb00bd08060508c7c8123276c4d8820113a102362b38091011a288a2b3cafd011e28521dcc7750ace1e121dbc3b70ca50bce17983b88777016442043b98b5e0ebc1da8b1c876f0ee41dd83b7162d0bce1d682f28b5f2e041df8b2085e70edc1dd8b1e850b0a1462c406580be01d465d806505e5167e537811713a90d8636883610df90d7e374835f0df9166e2cd8a6b139e042c56b459b8b36297c08289aa8b37045c08189c08b13122c3c844f9958a34ac5784451891a123c3cd42a785560a9c226428589ca133414243dd841e0844416427d806e00f417a426b81da09f20eecbfd167609ac57f41c383ba105a09cca1703862b1409c8a46836f06dc22883dd027613e226fc0ef09bd15160a480850ef115066848d0a836f039c0db44558486317a0e1c13b027a27f2031c0630385104e15583408387070c22a4127882a05dc1a7411f8a82049c084811f1381049e56b8113139d04562c48127022a29a40838a5c822b104c08a8a52824f162409381190a8916262c48a65082629e22c4c1271622040c574454193ca2bc40828b2085530aa42a08589136a049452945898226043c4cf456b821e15aa28bc09b0a2d160e0bb82b68997160c5b94261999a09841318d0a84cf132c13340cf819e286a290c1e50a9d054e0a985208093012412844df86260c6226dc4db09be27cc554426784ce30122c1c2e91485151e2a381050206268a093c1270826043c56644398cae192c32180090c89070e21c81c3082d15062a082a90212047c4ce456b824a049c4dd455988b20cb4299c661048e1e8a133c26704c62be227ec1e30ab104462948111162112fe03b80c6839f01cc0e7806288c7284c27e8135026627e2154c4630551104e08d812102122962160c05f05e62a0c1608074819f12fc2b58a008003033c000400f8826003a294c5290a66277c0828ae88aff045409489b48a53041c09085288af319642b8c48b0cad15be6838a888a8b043456a400184020002293c5450a4d15ae09d8a488ab7016c2ad455d80aa01441a0455b80ae0d020e4c1c917d9118e2a08a5d020a26a20eac2431601031e23180c703aa350452945479372045c52b453d846a092c3af4533823e04244dd405d833e0172294c11d137d04464e6811115a903960728c9306850a7e0ae81630b5d072e0df81cb082d0836294829f041a267c0948a688a5b1c2c11b86c28a5314a408e8119024226a2294cd010236047c4d2420d824e08344e6429f9392083453241cd853e0a3a0e0c1c103990a5e10588a4800b0a5c0024527851a0bc2290c2f5053e0af2282c73704221e2a27eca0702722a2a27cc13d13dd0af617982f5057a0a32277c2e91695098613089f487830ed41e0405d806e0172263c1b7098d137e09c813b1449136e5068a95028a2bfa268c4df0a3d132e1328c04898f279c5298139149512fe09e8139158d12860aa833e893f195c037871c88c7031c08e852c88bf2844566813f15311166330868b046619720eac10d0222267a063cbe9018d00060ea8000836f11440db8133026e27fa228c451036e14ca228ca03150e051456b4295852a00161748004881b002436a434d891e1ac2045c18507520a1c04542ed862a30441eb41db862a0e941a5408b80f210fc55381db09b61034176400581160012101c34d01de349a0dbc1350ab9008e0bb802282f705ec0db84bf040502661888c3880bb026402e4449862a0c4c3e144318246047453543c187820efc5be41fd93c229ec08b8b12833b09ec28d851909e614140ce812303f910060768397062a0c621f4c3c30cf90f76549813914150f6e44581850ff9082641f81f7110d07960f282ef082d06ae05f8182833707dc23d8315017e151c26b8c4e8323048c4e3417d866a1d22060c20906520fc203dc48b0291001e0d5817c8007028c0e2819a80030644003849f00f6000400180c086ff08d4530434985620dbc1a4427d84fa2a920d8c429088d00862188417178206c4010802280c3018407d416787e607a20b2c16502ce01721bcc28708b10dce143843b07460acc18a84f905d5002e0058c4286c7002c5ec434f80162f1a15bc00b056d0c7e0058ba88047002c011405d8016017217dc80303d61efa163c04302d101b603682c685bf11942ad428981da114213ac4670995074621681d084db119c337418986ee062210ec36506f107f6234831e83d310ec27e41d7829a196a0e9c31509a1033623c853c814f0dac1a7403188c63132002c145019a029c1948005006106262368c6681af00f401b8b1b14320b9458a407d80fa13b40a483330f0901f63bc8775066e1df2002c4a109de01f40028288809f0294659404d834a08cc10e404b82aa035a016c51517262e7a015c78309d614fa013c27518a1003e20a82de8017002c2ee80270016122c2f0400b805600b402783e9009a012c10c81d3091618cc007800b0312173431782fb0be1013e0e9848b03ae013c31741d7805600b437c404f809a013c1ed83fc83a7) (ReplayFast.packedGroup 6 0x58c0a7833d077a0bfc04682c51615061e0518023048609ac0b1814f0d82084c1d58b131602082c1088383073a229419e821d115d028e011821304d60eac0b1818701460964127833d05e60ef416882ff039202340ee82c5875e2c1a051c26b030e058c109802304862c4c5808259091e12341d68ce30a86028a0c3c25b0426008c1d58377195a06340c3825902a2093c1288c6f015e06f20c3c3ab0a1210ac0a881c7090e061a0e3c6cd01b6071c225418787560e540c3421d85fe0eca046c21101190706580848d19c506f60e081c5037a160c0e441c1886a121422585a705a20c1c16b83fd03820faa0c3c243071e061c5b38ab714f22d0c5b180b304160c94454402384d608741628259042610a4243824f00460afc63c80010392053c1d781dc80470b14109821d091e058c1d5808d00460eec6378002811b082c1c188a5115e23141ce808c858b0eac10e838d17a1028e121820b07060304182888e80470eac58583af07622c1c3e08b048007096c214844b029e05440518197090e0d6c05781710006105416182c50086008a1c8c20b042222ba10ec24304d60eac0b1848f091a087412d826f04b209443d9821319c6053c580421d84d6123424783ab072208741098ce312f225bc1cb8b5686430c842a443bb8776330a1c1c20b042222d21bfc2350496211a1bbc0410db10bb621e82ec860b07e420041cf8f9601bc48b417586ca0ddc4a7415587da304c23b408d850e062461f8b94800309642148487049e0c145e8821304b609ac1d58131057e31e45e7833d17c607240e78157029e05540ba808d076a2b0c2cf8b55148a0004599437b872e030208dc37b06ca21c2087c32306522ad2084c10f06fe046c0848a5686ff2b8453a410f95962c240878a62840331f4100855d07a10c664eb8cc916010c0e5f1820c847708a41544065884a0f540d1843d0475017e02f8c0b00c903060608833041e21ba176c18503ee082c66c426f92de21fc49f88291302232467185d684d709640074223887a09ba060c2110181003e2ee800f0056082609380cd84b610a43b38b25019a14e2093c43708d60c043b38b2504fa2e8c0e281c9004e049c5e4815717ee056405781a781be104a066c55d06050306437820b117900ae00785dd0056096c1ec83d5019a11ec5e8835d034e0c4c10480c10ff222140c2849d107908261ea87f51102061424e883a834f237c46a87f7110613742a540cd87b2096c07888d911d61fec44388f9041e082429840c1850e0e8c1eb82ed0a360cd427087ff05c2223a015c00f0bba03c412d802b018209ac0768313094a147c3d68429090e088c11780cd185e069c3ef426b81e22f441ae826b0012207c4ba825f12c108ee24c822081830e0c0768429090e08bc0608c2f09d2125422b880b128e172c4a240c185661fb445481a70746332a015c25b01e200ac11d80ed06d60c4c1bf81fb001224d411a80c106310dfe078823b17f60dfa015c0f1125a24bc44f831501da00ac5fd890a870720344a088ab04be2532135c47d106622f445d826b11610dfe3f58d1f112508ee49c80091145088e11d81f908da088a135c3d50bcd03361b5826a801f177400780cc82e703b4015415382e61c02007c30106fe003c1c983010796054c382400f8aaa0ad46058cbd17e60f7c2b3800e86ff14d425142df94c213a424a8269124e173c4ba4215921e002444b41b581da1732066c5dd04b603340da88f311ba2004484889107b2083c29881f7108d06d60da881b116e25bc4b6820f046a03ca0dac23505be178c1bf85cb06fe229c0da84e7042a20e20dac4e107da14dc1f9847308de230c6578179036a20e21bfc93f04be232216fc8c7130208160048958819b096c06682050513122c4784205891608fc40c88b504d225aa066c25b019a08141b8828907b2092c1bf82b307fe0e8c21d82870a36125427d84e10aca0bac1f883ed05be0bdc1ed83f309fd0a2618a823f01da0e0c15983a3051210142ab438381da08fc1b8838303f6122c0608c2c8707122c4524205840a122c47c4205840a122c40f88bd04be25d2102c48b1271033612d80cd06fe122c12583d917221ffc44788d1030a10841c182050a5e124c241846711cd0dfe24588da819b122c12d8b9106fe103c1ea843b089e03343f885071021033611f81a708ba033422985e4889f201412f889c881f08fc23c8827124e23140d3843f14c210841c182af0f5a113c207437f847e122c452880904d224f2060c8a5101224f41bf81a7087a061406045e783f219a22f2c4e70fad117611f838308b9178e3f988290012204a26ec18509b917865af8b5b064a2aca22bc3a308ad177637785d584b217522edc43d0ba5175e0fb85308bab17542148487045e0524042825b0bae192447145d584b21edc03d88c10292083c12d85d48bb30c941918abc83ff07fc1ef85548baf22b440785cb12a514c60c2853104091756481882512fa03cc46045d38442191c137422388fa088a22bc0ed08ad173e18a87388a8f060438040c189ce13840604395872a0d5a218c5470861173618a802a8b97083c079445d889e11720d7c1af0d2d17260f78cdc8b8f07dc1058cf48863298c4e3810b159507f60fe8431139e04644d54001811e000216ec411088d073e16e81cf00ed0b7616e80628b8b2b340a08a988b87)))) (q (q (q (ReplayFast.packedGroup 6 0x243c44a81db09a2315a018c15d01d611ec3de87a50f5e112429f87c90426000c28c898b0061062e0f58b35183e2b6202bc0b318aa015c63584ab09521304266822108aa095c3f7417f8a36146426084cd04421154391412d862611ec62a870f08da095c38d870d0b8e1c42082c2b100de109409684ab059a0f4205ac3d106021d52054c1f9016605745f24019978600640bf408383f202cc5f240578486091c3d4401d81d60e42006c3ab07a2003412d82590602003c02b80830e121acc00e86f48107122c036c7070d621b0c36d825f0de5015e343848b0d09007636e825f0d89005e11b8d30801b0f44054806d020a15e412e830106160a3c184830d06ba02d40e084f10192032c02b801d002e062c041839306b610540f3844503de15640e3800d02a1071e38586b10d8634c437441c1836e0bbc64882530ab202ea0a8c6a3081a1ada082c06d01520f4412b832b06022efc0a880bd09e215e40e0810509161bd2082c1c7088a04140ee41c796b204161d4810483831c1c35886e90de61b6c21d8185050e0c441d4832e82a306dc2bc410587ba1b72036c0a907a201b407f835306020414250843904ba32441af40cf8de61a9c36f80090d7502d620586f480db02a41e882570a2e0c041858309067e0a3c115822900da322c31f8681016a1964326863d049202ea05ac0b50a8101b61a98bc300d902d631f826509b502a61e8835d07c205441c280b505860a44054830d04ba0d6c20a82ef019e08e429e83b9021f094405d40cf972e0324065840100ae00740f7818b03cd02a616182570abe08bc18684970152070406783bb021d07063c2848b0f0d043e1178291019e043c06e83af06f6122c19a877e821f045c17f859a819f1cb43cb87710efa1dac3cd874f187a134c17040a9847202f45cb80c9077602a402b818d038e033c1d488b512d6061440c40cf914a24f40c28808816b05441c283e107a20b641a98105016a0b4c14e84a104ba3244129855906be0ee405dc5e1021e0b1205ac10504ae0c2c19f8c25045210b42218441017610fc1ed8267016a07f40e0848b063102ee19f813b019e02ec238843688a71d7c3cd877f00121d42228c23d15d510fe3b6872f0f321dcc3a8871f087e174a227c77107461e1217fc32506460bfc2e143bb972e13c41dd44378f36256c49588c912de02fc0ae8a9f154626b42e1806f04e20a343ee8a9b003e132413d897e85a7007c16141e583ca2efa11cc35b05de06da082c09b17cd02a611c82d3015204120a8c15107a109e607580ed0ebd09de13b8278886b0f7424586f303d21c1a20ec54d0f15104e04c8bb907d91046245877c84db2284496826d11ad103e6158b8e8817122c379440184a612fa1ffc00104260ebc0838cdf03210b0e161835a87e308a42a043df857e0bc21eec48b0db5046e22d832e818b102c1eb40778ede1d1439385db0e2901d606380950235014666f809500ea01dc0db801700a2031218ec335063a02c408b43198f0a0c6419289ae87b7092c67c43bb822e11d421843b5898e0c5c2314383817e0cfc55140bb8496150205ccb97017602e45f18051002e31e404181b682770e0c686813d027627ea1c1cc1d163d0d7e12985590a810b6e09e811a85a708e42cd423d8b8a04dc09d8a88820b2a4c4d98105154508e604a81b701921a0c065421d870608720bac17506bd067616982da8047008c22c40ad883a067204cc3a90131028e11e823880c302b4030409f813e028c24b43b383be112a1bdc37b15bd0ebe1e08731041e1cf21d6cadf02662aba1cac4510b120522050c42d19de02840f9439181da1d721c7c48f11f10e360a4808512ad046e08d8a1086ff1134644844a822715ac4d2811314b10c1e183875c86f72c1c08289da8633127c3b5430781da1e2a0a8c3090725041e0838150860b08a412742df85be166a08bc1170ae90c0e3da87b90f3a00a43ec42ff949e040c54642df876a0ebc2ba42d786060442091ca8502462792168cbd70291064618c8ced0321041e08381191a0906460c88b008127023c0498a308573084444741c7838e270a046c9df011a2ba2001c39100062172088c1110a5215fc2dc42978572132a0e4c1c907ba0a5a15cc2e305ce290208bc117134e041452d4117822e040c4de41c7838e26840828a54838f045c08189b6838307045874033806600bc50f41918322298a083ca57020e298a0e0ca77022e27720dec24306fd061e40987f3001220020a8cadd14e2040c580411b93d6040c5024023846a14ca001c20f105d0006011811b04b2003c12d83ab02c6000c10981870852121c19c833d045e2c1c58f8151073a00040e441878426058c1bf82510381000e1d5825b029e0d6c63c841105720eec0e38003091e1234137411b84d6046c011816305a10546418883d0fc209a4432411b84d6046c01183ab06ee32b40c3822f04b6063421481c704b2053c0a880af049e06f42478867106e211416f87e6830f1f9408dc187023609ac0b18023091a21a4438839704b20dfc589411b8236061e12c8250823709ac1d58023023609641bf8509030d0b4610983ab06720cf45838b1f06f60872162cb65064e2ae210ec831041e219a0c3c3ab030d07261ee8852830f0ce41c78b628147027c35f8c8c811b042c53c40238046028c1098187011a2fec2ea408d8756) (ReplayFast.packedGroup 6 0x4f4428838917f621bc07f814902db057c1cd816b15ad04f607a8845028e1cf434d80e9026621fc5ce822f02da21bc42e8b230a3e1eb409e416d8d36051c39e813310fe305407a8845070e0524096c867106e0e7c0964133828e05b443780f505a603d4422873d08fe094411b853b02da21bc20c887b0266219c1488853075212420b6c86701ea211420c81470e7a03bc07c848d046e052409e84e9080612541b6855310a20ab41598309076633f4429414780021a6a09ec0f5108a30bc41b4133857e128c0ef8bea825f2b740a08aaa80cf019c2a0412d846a0574074881d09c62e3a08ecab902662c4a035c1b7172e01aa08ccad715d6046408e8a5f13822e5c64181b680eb11445668aeb172e04f403a412b825228b45a882e5169d04a60948a2905c628aa094c2e709dd006e00d8b4c816b02d42a24121861a07ca038c42b022a01c418d4105859e2a0418b8b7681bb0f6446f88e10eae07a446a40c3801a0f3205ac149010a02d2053c0a7016b216c45680c30f8e02d440781eb03460bb44a940c382621b8c0b5815d0162238c4ab82d1049a216c10981d4814f029c3bc40b58162095c47140b190b6029c3bc80b109ca2f6c4568c57128502c65c186e2814f0004371409f813e247c08288cd112e31543df80a710060bec0d1891b05da212a053c10504ae233204fc48b1239022660c8c070111020e04186ad00121b92041c08300121a24097865e81071a440978662810304a4090899680d727a403589ed026a297a035c13d026e279a00dc327064a2d3a00cc00d0036156c5d9855d078611fc03b8019070a31b42b8809f00d6095c0fa842d175e0ebc1a9843080d709742e4825307fd00661e1855b00ee027c00d847f072619445e9806b05560ff406f857108fe0e4c2ad8bb30aba006412b81af03ea067421983af038a064200cc0ff0822166c00c841c8037156c2ae83c301b211fc03b80810106095c0fa801b085a2ebc1a981b6810709742e481e306bd02061e1855b00ee027c5d980d908fe0e4c215865117a601ac63a83f301be06dc6668c1f0182072421a83a703f901ae1a082ab0a55006e0438081003601ac2934077854e0dfa032c1c30895015e2168bae8033006422783b907461632016c48b102100661d283a704d900360068387003200b412d800101861aa437d83e10dda096436b825f0d7900b600c800d005a096c1e880c305ee0f8412c80cf00ca01dc02b806c80ef1b54352825f0dcd019635c86c307b21adc19a837280af002419a815106e61aba016c001003300341c38019005a00c435e86e10dfa00243544031805a003400c8387006210743bb4031805a003400c838701fe0d74018805701d2057411a8ad3010621bc19a886080af003400c838701fe0e2c21480a1005a00c447588f9066a045c06e837b042220fa018c38711c203a40ae8ad3129e11d41098aca805b0064006838b005a05ec016801908720034016838b06ba00c40968064806300b400c86b90d760e9414985190a1a1b0c33d869e805b00341c58019085202841c380ff06ba015c01687530ec21d8c11a876b063a029c280402d87160d74075815d15a601dc1898031046a00b468e84a7096204ac18b8acf04e204141d28ad1028d01de0ae80eb071605fc4874057801a0e2c00c842901420e1c07f835d016a03b402b83131a3205cc69387311a32147c3d684af0a3613cc11a80ed056210a40ae812b02da2b4c18b81a1080a2b3c165841705ee09cc15281b080af01dc1ae8235005a129c09580b100ad02d61ae818b03361d643ae831d0a0214541eb80b4833703ac0ae8b230a3e12bc259817f1079062e3ab88df01d605740bfc3a515ad028605084b882f71b1c35a86a100121b42096cd291a8a146428f8bdb096a1eb407786890d2607ec61783a5017e314c5c74105842a247203bc747036a1dd202bc213000610c2018c8cb11a20cd44664019801a0e2c1c38c5504ae006401880c30cce1a5435481a303d60bb437d403198aa00c43bb87650e321cdc3a5872b0442133c22a403198aa10a425c835d0062015c4268899020a245a02bcc550062057403b80570f621f2c082c45518c2315a03bc15d0f5220cc3f1886103d601bc05f89ad09b22712018c7c512222164455880d1282088462b84d509750066006825718aa00c406180190c7a190432181a303d60bb432a4019801a00c41c5835d00ca0c4c00c868d0d421b2423683a518ae066c3a684d680330d74006838b070e3154018825701860194189842900ee04140d181eb048205ec09686ad0d4e006410986b104220cd40c58b0709b20eb2096c1eb03460bb40968b9b074a1bc2096c51917b6315c37841058cbe19941d28c5709a20a4a03bc2b108f6197434481a303d6109428e869880cb1b1c34886a50dbe0c541d28c5709a22e6a018c47b001a0e2c62a84290972095c1ae8031020a0c4c09680650e661d0c392846d03ee082c67a876880cb0c4c037806502fe0d241e8830b06022efc10983c1051e01dc4cc82e913b10196158847b0e42019439d41058e521d1c38b8735034607ac176877a80633154075815d0062070408281dd096612a425384cd0a2a11540ed889683bb20ac42581db074a103a0e0c0eb0382147c59181db0f7d07060ae80eb095e12d425987a10f4e0e945c7403182ba03ac01881051092)) (q (ReplayFast.packedGroup 6 0x35c50c830900f201cc30485d1139e051c03785be808f005401b80390252056c2db4015800a010c02080130022005401b8039008e018c05b816901f6020c038810707160a8c039827f01da16842ef85f9076a045a076c0050082010c0b481290b5a16a42d180ed062614fc68f851f0b321eb40a38c1b0b2d041e0098063002202dc07d8041008605a401b8039036e02d424785b480e3020c002801300c6004405b80fb0082010c0b48037007201c40db85a1016a16b414f80ed06ca2b52038c00505460aa40388c9e8107004c0318011016e03ec020804302d210a4041814f0086011c05a834302960eda041c00505460044020838900e60e1c0098063016e03ec0218169068a045c04180b4816f00040024063800a000402280430432004c00280b7008205a421480370072055c0db83af0862041c0848c9f05aa018a0abc429000a01040088bf9045608a45d6841700e60d4c16b414f870e12120a5c041008e150c1ac830e828f06a40f78bfe826716dc096c48b0b69043e3168627066e18ea079c5d10c6e06142fa40cd891612340a440838106187419b8612810713b41998624800b043c2ca80430082020c0b88169029e2f2c2c380f3182a162c01e8011002a00dc01c80470b020a8c1408469019a0bdc09680730af60ac413d836707ee2dc455d8a7f13c628f40028b6a825b020c0208043019a0c240b840cd8b02010c020808302e2043c2ca8169029e2f2c2c380f3007a00dc17a857d019a0d9c5fd857a81e7020c020804302e2043c2ca803d002a00dc02383c7078a0e2c17a8581054609fc2be858507460412041c10f0b2a03cc23580450086085c2c9859101e6043c2ca804104ce2e740fa858b04ae0fd4041857681e704b412c8577045e010c0208045008e15cc2b6820b04b61644079832a825b004c0088ba50ad204a601b8039036d049e02082c6821f122c2c940e787322caa066c2970b1d02ce495896f0a4a25e2016c00700ba096412d8001065600a401680f509161c2407986c4805b00b4059405d800e1f9412c825b045e0004195802900ba02ce38380f30d8501760058001091e049c377402d8a5a092c11a89088053083c10580ac8017002c02e825b005208bc3f240298052017400380cd04b20f6401684f50d8500b6007848f0f7223442ed87fe805300b4003821b01ce2e141818bbb09ce130405981b9100a00a449340e780ba0334058c48f0bb9017602e8259005a001c12d80b118e6039c246882900522602073c00704d602ce19580290e0d02c62458007005a017412d820f0162123c135870900520caa058c23704661e7c0ca87da80bb0174245805d04b2123413586c280bb096446987bb000e096412d83d9100210f42e986c4805b0964003825b04ca017401680b109161e7413487d88163122c3dc40a989161f3a016c05d04b607ac016808589162062016c1eb00ba099412d8259000e00b424587fe805b122c40287890059017612d805d04b202140f5818710510216132825b00ba096400387bb0f3e1f7410780f30fb501763f28259049d001e12d80070017302c15a856117e6067c63881cb03fd001e0058bd108520d7412c805d07560e1c5928007001e1aa41f986ad019e1a9435086b1062605f202ec25900ba22240a4808501610176000834c8017002c12c88c9091e003c359400b891a122c13586b0800f0c0413e842719422fac1fd83f90812059415e80c302ae056402e8c7101be001c057800b069e06fc0dd82f103fe09c437c407589da16ca024c04906ba03d403a886911e6252437a80010f0e03a405440758092094407a80e718f202cc03a83d90d8a237400082870ebe0ea45af407598f202cc1c2847d021e07e403a86eb0e121b74094828709ca2d7c651832b0752096c32c40b385860a4203ac1f908fa0d7405980e915c62bac03a8323078a2b9a059c0010efe1e6405983d503b21e6a087c87d0d3a21541618001050e0a4439f80e915c5039e024825101ea2f8c087812d01ce04cc05680091071039e375800d0002039c09ec01f19d20a32099c1330e160024359413388da07e423e80b3000229ec53b8987066a0c843cd84e5184104b642386c511d2242405981ec825311b469a410f8092156c5d98385078a08041e18be304a20d7407a80770d96338c2518191168a07340e3812902a1039e0a5810e809304b45c680f517220d5c1098bdd01ce087c27384e517b60124434809f12da25bc49b88b717320a141ea8269087606040bc881b098a07443e8404981ce03d45ee821f09ca2f6c6718b8d19aa0a440998049114e00244984133815a09bc464825b18ae1e6a024c049050e0814463404981ea0122096cb8d19aa0a4407a884711ba0f64479828712120844109804980922cfa07ac32d01e903e61cf8b1e81eb03d40de86c481eb08dc12281bd0d1502b60a3873d01ea211434d80e910ba04b4437836b015a13a424a80f9188902b620c813310fe02b4244822f0d36051c39e80f502e62112096c13310fe04b40788148825b04b434d40ad826621fc056869b070e0524096c1470e7a03d40968844815b03d442281470e7a1a6c074813d10f204cc43f886f02da05241c5885d10a22c8c056851f0f5a05ce40e883682db051c07a80ff10de211439e869b01d20eac0b6413d828e1cf4099887f01ea211460a869b01d2) (ReplayFast.packedGroup 6 0x1c202fc011007a03e4379405b84b22f143cd80b30a322f6c62b80ac80a300340b587e50a860cf405c824d0452014416f405982be2c4a022c00d008a01641c788f480b300340088059001a016c000816302d6015202cc0590002016e24786fc80b30164247878a80b30e841cf86ed02c200340608213048605ac580824d02c203041098933001a05ac328805f039e271a02ac21301822c2a022c0210436003408c86fd00021e2a010c00d01620084006c06900b6016402a8bd1008a0c2c0d882ab063e00340b48c81025d01a603482090072020e18082bc80d3020c5ce842f17a20e2c0668069025a00e40388bd118aa095c065408397a210a409680690106097462a80cb80c63444082408381e22f443f28069183e00e4214812d071601140f881c307fa30040d880cb078e041a034cbd1085204b43f2828f0716011412d8259065601a40368151021e084c127812b02420fa4041412f821e0964109801b019d033621480a0808b2f44000842917f6028407880450fca00e460f8127042601c462a8257025a018c2cd80cd086104b62258c87010501c6127825d00e207bc0a94129926a24b446b80091141049e1808b2507c62f22091c247048200ea08dc48f02e901d6079807502c21bba08cc131023205240b080ff02d61bf40748ad7073e258208cc1310041045e22682a103320dfa089c257004e2342087c00100c9006e00d8b4d15620c8c556410d821a283c09b8a2c821b04d40a18b0a821305040a189fc820f06dc0ad802a820b0d04006410382be12da079c15d00e903b61b8802a81bb0a6419d83a9007d035e5048145152102960008cab19d205a40528ce506fd011e0238a7b024a2782069c0ff171a1442066c3af03920e9c0604081827202042a0406b825e2d12020c131023201ac0818040803300641e74007800e00a41098b54807700ec344869304b2096c345832b0d3200b412f868e807702b401d86950d1200ac34980bf041e084c066868f07522ac4247848b067e1bbc5e5869c819b00ac3498b8d18f20cfc558839f09161bbc1c3869c807700ec34e848b015900ee015869300762fec0568315074a0d1c348818f0d1a2e6c28c850d18761a2201dc03b0ddd02f624786ee816f0cf417940a7891e01b2024c0f10091006e05e801a813708ec10640138786020a002c01300090236089808c803b0c1c00e80e911f1026664e800117550246000816a81170f1c6474083878e003203fc3c502dd01d605a8163005501ce04580bf07520a1c08d407183de06a4069406f874a0d42032c0290d6200a4108868880c73444672404782462d9a022cc6d18de0032013c25b00e201cc022802700c62244107875f017e0194631804719f62ac41d488dd171a0f1414188e880cb1d7c448820f091e240c06180d900ca05743624065912202fc54b855b1765009e0388027004100e621485bd0072112a013c42917a201c402282c901e203fc0378075078e0f140d8844b00ca0f641f981e319ca009c5e4805901b60374139807f11020ea4082407f8d56104c46c4075801a036464381e3036d01be07880ff17a210a416480a100e21d04015820f00de00342ad83c3176606c40d3843080df01c40228bd10eae0cd4015874108520b240508c63078e0f142e4844b0e2607c40f0806f01c20242038c073008a242403888db04b61d7444786c302ba01d40788c79029205ac1cf838280eb1b0c447875d017e23e407f83a5003a2b5c6318a9280e301d40388149008a1b0c28188450312239a03ac0710292011427b82f907b101c6022888f00e6242412d80f10eba23e41d28075096201c203ac0f111f20c5415d83490d8501ce022847f00c6122c03988db055e096c3ae83a907b21b3c21d80750a1e142c27d84e109260bac1f682f707e60b742e4835518e6239c1ae8c3c80eb0114245847f00c601cc1ec88db04b61d74447809911cd01ce066825b171a006416983c707be19c4146807f19cd018e022825b00c624243ae88f9083e147c25a88f904b61d741d2888f00e31b0c00e8d2e80c7096c07f848f00c6122c47d406384b6011424588910d8a1d7c48180bf06de09e41d281d315260cc463180c2808f123c481404591e2011424788ec808b0a2447988df01e223ac12d875906261aec075853f0a3e12bc259883c80870fcc6544041821a2c4a01ec01100ea16ba01dc48f015900e604d8520806f084c580402b8af200ac05a848f0cad00ae078864f08f6192c32683110cae190c21c865508c2095c32085c70655008624780b4800b00140104015800a0d8a009c005056d004632480a6800b00540028043007a00dc01c804500820eac5e4802b008e004412b8217002608a41308005007a00ec2ce85b10b5616942cc8287030a092c5974013806e00e40db812c8023011c0028041075600f401b8bc90056005423f8013002200e407d81b70265011e0028041075600f401b8bc9024e00ae12c802a8083033400ac037007200540208377008e16dc1a2810f0275011e0028015008218b40b183770076096c1a280f3021e2bd2020c041008e00540098011006e00e403180fb036e16da031c0470756003c0024041808e0eac00280430082003c0b4404780860104023825902d1011e00a8037008e09642db8bf90946183c03180150752189a031c015000a05740208011006e))) (q (q (ReplayFast.packedGroup 6 0x95c01b801b0152194400a803d0656027c05080b7004201f201ec00704ae09640028019003602a416080c3042603bc63680550321005600a802a8037096400380050032030c06c8257039a006c10980ef199a04ac060401b89fa021c0298076802b019c05e80b9008a176c01e4005803609646318257000e00dc6558ce9002a00141848301078e0a3c1ab8042800b32ac674818d18c60dfc0318ce5035a015c21680db045a0b7405780f507fa05dc00280688037096412b8007006e08a40eb8ce9010632ac674801501c2318c147801b04c602ea00ac3c9002a0dfa021c0e901ed001e00382590169008610780bf030a088c66b8206800f001c01b825704b20084246848f00be0194059805d00e6088c05684c30ca212f405882210023123424780b6800f004401b825704b20084246848f00be019402e8073015a03f4003403781f200dc03d8070806f095c01b8259008610b402b80a9011203340428059116a25ac06481850426087450e40598916039c02c80e50196083c0c2807904262872066c409032e1bda054c42d0242153c09340438152010a064c785103201e449a403784ae06cc12c80fb00aa048c10e8213006e2cd40f58085810a033201bc21300aa2d140318d11006e032421140fb81ca122c3c240f9891a123c0534073830a10f403940f781ee2b042ec8ac481ef03dc5c0832916e903de2ec8c2281eb071402a405b847a04745754007800e016a078c00701e903be0038ce281d7001c0de40e9800e1b4a073c007116d03960038786819b001c40d40cb800e24da060c0070ee502f6003872e8173001c3a840b7800e1c2a059c0070fb902c6003892a815b001c49f40a7800e25ba051c0070dfd0286003866c813f001c3594091800e1b1203ec0070e1101d600386dc80e3001c4b44067800e1e62032c0071301017e00388c880bb001c4144059800e25b202ac00704a90146003873e808b001c3b64043800e1f4201ec0070e3d00e60038250804f019c07d4017802e2e4401c8112802f005c1c083690df9005e01e8017007a096c12b875d11f2009c1ec88d108563304295816711b500f64b0803d04ae23c201ec31304b61e1423382248073096c0fd8467172200e4051803d0842010c3e7896b046e19dc2e481ef1922148c33f83f305de14bc203854707dd010e12d8b910072005a01ec017013d00e61ae837d171a0d5c66a809f0ed6249c486833f05220de2011c03d0072008a01ec23f0d6100e60038375071a0df41b4889d172222f2011c467062215440fc80ac8013001c05680230072002424588388073001c056848b108d008e00380ad0916217a010c0070729003618d8021001a122c3ae87850efa1dac1be80170e9d0086006801d800e114a006c007063600343cd877f0f0e1db43a8820f003a1dcc003833508c21d4412b87990e5e12b40aa80430f290076003875106361db45f5842704ae0402006c48b0efa1e1418884670e9e11e412b87970e5a171c056400b8602172412e40078042002c000800d003a02d4058816b000e01443c587e500fa0c141cb821300ba2b5a00ec051001a052401e800d001600040b5801d0162091c0a48059000e008c1828ad68047002c006800102d602c402880eb00a900760058001016200340b5800700a202b40a487d30e3a090c1cd80eb02060c14589400b803a1bcc028800b0dfa007600680bc8017007401c8007062a0114005800d000e008c3778051004205d436186b10cd61b6c0d28bbb09d6039a022c039001a1bbc01580ef0a2500e6006825902d600ac01c80650426043200ec01d001a1bbc028811a803b007418a800d0dde0e5c1a5851f0f5a00343778007091e1b0c60d866a803b0c5400686ef072e0d2c28f84b504b200ac00686ef00ea2e3c1a64007801a0074377800700a200ec01086f30dfa0d8436885250562147c3d68c550d86080c651802b04b60caa00ec00d00220144006800102d602c40228c5501fe017c00e8ad280bf01440068001008a315402f80ff016205ac07280711596123c01e8785072e1412038c0510002315400ec48f0039017e00080b1001a05ac02f404598aa011202ec00100a2015458580eb075d0116000800d02d6014407f8090800f0144006800700ba0934000816b016203fc038804501230efc000805100420072038c00d00210116000805100e2011441f88610e6e03a41cf8ad680e30004038839b072e01f6010878480e3003402fc33d163d0176003800d01220084006833d000e01740568001048602c4587405d800e0004006801100a2017403e803d00b1017612180ac807b0e7c1cd8960800f008402886fd000e1b6c379800d0dde0e5c374803d170e146428685fd0e0d001e5e286c3001a00ec0fc82310de61bbc02886fd072e1ba40ba803d067a137c003802a80a3003402e85dd00a1017602f805c80d30f9c1f583f904e50176028825900ba096c053832a80bf0004028c0b701660174028839f0742008449a4051801a01d40b580b300a2008419e805e80a300340b580b700a20e240344051801a05ac03a80b7017202cc02e8429067a0ef4050805103ca01c205cc00d16260cf41218339163d02de00680b48167003405a805d00421dc403e833d0f0a0e740b58075163d02c6006807480d3003405b405d857e10a420b805d0ca21f9401c80f70142) (ReplayFast.packedGroup 5 0x2e5c0788007003200e411e40198072005600780f11626003c0058001000e00540638c83008100560058001002a003c63680310031005600780f1001600040038111022a2e5c6418014801f03c400080070042007401c800f19ca035400d8a05028227da00dc143028a2a22007c0f100720074007800b013200040038023005e050c0a28add15b62a240c9808f172e035452c808b004a034457282e7076200fc14c801b15cd008e0788039003a0084007800b013200040038a27144228140c9814113ee2e5c06a89eb01160094068810b012628c44cd83b1013a00d403f8a2f1466045c23a803301b90076078801d0042002c0788001000e00e451b813f1572035405240218002025c005809901e2001c01c8c81000601aa00ec03915d5003e000816b0016003c00683cb00420bf404a80f10016000400e4021800203c40058c7b003b00e4027808c801f002c006800102d600041e5800f06ae0072007c0070cea003a00ec3cb061203a200dc00d00150066005800101e5005e01c80c68013002c0008007047a17045cb8c83018d001e00e848d000d000e0028009000603bc10e848b091a0b4400c8017004500260048029057100660878018802305340694007800e02d2000c0010015003607180a4800f0074008848b000e00343c58b910e9e00143b5875d0f121df2006c01d0916001c008800d0856109c3b580210f250036006801d0916001c0088c7500561e4c20d80210ed633f400d83a304ea1df2015c02b088e0fcc0068c75003a122c00383f90f2e0af400d80ed018900ae006801d0916001c00882f706120c0422284430ed6006c1b6802107ae1e4c28d827707c9008623283d308f20c541138563000a1d3c2a481fb0eb90076002801c803703042458770802b117c2dd856e80230914125803a801f13e408480d68017003c00a80cf001600b400d8074801700440678015016e003c01580210016027c05081fb017e013424d8182804300440678015016e003c03a80210092028a010c2b3003600ac037851917b6027c0fd81aa8037096c04f832b04be01f200ac48b002a123437786b1002e1ba200ac48b06560974016806c80230044377400f8d86122c04840078de6001c12c8014800f0054003800e802b005400cc00504b900560038149014e22d400b8946800f1234053400584b2001c00280c301b2095c01b801506022efc00c821301de333403380bd017203042eb80508033001c00a8309061a125c12c825706022efc00280c30786036401b80190136037c00d8ba706ae047c245878b07461dc200dc1b70452020200cc02b020e04e424083f0802b096400380050032)) (q (ReplayFast.packedGroup 3 0x3c0018011001600346678001003e03fc01c80eb19d2029406a800717220a6a003c047000e004c5c6828a8027004c00a8145149a04944d7401593d604944cd401396c6277c5ae8a79146a0a5455b40038012003c00080ff002600541ef85110016003404c803901d6029406a80bb000604ac09440158012003c000813c801f00e400080090016001c075800f00c2320c2a0400f8426002400580eb00720004003800f0a821b2c133400f8012002c01c800f0096000c0c8400f801603ac01c80010012001c5cb80ab004d0026007801701e2002c00080070072005402d8b970012320c16d4017801e002c00b8001001e) (ReplayFast.packedGroup 0 0xa0004007816b0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16425 : (runProg 6 (evenMask 217) (s16425,get4 s16425 0) p16425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6551 := (m.poolC false [29, 43] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h96 h106 h111 h120 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u127 (R u120 (R u117 Z2834 117) 120) 127)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u128 := (R u64 Z3264 64)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u31 := (R u95 Z1553 95)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have good : Claims4 f s16425 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5233,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1349,Z6915,Z1349,Z1349⟩,(R u53 Z2723 53),Z4414⟩,⟨⟨Z328,(R Z5420 u91 91),Z328,Z328⟩,⟨(R Z1762 u106 106),(R Z7155 u111 111),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u64 Z3174 64),(R Z4778 u78 78)⟩,⟨⟨(R Z649 u78 78),(R Z5569 u124 124),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u120 Z2064 120),Z7434,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3707,(R Z4883 u78 78)⟩,⟨⟨Z917,(R (R Z5866 u115 115) u124 124),Z917,Z917⟩,⟨Z2367,(R Z7843 u111 111),Z2367,Z2367⟩,(R (R Z4012 u78 78) u106 106),(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5290,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1471 u31 31),Z6972,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u53 Z2761 53),(R Z4598 u107 107)⟩,⟨⟨(R u68 Z373 68),(R (R Z5455 u91 91) u107 107),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u68 Z1854 68),Z7198,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3386,(R (R Z4801 u78 78) u91 91)⟩,⟨⟨Z668,Z5685,Z668,Z668⟩,⟨Z2190,(R Z7483 u111 111),Z2190,Z2190⟩,Z3763,(R Z4921 u90 90)⟩,⟨⟨Z1023,Z6735,Z1023,Z1023⟩,Z2410,Z4068,(R (R Z5073 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5333 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1511 32),Z7018,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u120 Z2897 120),(R (R Z4735 u78 78) u90 90)⟩,⟨⟨Z514,(R Z5492 u91 91),Z514,Z514⟩,⟨(R u117 Z1913 117),Z7283,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z3531,(R (R Z4821 u78 78) u115 115)⟩,⟨⟨Z718,(R (R Z5753 u106 106) u107 107),Z718,Z718⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z7692,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,Z3823,(R Z4952 u91 91)⟩,⟨⟨Z1107,(R Z6776 u111 111),Z1107,Z1107⟩,(R u64 Z2474 64),Z4206,Z5131⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5382 u90 90) u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1618 32),Z7069,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u57 Z2949 57),(R Z4754 u78 78)⟩,⟨⟨(R u68 Z589 68),(R Z5543 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1976,Z7349,Z1976,Z1976⟩,Z3589,(R (R Z4860 u78 78) u106 106)⟩,⟨⟨(R u32 Z768 32),(R (R Z5793 u107 107) u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z2350,Z7754,Z2350,Z2350⟩,Z3875,(R Z4992 u106 106)⟩,⟨⟨(R u95 Z1160 95),(R Z6845 u111 111),(R u95 Z1160 95),(R u95 Z1160 95)⟩,Z2582,(R Z4306 u90 90),(R (R Z5199 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5265 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1367 u31 31) u59 59),Z6928,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,(R u53 Z2731 53),Z4508⟩,⟨⟨Z333,(R Z5424 u91 91),Z333,Z333⟩,⟨Z1787,Z7178,Z1787,Z1787⟩,(R (R Z3208 u125 125) u128 128),(R (R (R Z4784 u78 78) u90 90) u91 91)⟩,⟨⟨Z656,(R Z5584 u124 124),Z656,Z656⟩,⟨(R u120 Z2070 120),Z7440,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3715,(R (R Z4896 u78 78) u115 115)⟩,⟨⟨(R Z966 u115 115),Z6249,(R Z966 u115 115),(R Z966 u115 115)⟩,Z2382,(R Z4026 u78 78),Z5029⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5310 u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u95 Z1476 95),Z6985,(R u95 Z1476 95),(R u95 Z1476 95)⟩,(R u120 (R u117 Z2781 117) 120),(R Z4638 u124 124)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u68 Z1863 68),(R Z7235 u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3454,(R (R Z4805 u78 78) u91 91)⟩,⟨⟨Z672,(R Z5700 u115 115),Z672,Z672⟩,⟨Z2207,Z7580,Z2207,Z2207⟩,Z3780,(R Z4927 u106 106)⟩,⟨⟨(R u117 Z1053 117),Z6744,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2419,(R Z4084 u106 106),(R Z5080 u90 90)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5353 u90 90) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1515 32),(R Z7034 u111 111),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z4740 u78 78)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z5506 u91 91) u124 124),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1924,Z7294,Z1924,Z1924⟩,Z3543,(R (R Z4840 u78 78) u107 107)⟩,⟨⟨(R Z730 u31 31),(R (R Z5759 u106 106) u107 107),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨Z2316,Z7710,Z2316,Z2316⟩,Z3837,(R (R Z4957 u91 91) u107 107)⟩,⟨⟨Z1117,Z6783,Z1117,Z1117⟩,Z2498,Z4226,(R (R Z5154 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5388 u90 90) u107 107),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z7078,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,(R u57 Z2954 57),(R Z4761 u78 78)⟩,⟨⟨Z602,(R Z5549 u106 106),Z602,Z602⟩,⟨Z1995,Z7358,Z1995,Z1995⟩,Z3595,(R (R (R Z4865 u78 78) u106 106) u124 124)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5800 u107 107),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z2354,Z7797,Z2354,Z2354⟩,(R Z3976 u78 78),(R Z4997 u115 115)⟩,⟨⟨Z1182,Z6886,Z1182,Z1182⟩,(R Z2609 u113 113),(R (R Z4334 u91 91) u107 107),(R Z5206 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5274 u106 106) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1407 32),Z6936,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u117 Z2740 117),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u4 Z351 4),(R Z5429 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1817 u107 107) u115 115),Z7184,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z3319,(R (R (R Z4789 u78 78) u90 90) u106 106)⟩,⟨⟨Z660,(R Z5664 u106 106),Z660,Z660⟩,⟨(R u57 Z2086 57),Z7449,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3722,(R Z4906 u91 91)⟩,⟨⟨(R u4 Z976 4),Z6515,(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2398 u78 78),(R (R Z4032 u78 78) u115 115),Z5040⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1501 32),Z6995,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u117 Z2785 117),Z4686⟩,⟨⟨Z440,(R (R Z5473 u91 91) u107 107),Z440,Z440⟩,⟨(R u53 Z1879 53),(R Z7245 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3462,(R (R (R Z4810 u78 78) u91 91) u124 124)⟩,⟨⟨Z705,(R Z5715 u106 106),Z705,Z705⟩,⟨Z2242,(R Z7609 u111 111),Z2242,Z2242⟩,Z3789,(R (R Z4937 u90 90) u91 91)⟩,⟨⟨(R u117 Z1069 117),Z6759,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u64 Z2462 64),(R Z4104 u115 115),(R Z5094 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5360 u90 90) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z7048,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,(R u57 Z2917 57),(R Z4744 u78 78)⟩,⟨⟨(R u4 Z560 4),(R Z5529 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1952,Z7300,Z1952,Z1952⟩,Z3569,(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R u95 Z737 95),(R Z5766 u106 106),(R u95 Z737 95),(R u95 Z737 95)⟩,⟨Z2321,(R Z7720 u111 111),Z2321,Z2321⟩,Z3854,(R Z4964 u91 91)⟩,⟨⟨Z1125,Z6813,Z1125,Z1125⟩,(R (R Z2505 u111 111) u128 128),Z4248,(R Z5163 u107 107)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R Z5395 u90 90),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u65 Z1689 65),Z7118,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u64 Z3069 64),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨Z618,(R (R Z5556 u107 107) u124 124),Z618,Z618⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z7392 u111 111),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,Z3647,(R (R (R Z4871 u78 78) u107 107) u115 115)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5820 u124 124),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2358,(R Z7812 u111 111),Z2358,Z2358⟩,(R (R Z3988 u78 78) u90 90),(R Z5009 u124 124)⟩,⟨⟨(R u120 Z1215 120),Z6902,(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R Z2639 u59 59),(R (R Z4358 u91 91) u124 124),(R (R Z5219 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5282 u107 107) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z6943 u111 111),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,Z2753,(R (R Z4570 u106 106) u115 115)⟩,⟨⟨(R u68 Z366 68),(R Z5446 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u4 Z1836 4),Z7192,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3341,(R (R (R Z4794 u78 78) u90 90) u115 115)⟩,⟨⟨Z664,(R Z5673 u107 107),Z664,Z664⟩,⟨Z2154,Z7475,Z2154,Z2154⟩,Z3737,Z4913⟩,⟨⟨(R u68 Z1006 68),Z6720,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2403,Z4056,(R Z5049 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5325 u90 90) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1505,Z7009,Z1505,Z1505⟩,(R u117 Z2789 117),(R Z4722 u124 124)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z5481 u91 91),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u117 Z1905 117),(R Z7254 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3503,(R (R Z4816 u78 78) u106 106)⟩,⟨⟨Z710,(R Z5729 u124 124),Z710,Z710⟩,⟨Z2254,Z7638,Z2254,Z2254⟩,Z3801,(R Z4945 u90 90)⟩,⟨⟨Z1100,Z6768,Z1100,Z1100⟩,(R u64 Z2468 64),Z4166,(R Z5112 u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5374 u90 90) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z7058,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,(R u57 Z2927 57),(R Z4749 u78 78)⟩,⟨⟨(R u68 Z581 68),Z5534,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1965,Z7332,Z1965,Z1965⟩,Z3575,(R Z4852 u78 78)⟩,⟨⟨(R u95 Z748 95),(R (R Z5781 u106 106) u115 115),(R u95 Z748 95),(R u95 Z748 95)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7730 u111 111),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3861,(R Z4970 u107 107)⟩,⟨⟨(R Z1153 u31 31),Z6832,(R Z1153 u31 31),(R Z1153 u31 31)⟩,(R u57 (R u53 Z2525 53) 57),(R Z4282 u90 90),(R (R Z5184 u115 115) u124 124)⟩⟩,⟨⟨⟨Z301,(R (R Z5405 u90 90) u124 124),Z301,Z301⟩,⟨Z1723,Z7133,Z1723,Z1723⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4774 u78 78) u106 106)⟩,⟨⟨Z645,(R Z5563 u124 124),Z645,Z645⟩,⟨Z2032,Z7423,Z2032,Z2032⟩,Z3683,(R Z4877 u78 78)⟩,⟨⟨Z864,(R Z5835 u124 124),Z864,Z864⟩,⟨Z2363,(R Z7827 u111 111),Z2363,Z2363⟩,(R Z4002 u78 78),(R Z5014 u106 106)⟩,⟨⟨(R u57 Z1242 57),Z6909,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u120 Z2704 120),(R Z4384 u106 106),(R Z5226 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5249 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1363 u31 31) u59 59),Z6917,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,(R u53 Z2724 53),(R Z4474 u106 106)⟩,⟨⟨Z329,(R (R Z5421 u91 91) u106 106),Z329,Z329⟩,⟨(R Z1764 u106 106),(R Z7160 u111 111),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z3183,(R (R Z4779 u78 78) u115 115)⟩,⟨⟨Z653,Z5570,Z653,Z653⟩,⟨Z2065,Z7436,Z2065,Z2065⟩,Z3708,(R (R Z4886 u78 78) u124 124)⟩,⟨⟨Z922,Z5985,Z922,Z922⟩,⟨Z2368,(R Z7846 u111 111),Z2368,Z2368⟩,(R (R Z4014 u78 78) u107 107),(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5295 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1472,Z6977,Z1472,Z1472⟩,(R u53 Z2762 53),(R (R Z4610 u107 107) u124 124)⟩,⟨⟨(R u68 Z377 68),(R Z5456 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u68 Z1857 68),(R Z7199 u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z3425,(R (R Z4802 u78 78) u91 91)⟩,⟨⟨Z669,(R Z5690 u124 124),Z669,Z669⟩,⟨Z2194,(R Z7486 u111 111),Z2194,Z2194⟩,Z3775,(R Z4922 u91 91)⟩,⟨⟨(R u53 Z1027 53),Z6737,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2412,Z4076,(R Z5074 u90 90)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5335 u90 90) u115 115),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1512 32),Z7023,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u120 Z2901 120),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨Z515,(R Z5497 u91 91),Z515,Z515⟩,⟨(R u117 Z1914 117),(R Z7284 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3538,(R (R Z4823 u78 78) u124 124)⟩,⟨⟨Z720,(R (R Z5754 u106 106) u107 107),Z720,Z720⟩,⟨(R (R Z2293 u107 107) u124 124),Z7693,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,Z3830,(R Z4954 u91 91)⟩,⟨⟨Z1110,Z6780,Z1110,Z1110⟩,Z2491,(R Z4214 u106 106),(R (R Z5148 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5383 u90 90) u107 107),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z7071,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,(R u57 Z2950 57),(R (R Z4758 u78 78) u106 106)⟩,⟨⟨(R u68 Z590 68),(R Z5544 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1982,Z7355,Z1982,Z1982⟩,Z3591,(R (R Z4861 u78 78) u106 106)⟩,⟨⟨(R u32 Z774 32),(R Z5794 u107 107),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z2351,Z7759,Z2351,Z2351⟩,Z3876,(R Z4993 u107 107)⟩,⟨⟨(R u95 Z1163 95),Z6859,(R u95 Z1163 95),(R u95 Z1163 95)⟩,Z2585,(R Z4314 u91 91),(R Z5200 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5268 u106 106) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1395 32),(R Z6929 u111 111),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u53 Z2732 53),(R Z4514 u106 106)⟩,⟨⟨(R u4 Z335 4),(R Z5425 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1813 u107 107),Z7180,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u64 (R u32 Z3277 32) 64),(R (R Z4785 u78 78) u90 90)⟩,⟨⟨Z657,(R Z5653 u106 106),Z657,Z657⟩,⟨(R u120 Z2073 120),(R Z7441 u111 111),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3718,(R (R Z4901 u78 78) u124 124)⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z6305,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,Z2388,(R Z4028 u78 78),(R Z5033 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5315 u90 90) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u95 Z1487 95),Z6986,(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R u120 (R u117 Z2782 117) 120),(R Z4654 u115 115)⟩,⟨⟨(R u65 Z418 65),(R (R Z5465 u91 91) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u68 Z1864 68),Z7238,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3455,(R (R Z4806 u78 78) u91 91)⟩,⟨⟨Z675,(R Z5705 u124 124),Z675,Z675⟩,⟨(R Z2210 u59 59),(R Z7585 u111 111),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3782,Z4929⟩,⟨⟨(R u117 Z1056 117),(R Z6745 u111 111),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2454,(R Z4088 u107 107),(R Z5081 u90 90)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5354 u90 90) u107 107),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1516 32),Z7037,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R (R u120 (R Z2909 u119 119) 120) u128 128),(R (R Z4741 u78 78) u106 106)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5522 u106 106),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1945,Z7296,Z1945,Z1945⟩,Z3563,(R Z4841 u78 78)⟩,⟨⟨Z732,(R Z5761 u106 106),Z732,Z732⟩,⟨Z2318,Z7712,Z2318,Z2318⟩,Z3839,(R Z4958 u91 91)⟩,⟨⟨Z1118,Z6788,Z1118,Z1118⟩,(R (R Z2501 u111 111) u128 128),(R Z4234 u115 115),(R Z5157 u107 107)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5390 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z7079 u111 111),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,(R u57 Z2955 57),(R (R Z4765 u78 78) u124 124)⟩,⟨⟨Z603,(R Z5551 u107 107),Z603,Z603⟩,⟨Z1998,(R Z7359 u111 111),Z1998,Z1998⟩,Z3596,(R (R Z4866 u78 78) u106 106)⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R (R Z5808 u107 107) u115 115) u124 124),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z2355,Z7799,Z2355,Z2355⟩,(R Z3982 u78 78),(R Z4999 u124 124)⟩,⟨⟨(R u32 Z1184 32),Z6891,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R (R Z2611 u113 113) u122 122),(R Z4338 u91 91),(R Z5211 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5275 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),Z6938,(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,(R u117 Z2741 117),(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R u4 Z353 4),(R Z5443 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u4 Z1825 4),(R Z7185 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3331,(R (R (R Z4790 u78 78) u90 90) u107 107)⟩,⟨⟨Z661,(R Z5665 u106 106),Z661,Z661⟩,⟨(R u57 Z2089 57),(R Z7450 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3729,Z4907⟩,⟨⟨(R u4 Z987 4),Z6549,(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R Z2399 u78 78) u106 106),(R (R Z4040 u78 78) u124 124),(R Z5044 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5319 u90 90) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1502 32),Z6996,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u117 Z2786 117),(R (R Z4698 u115 115) u124 124)⟩,⟨⟨Z459,(R (R Z5474 u91 91) u107 107),Z459,Z459⟩,⟨(R u53 Z1885 53),Z7250,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3465,(R (R Z4811 u78 78) u91 91)⟩,⟨⟨Z706,(R Z5717 u107 107),Z706,Z706⟩,⟨Z2243,(R Z7624 u111 111),Z2243,Z2243⟩,Z3791,(R Z4940 u90 90)⟩,⟨⟨Z1076,(R Z6761 u111 111),Z1076,Z1076⟩,Z2463,(R Z4110 u124 124),(R Z5095 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5370 u90 90) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z7053,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u57 Z2918 57),(R Z4745 u78 78)⟩,⟨⟨(R u68 Z574 68),Z5530,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1955,Z7302,Z1955,Z1955⟩,Z3570,(R Z4847 u78 78)⟩,⟨⟨(R u95 Z739 95),(R (R Z5769 u106 106) u115 115),(R u95 Z739 95),(R u95 Z739 95)⟩,⟨Z2330,Z7723,Z2330,Z2330⟩,Z3858,Z4967⟩,⟨⟨Z1127,Z6818,Z1127,Z1127⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z4254 u90 90) u91 91),(R Z5169 u124 124)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R Z5397 u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u65 Z1692 65),Z7123,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u64 Z3070 64),(R Z4770 u78 78)⟩,⟨⟨Z619,(R Z5557 u107 107),Z619,Z619⟩,⟨(R (R Z2027 u111 111) u119 119),Z7400,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,Z3675,(R (R (R Z4873 u78 78) u107 107) u124 124)⟩,⟨⟨(R u65 Z840 65),Z5821,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2359,Z7819,Z2359,Z2359⟩,(R (R Z3992 u78 78) u91 91),Z5010⟩,⟨⟨(R u120 Z1224 120),Z6905,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2666,(R Z4362 u91 91),(R Z5220 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5283 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1447,Z6944,Z1447,Z1447⟩,(R u53 Z2758 53),(R (R Z4578 u106 106) u124 124)⟩,⟨⟨(R u68 Z367 68),(R Z5447 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u68 Z1848 68),Z7194,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3353,(R (R (R Z4796 u78 78) u90 90) u124 124)⟩,⟨⟨Z665,(R (R Z5675 u107 107) u115 115),Z665,Z665⟩,⟨Z2157,(R Z7476 u111 111),Z2157,Z2157⟩,Z3738,(R Z4916 u115 115)⟩,⟨⟨(R u68 Z1008 68),Z6721,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2405,(R Z4062 u91 91),(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5329 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1506,Z7010,Z1506,Z1506⟩,(R u53 Z2818 53),(R Z4724 u124 124)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z5483 u91 91) u115 115),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u117 Z1907 117),Z7268,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z3527,(R (R Z4817 u78 78) u107 107)⟩,⟨⟨Z712,(R Z5735 u124 124),Z712,Z712⟩,⟨Z2267,(R Z7640 u111 111),Z2267,Z2267⟩,Z3803,(R (R Z4947 u90 90) u115 115)⟩,⟨⟨Z1103,Z6769,Z1103,Z1103⟩,(R u64 Z2470 64),(R Z4178 u124 124),Z5113⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5375 u90 90) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u127 (R u95 Z1599 95) 127),Z7063,(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩,(R u57 Z2928 57),(R Z4751 u78 78)⟩,⟨⟨(R u68 Z583 68),(R Z5539 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1967,Z7333,Z1967,Z1967⟩,Z3577,(R (R Z4856 u78 78) u124 124)⟩,⟨⟨(R Z753 u111 111),(R (R Z5786 u106 106) u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z7749,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3868,Z4971⟩,⟨⟨(R Z1155 u31 31),Z6834,(R Z1155 u31 31),(R Z1155 u31 31)⟩,Z2560,(R Z4290 u90 90),(R Z5185 u115 115)⟩⟩,⟨⟨⟨Z302,(R (R (R Z5409 u90 90) u115 115) u124 124),Z302,Z302⟩,⟨Z1729,(R Z7134 u111 111),Z1729,Z1729⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4775 u78 78) u107 107)⟩,⟨⟨(R Z646 u78 78),Z5564,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z2055 u56 56),Z7424,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3684,(R (R Z4878 u78 78) u115 115)⟩,⟨⟨Z882,(R (R Z5844 u115 115) u124 124),Z882,Z882⟩,⟨Z2364,Z7833,Z2364,Z2364⟩,(R Z4004 u78 78),(R (R Z5016 u106 106) u115 115)⟩,⟨⟨(R u57 Z1248 57),Z6912,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u120 Z2705 120),(R Z4386 u107 107),Z5227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5255 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1364 u31 31) u59 59),Z6922,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,(R u53 Z2725 53),(R Z4478 u107 107)⟩,⟨⟨Z330,(R (R Z5422 u91 91) u107 107),Z330,Z330⟩,⟨Z1765,(R Z7167 u111 111),Z1765,Z1765⟩,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z4781 u78 78) u124 124)⟩,⟨⟨Z654,(R (R Z5578 u115 115) u124 124),Z654,Z654⟩,⟨(R u120 Z2066 120),Z7438,(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3710,(R Z4887 u78 78)⟩,⟨⟨Z935,Z6125,Z935,Z935⟩,Z2376,(R (R Z4016 u78 78) u107 107),(R (R Z5026 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5296,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1473 u31 31),(R Z6979 u111 111),(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u53 Z2763 53),(R (R Z4612 u107 107) u124 124)⟩,⟨⟨(R u68 Z378 68),(R (R Z5461 u91 91) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u68 Z1860 68),Z7200,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3427,(R (R (R Z4803 u78 78) u91 91) u106 106)⟩,⟨⟨Z670,Z5691,Z670,Z670⟩,⟨Z2196,Z7490,Z2196,Z2196⟩,Z3776,Z4925⟩,⟨⟨(R u53 Z1032 53),Z6738,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2414,Z4080,(R (R Z5078 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5337 u90 90) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1513 32),(R Z7028 u111 111),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u120 Z2904 120),(R Z4737 u78 78)⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5500 u91 91) u115 115) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u117 Z1917 117),(R Z7287 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z3539,(R Z4824 u78 78)⟩,⟨⟨Z723,(R (R (R Z5756 u106 106) u107 107) u115 115),Z723,Z723⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7694 u111 111),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3833,(R Z4955 u91 91)⟩,⟨⟨Z1113,Z6781,Z1113,Z1113⟩,Z2493,(R Z4218 u107 107),(R Z5149 u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5385 u90 90) u107 107) u115 115),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z7072,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,(R u57 Z2951 57),(R (R Z4759 u78 78) u107 107)⟩,⟨⟨(R u68 Z592 68),(R (R Z5546 u106 106) u115 115),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1984,Z7356,Z1984,Z1984⟩,Z3593,(R (R Z4862 u78 78) u106 106)⟩,⟨⟨Z791,(R Z5796 u107 107),Z791,Z791⟩,⟨Z2352,(R Z7760 u111 111),Z2352,Z2352⟩,Z3878,Z4994⟩,⟨⟨(R u95 Z1169 95),(R Z6878 u111 111),(R u95 Z1169 95),(R u95 Z1169 95)⟩,(R (R Z2607 u113 113) u122 122),(R Z4322 u91 91),(R Z5201 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5269 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1398,Z6934,Z1398,Z1398⟩,(R u53 Z2735 53),(R Z4542 u124 124)⟩,⟨⟨(R u4 Z339 4),(R (R Z5426 u91 91) u115 115),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1815 u107 107) u115 115),Z7181,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R u64 (R u32 Z3280 32) 64),(R (R Z4787 u78 78) u90 90)⟩,⟨⟨Z658,(R Z5660 u124 124),Z658,Z658⟩,⟨(R u120 Z2076 120),Z7442,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3719,Z4904⟩,⟨⟨(R (R Z968 u91 91) u115 115),Z6493,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,(R (R Z2396 u78 78) u106 106),(R (R Z4029 u78 78) u115 115),Z5034⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5316 u90 90) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z6989 u111 111),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u120 (R u117 Z2783 117) 120),Z4668⟩,⟨⟨(R u65 Z424 65),(R (R Z5466 u91 91) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1871,Z7241,Z1871,Z1871⟩,Z3456,(R (R Z4807 u78 78) u91 91)⟩,⟨⟨Z676,(R (R Z5708 u106 106) u107 107),Z676,Z676⟩,⟨(R Z2212 u59 59),Z7586,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3784,(R Z4934 u124 124)⟩,⟨⟨(R u117 Z1058 117),Z6749,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u64 Z2457 64),Z4092,(R (R Z5085 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5355 u90 90),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1535,Z7043,Z1535,Z1535⟩,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R Z4742 u78 78) u107 107)⟩,⟨⟨(R u4 Z548 4),(R Z5523 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1948,Z7297,Z1948,Z1948⟩,Z3566,(R Z4842 u78 78)⟩,⟨⟨Z733,(R (R Z5763 u106 106) u115 115),Z733,Z733⟩,⟨Z2319,Z7713,Z2319,Z2319⟩,Z3840,(R Z4959 u91 91)⟩,⟨⟨Z1120,Z6789,Z1120,Z1120⟩,(R (R Z2503 u111 111) u128 128),(R Z4242 u124 124),(R Z5158 u107 107)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5392 u90 90) u115 115),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z7107,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,(R u57 Z2956 57),(R Z4766 u78 78)⟩,⟨⟨Z609,(R Z5552 u107 107),Z609,Z609⟩,⟨Z2003,Z7372,Z2003,Z2003⟩,Z3617,(R (R Z4868 u78 78) u107 107)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5809 u107 107) u115 115),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z2356,(R Z7800 u111 111),Z2356,Z2356⟩,(R Z3984 u78 78),Z5000⟩,⟨⟨Z1211,(R Z6898 u111 111),Z1211,Z1211⟩,(R Z2634 u59 59),(R Z4342 u91 91),(R (R Z5212 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5277 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),Z6941,(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,(R u117 Z2751 117),(R Z4558 u106 106)⟩,⟨⟨(R u68 Z361 68),(R (R Z5444 u91 91) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u4 Z1827 4),Z7190,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3337,(R (R Z4791 u78 78) u90 90)⟩,⟨⟨Z662,(R Z5670 u106 106),Z662,Z662⟩,⟨(R u57 Z2095 57),(R Z7471 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3733,Z4910⟩,⟨⟨(R u68 Z999 68),Z6551,(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2400 u78 78) u106 106),(R Z4044 u78 78),Z5045⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5320 u90 90) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1503 32),Z6997,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u117 Z2787 117),(R Z4702 u115 115)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5478 u91 91) u107 107) u124 124),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u117 Z1900 117),Z7252,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3467,(R Z4814 u78 78)⟩,⟨⟨Z707,(R (R Z5722 u107 107) u124 124),Z707,Z707⟩,⟨Z2245,Z7633,Z2245,Z2245⟩,Z3792,(R (R Z4942 u90 90) u106 106)⟩,⟨⟨Z1088,Z6764,Z1088,Z1088⟩,(R u64 Z2464 64),(R Z4112 u124 124),(R (R Z5099 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5371 u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z7055,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,(R u57 Z2925 57),(R (R Z4746 u78 78) u115 115)⟩,⟨⟨(R u68 Z577 68),(R Z5532 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1959,Z7303,Z1959,Z1959⟩,Z3572,(R (R Z4849 u78 78) u106 106)⟩,⟨⟨(R u95 Z743 95),(R (R Z5771 u106 106) u124 124),(R u95 Z743 95),(R u95 Z743 95)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),(R Z7724 u111 111),(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3859,Z4968⟩,⟨⟨Z1135,(R Z6826 u111 111),Z1135,Z1135⟩,(R u57 (R u53 Z2518 53) 57),(R Z4258 u90 90),(R Z5175 u124 124)⟩⟩,⟨⟨⟨(R Z279 u78 78),(R (R Z5400 u90 90) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u65 Z1698 65),Z7124,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u64 Z3071 64),(R Z4772 u78 78)⟩,⟨⟨Z641,Z5559,Z641,Z641⟩,⟨(R (R Z2028 u111 111) u119 119),Z7418,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,Z3677,(R (R Z4874 u78 78) u107 107)⟩,⟨⟨(R u65 Z849 65),(R (R Z5829 u115 115) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2360,Z7823,Z2360,Z2360⟩,(R Z3994 u78 78),(R (R Z5012 u106 106) u107 107)⟩,⟨⟨(R Z1229 u96 96),Z6906,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2668,(R Z4364 u91 91),Z5224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5285,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1469 u31 31),Z6960,(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u53 Z2759 53),(R (R Z4580 u106 106) u124 124)⟩,⟨⟨(R u68 Z371 68),(R (R Z5451 u91 91) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u68 Z1851 68),Z7195,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3355,(R (R Z4797 u78 78) u90 90)⟩,⟨⟨Z666,(R (R Z5677 u107 107) u124 124),Z666,Z666⟩,⟨Z2159,Z7479,Z2159,Z2159⟩,Z3739,(R Z4918 u124 124)⟩,⟨⟨(R u68 Z1012 68),Z6732,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2406,(R Z4064 u91 91),(R Z5070 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5331 u90 90) u107 107),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1509,Z7012,Z1509,Z1509⟩,(R u53 Z2819 53),(R Z4733 u78 78)⟩,⟨⟨Z493,(R (R Z5485 u91 91) u124 124),Z493,Z493⟩,⟨(R u117 Z1909 117),Z7274,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3528,(R Z4818 u78 78)⟩,⟨⟨Z714,(R (R Z5744 u115 115) u124 124),Z714,Z714⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z7641,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,Z3806,(R (R Z4949 u90 90) u124 124)⟩,⟨⟨Z1104,Z6774,Z1104,Z1104⟩,(R u64 Z2471 64),Z4182,(R Z5128 u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5379 u90 90) u106 106) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R u95 (R Z1600 u91 91) 95) u96 96),Z7064,(R (R u95 (R Z1600 u91 91) 95) u96 96),(R (R u95 (R Z1600 u91 91) 95) u96 96)⟩,(R (R u57 Z2929 57) u59 59),(R (R Z4752 u78 78) u90 90)⟩,⟨⟨(R u68 Z586 68),Z5540,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1970,Z7343,Z1970,Z1970⟩,Z3578,(R Z4857 u78 78)⟩,⟨⟨(R u32 Z761 32),(R Z5789 u107 107),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z2348,Z7750,Z2348,Z2348⟩,Z3873,(R Z4976 u124 124)⟩,⟨⟨(R u95 Z1157 95),Z6843,(R u95 Z1157 95),(R u95 Z1157 95)⟩,Z2576,(R (R Z4302 u90 90) u124 124),(R Z5190 u124 124)⟩⟩,⟨⟨⟨Z303,(R (R Z5410 u90 90) u115 115),Z303,Z303⟩,⟨Z1744,Z7147,Z1744,Z1744⟩,(R u57 (R u53 Z3123 53) 57),(R Z4776 u78 78)⟩,⟨⟨(R Z647 u78 78),Z5566,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z2058,Z7429,Z2058,Z2058⟩,Z3686,(R (R Z4880 u78 78) u124 124)⟩,⟨⟨Z897,(R Z5845 u115 115),Z897,Z897⟩,⟨Z2365,(R Z7834 u111 111),Z2365,Z2365⟩,(R Z4008 u78 78),(R (R Z5018 u106 106) u124 124)⟩,⟨⟨Z1310,Z6913,Z1310,Z1310⟩,(R (R Z2716 u115 115) u124 124),Z4398,Z5229⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5256,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1366 u31 31) u59 59),Z6924,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,(R u53 Z2729 53),(R Z4502 u124 124)⟩,⟨⟨Z332,(R Z5423 u91 91),Z332,Z332⟩,⟨Z1782,Z7173,Z1782,Z1782⟩,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4782 u78 78)⟩,⟨⟨Z655,(R Z5579 u115 115),Z655,Z655⟩,⟨(R u120 Z2068 120),Z7439,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3713,(R (R (R Z4895 u78 78) u115 115) u124 124)⟩,⟨⟨Z938,Z6129,Z938,Z938⟩,Z2377,(R Z4020 u78 78),(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5304 u115 115) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u95 Z1475 95),Z6982,(R u95 Z1475 95),(R u95 Z1475 95)⟩,(R u120 (R u117 Z2780 117) 120),(R Z4616 u107 107)⟩,⟨⟨(R u1 Z389 1),(R Z5462 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u68 Z1862 68),(R Z7224 u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3451,(R (R (R Z4804 u78 78) u91 91) u107 107)⟩,⟨⟨Z671,(R (R Z5699 u115 115) u124 124),Z671,Z671⟩,⟨Z2198,Z7501,Z2198,Z2198⟩,Z3778,Z4926⟩,⟨⟨(R u53 Z1038 53),Z6743,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2416,(R Z4082 u106 106),(R (R Z5079 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5338 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1514 32),(R Z7031 u111 111),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z4739 u78 78)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z5501 u91 91) u115 115),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1919,(R Z7290 u111 111),Z1919,Z1919⟩,Z3540,(R (R Z4839 u78 78) u106 106)⟩,⟨⟨(R Z728 u31 31),(R (R (R Z5758 u106 106) u107 107) u124 124),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨Z2295,Z7707,Z2295,Z2295⟩,Z3835,(R (R Z4956 u91 91) u106 106)⟩,⟨⟨Z1116,Z6782,Z1116,Z1116⟩,Z2495,Z4222,(R Z5150 u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5387 u90 90) u107 107) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z7077,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,(R u57 Z2952 57),(R Z4760 u78 78)⟩,⟨⟨Z599,(R (R Z5548 u106 106) u124 124),Z599,Z599⟩,⟨Z1986,Z7357,Z1986,Z1986⟩,Z3594,(R (R (R Z4863 u78 78) u106 106) u115 115)⟩,⟨⟨Z793,(R (R Z5799 u107 107) u124 124),Z793,Z793⟩,⟨Z2353,(R Z7763 u111 111),Z2353,Z2353⟩,Z3881,Z4995⟩,⟨⟨(R Z1178 u119 119),Z6885,(R Z1178 u119 119),(R Z1178 u119 119)⟩,(R (R Z2608 u113 113) u122 122),(R (R Z4330 u91 91) u106 106),(R (R Z5205 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5270 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1401 32),Z6935,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u53 Z2736 53),Z4548⟩,⟨⟨(R u4 Z340 4),(R (R Z5428 u91 91) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1816 u107 107) u115 115),Z7183,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R u64 (R u32 Z3283 32) 64),(R (R Z4788 u78 78) u90 90)⟩,⟨⟨Z659,(R (R Z5663 u106 106) u107 107),Z659,Z659⟩,⟨Z2078,Z7448,Z2078,Z2078⟩,Z3721,(R Z4905 u90 90)⟩,⟨⟨(R (R Z969 u91 91) u115 115),Z6513,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,(R (R Z2397 u78 78) u106 106),(R (R Z4031 u78 78) u115 115),(R Z5039 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1500,Z6994,Z1500,Z1500⟩,(R u117 Z2784 117),(R Z4682 u124 124)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R (R Z5470 u91 91) u106 106) u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u53 Z1874 53),Z7243,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3458,(R (R (R Z4808 u78 78) u91 91) u115 115)⟩,⟨⟨Z678,(R Z5709 u106 106),Z678,Z678⟩,⟨(R Z2215 u59 59),Z7590,(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3786,Z4935⟩,⟨⟨(R u117 Z1064 117),Z6754,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u64 Z2460 64),Z4096,(R (R Z5092 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5356 u90 90),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z7046,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,(R u57 Z2916 57),(R Z4743 u78 78)⟩,⟨⟨(R u4 Z554 4),Z5525,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1949,Z7299,Z1949,Z1949⟩,Z3568,(R (R Z4844 u78 78) u115 115)⟩,⟨⟨(R u95 Z734 95),(R (R Z5765 u106 106) u124 124),(R u95 Z734 95),(R u95 Z734 95)⟩,⟨Z2320,(R Z7715 u111 111),Z2320,Z2320⟩,Z3841,(R (R Z4963 u91 91) u124 124)⟩,⟨⟨Z1122,(R Z6790 u111 111),Z1122,Z1122⟩,(R (R Z2504 u111 111) u128 128),Z4246,(R (R Z5162 u107 107) u124 124)⟩⟩,⟨⟨⟨Z248,(R (R Z5394 u90 90) u124 124),Z248,Z248⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z7115 u111 111),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,(R u64 Z3063 64),(R (R Z4768 u78 78) u90 90)⟩,⟨⟨Z615,(R (R Z5554 u107 107) u115 115),Z615,Z615⟩,⟨Z2007,Z7388,Z2007,Z2007⟩,Z3620,(R (R Z4869 u78 78) u107 107)⟩,⟨⟨(R Z809 u96 96),(R (R Z5814 u107 107) u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2357,(R Z7805 u111 111),Z2357,Z2357⟩,(R (R Z3986 u78 78) u90 90),(R Z5007 u115 115)⟩,⟨⟨(R u120 Z1212 120),Z6901,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R Z2635 u59 59),(R Z4346 u91 91),(R Z5214 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5278 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6942,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R (R (R u117 (R Z2752 u113 113) 117) u119 119) u125 125),(R Z4566 u106 106)⟩,⟨⟨(R u68 Z365 68),(R (R Z5445 u91 91) u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u4 Z1828 4),Z7191,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3339,(R (R Z4792 u78 78) u90 90)⟩,⟨⟨Z663,(R Z5672 u107 107),Z663,Z663⟩,⟨Z2151,Z7474,Z2151,Z2151⟩,Z3735,(R Z4911 u106 106)⟩,⟨⟨(R u68 Z1002 68),Z6716,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2402,Z4052,(R (R Z5048 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5324 u90 90) u91 91) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1504 32),(R Z6998 u111 111),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u117 Z2788 117),(R Z4704 u115 115)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5479 u91 91) u107 107),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u117 Z1903 117),Z7253,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3501,(R Z4815 u78 78)⟩,⟨⟨Z709,(R Z5723 u107 107),Z709,Z709⟩,⟨Z2248,Z7635,Z2248,Z2248⟩,Z3794,(R Z4944 u90 90)⟩,⟨⟨Z1098,Z6766,Z1098,Z1098⟩,(R u64 Z2466 64),Z4116,Z5108⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z7057,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,(R u57 Z2926 57),(R (R Z4748 u78 78) u124 124)⟩,⟨⟨(R u68 Z580 68),(R Z5533 u107 107),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1961,(R Z7304 u111 111),Z1961,Z1961⟩,Z3574,(R Z4851 u78 78)⟩,⟨⟨(R u95 Z745 95),(R Z5772 u106 106),(R u95 Z745 95),(R u95 Z745 95)⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),(R Z7727 u111 111),(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3860,(R Z4969 u106 106)⟩,⟨⟨(R Z1151 u31 31),Z6829,(R Z1151 u31 31),(R Z1151 u31 31)⟩,(R u57 (R u53 Z2524 53) 57),(R Z4266 u90 90),Z5176⟩⟩,⟨⟨⟨(R Z280 u78 78),(R Z5401 u90 90),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1712,Z7132,Z1712,Z1712⟩,(R Z3076 u59 59),(R Z4773 u78 78)⟩,⟨⟨Z644,(R Z5561 u115 115),Z644,Z644⟩,⟨Z2030,(R Z7420 u111 111),Z2030,Z2030⟩,Z3682,(R Z4876 u78 78)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z5830 u115 115),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z2361,(R Z7824 u111 111),Z2361,Z2361⟩,(R Z3996 u78 78),(R Z5013 u106 106)⟩,⟨⟨(R u57 Z1239 57),Z6907,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2689 u56 56),(R Z4382 u106 106),(R Z5225 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5289 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1470 u31 31),Z6961,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u53 Z2760 53),(R Z4590 u107 107)⟩,⟨⟨(R u68 Z372 68),(R (R Z5454 u91 91) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u68 Z1853 68),Z7197,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3385,(R (R Z4799 u78 78) u91 91)⟩,⟨⟨Z667,(R Z5678 u107 107),Z667,Z667⟩,⟨Z2161,(R Z7480 u111 111),Z2161,Z2161⟩,Z3741,Z4919⟩,⟨⟨(R u68 Z1015 68),Z6733,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2408,Z4066,Z5071⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5332 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1510,(R Z7013 u111 111),Z1510,Z1510⟩,(R u53 Z2822 53),(R Z4734 u78 78)⟩,⟨⟨Z512,(R (R Z5491 u91 91) u124 124),Z512,Z512⟩,⟨(R u117 Z1911 117),(R Z7275 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3530,(R Z4819 u78 78)⟩,⟨⟨Z716,(R Z5750 u124 124),Z716,Z716⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),Z7690,(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,Z3809,(R Z4950 u90 90)⟩,⟨⟨Z1105,Z6775,Z1105,Z1105⟩,(R u64 Z2473 64),Z4184,(R Z5129 u107 107)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5380 u90 90) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1617 32),(R Z7065 u111 111),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u57 Z2948 57),(R (R Z4753 u78 78) u91 91)⟩,⟨⟨(R u68 Z587 68),(R (R Z5542 u106 106) u107 107),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1973,Z7348,Z1973,Z1973⟩,Z3579,(R (R (R Z4859 u78 78) u106 106) u107 107)⟩,⟨⟨Z762,(R (R Z5791 u107 107) u115 115),Z762,Z762⟩,⟨Z2349,(R Z7751 u111 111),Z2349,Z2349⟩,Z3874,Z4977⟩,⟨⟨Z1158,Z6844,Z1158,Z1158⟩,Z2581,(R (R Z4304 u90 90) u124 124),(R (R Z5193 u90 90) u91 91)⟩⟩,⟨⟨⟨Z317,(R (R Z5415 u90 90) u124 124),Z317,Z317⟩,⟨(R Z1760 u106 106),Z7148,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z3158,(R Z4777 u78 78)⟩,⟨⟨(R Z648 u78 78),(R Z5567 u115 115),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u120 Z2059 120),(R Z7431 u111 111),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3691,(R Z4881 u78 78)⟩,⟨⟨(R Z911 u90 90),(R Z5860 u124 124),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2366,(R Z7837 u111 111),Z2366,Z2366⟩,(R (R Z4010 u78 78) u106 106),(R Z5019 u106 106)⟩,⟨⟨Z1311,(R Z6914 u111 111),Z1311,Z1311⟩,(R u53 Z2722 53),(R Z4410 u124 124),(R Z5232 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16425 ok16425)
