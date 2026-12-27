import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s30086 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3326217) (lf 155659) (lf 155659)) (node (lf 1035923583082487970) (lf 139654083887216) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 104465954111648) (lf 7674701296663068655630) (lf 104465954111648) (lf 104465954111648)) (lf 134705812644037)) (node (node (lf 96217938927759) (lf 3547567) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994343) (lf 8412724216084984234060) (lf 34637904994343) (lf 34637904994343)) (node (lf 99739700883462732043010058) (lf 7969849206241004863510) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 909387)) (node (node (lf 14429708439) (lf 3408249) (lf 14429708439) (lf 14429708439)) (node (lf 64325524299797) (lf 1022431474555158548) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085573321) (lf 103365233573926) (lf 123709085573321) (lf 123709085573321)) (lf 62129454063665)) (node (node (lf 10805829775) (lf 125356808634426) (lf 10805829775) (lf 10805829775)) (node (lf 94905178115550791936065562) (lf 16846028880) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1008925627905540248) (lf 7986798679))) (node (node (node (lf 598033) (lf 3326229) (lf 598033) (lf 598033)) (node (lf 12416524453) (lf 9150620975343705309214) (lf 12416524453) (lf 12416524453)) (node (lf 125907840311491) (lf 84672327663636) (lf 125907840311491) (lf 125907840311491)) (lf 135805726941351)) (node (node (lf 3288604689) (lf 3178833) (lf 3288604689) (lf 3288604689)) (node (lf 105015105904783) (lf 131956025983066) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082885) (lf 90170288537626) (lf 114912724082885) (lf 114912724082885)) (lf 2056395)) (node (node (lf 14563877015) (lf 3473791) (lf 14563877015) (lf 14563877015)) (node (lf 9002857884217955877012) (lf 1022435873004388378) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8855446076609906933904) (lf 104465953177656) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1085498367650955440)) (node (node (lf 1297054836638023696) (lf 139651667968076) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 68723570810925) (lf 7969714092754625363980) (lf 68723570810925) (lf 68723570810925)) (lf 15101288655) (lf 13872496543863466033208))) (node (node (node (lf 9597722763) (lf 3326241) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 8855419035764380090414) (lf 12550758539) (lf 12550758539)) (node (lf 127007486173379) (lf 103364025614356) (lf 127007486173379) (lf 127007486173379)) (lf 66528037642341)) (node (node (lf 1812111379) (lf 3473755) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795094032) (lf 8486529217773582450784) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12322920480632667160590) (lf 90170691190816) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16980517101)) (node (node (lf 120407194820747) (lf 138549069316126) (lf 120407194820747) (lf 120407194820747)) (node (lf 855785096216887446) (lf 1022420480646676518) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12618104419557713788998) (lf 127556503011396) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2007251)) (node (node (lf 11476967587) (lf 1966192) (lf 11476967587) (lf 11476967587)) (node (lf 1564859) (lf 5903624714399380570126) (lf 1564859) (lf 1564859)) (lf 14430101663) (lf 1040507))) (node (node (node (lf 1207006484530069517) (lf 3309873) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 103915728511141) (lf 131953878499386) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973352521) (lf 6789122477532624715798) (lf 5973352521) (lf 5973352521)) (lf 136905372803301)) (node (node (lf 151736094490645) (lf 3359083) (lf 151736094490645) (lf 151736094490645)) (node (lf 3959857203) (lf 1022408384273760268) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 8560226086891635212320) (lf 1712209) (lf 1712209)) (lf 7449927727)) (node (node (lf 34636831121423) (lf 138550143057966) (lf 34636831121423) (lf 34636831121423)) (node (lf 1515689) (lf 1022431477239513148) (lf 1515689) (lf 1515689)) (lf 66526963769431) (lf 8121131061)) (node (node (lf 1026915284316102818) (lf 139652607492186) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 17114325151) (lf 84671925010446) (lf 17114325151) (lf 17114325151)) (lf 15101272225) (lf 14093884496544902529086)))) (node (node (node (node (lf 548883) (lf 3260685) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 6862963501421172195358) (lf 3825541159) (lf 3825541159)) (node (lf 5033730115) (lf 107761669537806) (lf 5033730115) (lf 5033730115)) (lf 9003074085041039229124)) (node (node (lf 927828394321764490) (lf 3260741) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 91277957943850287122169894) (lf 131955220676686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 108861718052886) (lf 13758980235) (lf 13758980235)) (lf 109412288176133264657432618)) (node (node (lf 2214797335) (lf 3219847) (lf 2214797335) (lf 2214797335)) (node (lf 101716973740181) (lf 1022401787874983958) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178595473) (lf 118758396592166) (lf 132505178595473) (lf 132505178595473)) (lf 13577312605488242360368)) (node (node (lf 10671579287) (lf 138550948364346) (lf 10671579287) (lf 10671579287)) (node (lf 103916399648923) (lf 15570108515) (lf 103916399648923) (lf 103916399648923)) (lf 1117015867454455960) (lf 2040055))) (node (node (node (lf 1384593) (lf 3277079) (lf 1384593) (lf 1384593)) (node (lf 15637881001) (lf 102266124582956) (lf 15637881001) (lf 15637881001)) (node (lf 125357748953282) (lf 7969714097152671875092) (lf 125357748953282) (lf 125357748953282)) (lf 8781695141208057757862)) (node (node (lf 10805715087) (lf 3342673) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651750) (lf 138553498501216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 101165404979226) (lf 130306155323533) (lf 130306155323533)) (lf 1941613)) (node (node (lf 12416458905) (lf 95668115193886) (lf 12416458905) (lf 12416458905)) (node (lf 12416606359) (lf 1022431475360464928) (lf 12416606359) (lf 12416606359)) (node (lf 5839151123) (lf 127555697705016) (lf 5839151123) (lf 5839151123)) (lf 958547)) (node (node (lf 10625756950164884619280) (lf 123159127523406) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139100906021037) (lf 7674638245168773726220) (lf 139100906021037) (lf 139100906021037)) (lf 17114603735) (lf 136905641238745))) (node (node (node (lf 10403045515) (lf 3260709) (lf 10403045515) (lf 10403045515)) (node (lf 26941055131661) (lf 9371783757939645825076) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035941177416278210) (lf 118757188632596) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 66527500738601)) (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (node (lf 11879702697) (lf 9298194964217533874272) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967751) (lf 6936804522011184791584) (lf 131405666967751) (lf 131405666967751)) (lf 15906676941)) (node (node (lf 837756402512576650) (lf 112161729380396) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1107989974287171734) (lf 16845684774) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14564384979) (lf 8560262142076933308496) (lf 14564384979) (lf 14564384979)) (lf 2023635)) (node (node (lf 1351717) (lf 119861129461846) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 6493929531958414721038) (lf 1564847) (lf 1564847)) (lf 1008926177661403294) (lf 2089211))) (node (node (node (lf 94567664820362) (lf 3178809) (lf 94567664820362) (lf 94567664820362)) (node (lf 130304007577741) (lf 9372080998813587701818) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399367) (lf 7969714098252183502870) (lf 14027399367) (lf 14027399367)) (lf 136905372803273)) (node (node (lf 12080816274) (lf 3285391) (lf 12080816274) (lf 12080816274)) (node (lf 12148170915) (lf 1022431474018287628) (lf 12148170915) (lf 12148170915)) (node (lf 53331750412361) (lf 127554087092256) (lf 53331750412361) (lf 53331750412361)) (lf 16175194343)) (node (node (lf 34636696838159) (lf 1474612) (lf 34636696838159) (lf 34636696838159)) (node (lf 12416622761) (lf 12751495230) (lf 12416622761) (lf 12416622761)) (lf 12691792317210438467608) (lf 16980582645)) (node (node (lf 1368103) (lf 139653010145376) (lf 1368103) (lf 1368103)) (node (lf 12819341473) (lf 7231844330904412749838) (lf 12819341473) (lf 12819341473)) (lf 827491) (lf 17114718399)))) (node (node (node (node (lf 1335435) (lf 3244303) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 6862999530218191224862) (lf 3825606697) (lf 3825606697)) (node (lf 13624729795) (lf 118756785979406) (lf 13624729795) (lf 13624729795)) (lf 1892455)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (node (lf 97318524510351) (lf 8412724217184495861838) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698504387) (lf 6493974574551758274586) (lf 14698504387) (lf 14698504387)) (lf 1941707)) (node (node (lf 3825410069) (lf 3441021) (lf 3825410069) (lf 3825410069)) (node (lf 134702859493557) (lf 1022431474689376278) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556881) (lf 104465416306736) (lf 123709085556881) (lf 123709085556881)) (lf 132507191877809)) (node (node (lf 105014031999119) (lf 117661435084876) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150620029082) (lf 7674485122781442850828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14698504347) (lf 16577781975))) (node (node (node (lf 1646761) (lf 3195163) (lf 1646761) (lf 1646761)) (node (lf 11745468587) (lf 131952938975276) (lf 11745468587) (lf 11745468587)) (node (lf 56630687899719) (lf 90169885884436) (lf 56630687899719) (lf 56630687899719)) (lf 62129454243941)) (node (node (lf 11879456909) (lf 3178841) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697804) (lf 104463939911706) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7584194605)) (node (node (lf 1269787) (lf 113260301500446) (lf 1269787) (lf 1269787)) (node (lf 16577405079) (lf 1022408385884373028) (lf 16577405079) (lf 16577405079)) (node (lf 14698569923) (lf 114361826410556) (lf 14698569923) (lf 14698569923)) (lf 974899)) (node (node (lf 15100813471) (lf 136353267253326) (lf 15100813471) (lf 15100813471)) (node (lf 139100905971885) (lf 104463000387596) (lf 139100905971885) (lf 139100905971885)) (lf 17114603679) (lf 1121531563521933528))) (node (node (node (lf 13624369291) (lf 3375405) (lf 13624369291) (lf 13624369291)) (node (lf 33538124849165) (lf 9298167918430513791028) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 6789095455934860443670) (lf 1646665) (lf 1646665)) (lf 132506789404901)) (node (node (lf 14161207443) (lf 3424613) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833321) (lf 9298276031209849946212) (lf 132503030833321) (lf 132503030833321)) (node (lf 131405666967695) (lf 103364830920736) (lf 131405666967695) (lf 131405666967695)) (lf 15906480301)) (node (node (lf 981886983751221386) (lf 125355869110316) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 66524279119897) (lf 15235153968) (lf 66524279119897) (lf 66524279119897)) (lf 14564384919) (lf 2056371)) (node (node (lf 10773348923201055662114) (lf 138552827412566) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 17114325167) (lf 7674521152677973508110) (lf 17114325167) (lf 17114325167)) (lf 1144034166482518174) (lf 14020088513050675347516))) (node (node (node (lf 112161729937549) (lf 3309881) (lf 112161729937549) (lf 112161729937549)) (node (lf 6936768500368374268044) (lf 119860458373196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270277) (lf 6936714444521079078934) (lf 14564270277) (lf 14564270277)) (lf 8855486620552901755048)) (node (node (lf 10256777031044749778962) (lf 3457393) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1466515) (lf 1022399588314824718) (lf 1466515) (lf 1466515)) (node (lf 62128917192781) (lf 101166076067876) (lf 62128917192781) (lf 62128917192781)) (lf 17114718439)) (node (node (lf 88521357615255) (lf 126455917625396) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622809) (lf 1022431477910601798) (lf 16711622809) (lf 16711622809)) (lf 123709622509769) (lf 16980549813)) (node (node (lf 1324114368224616482) (lf 138553766936676) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 12685090993) (lf 90169483231246) (lf 12685090993) (lf 12685090993)) (lf 1859779) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 3195157) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 131951999451166) (lf 11879653543) (lf 11879653543)) (node (lf 1459208065542299714) (lf 6789077440436839301140) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 108203214782563297027211302)) (node (node (lf 5435957263) (lf 3457357) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155279) (lf 131955757547606) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388872717) (lf 7674566195271317061658) (lf 44535388872717) (lf 44535388872717)) (lf 1958091)) (node (node (lf 5973155865) (lf 3359103) (lf 5973155865) (lf 5973155865)) (node (lf 6936804533563976614036) (lf 1022407285701640218) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8855446076609906966728) (lf 118759067680816) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1085498367919587536)) (node (node (lf 7010483411371519295630) (lf 126457528238156) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548349) (lf 7674539165976971395084) (lf 1548349) (lf 1548349)) (lf 8389353549) (lf 66528305946681))) (node (node (node (lf 1812045835) (lf 3178785) (lf 1812045835) (lf 1812045835)) (node (lf 11745452195) (lf 112161863598126) (lf 11745452195) (lf 11745452195)) (node (lf 12027736550504451858498) (lf 7969822183543728963604) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 62129454243913)) (node (node (lf 14027202705) (lf 3342681) (lf 14027202705) (lf 14027202705)) (node (lf 62125695688721) (lf 9298167939321234718810) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523106831) (lf 127553684439066) (lf 44535523106831) (lf 44535523106831)) (lf 8389501005)) (node (node (lf 10404368998033136959498) (lf 123155906297886) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819161239) (lf 1022431475628900388) (lf 12819161239) (lf 12819161239)) (node (lf 48934106587207) (lf 114361960628286) (lf 48934106587207) (lf 48934106587207)) (lf 111830139851395718072385586)) (node (node (lf 1335331) (lf 1785946) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 118756651761676) (lf 69823216705583) (lf 69823216705583)) (lf 17114554575) (lf 1121531562716496056))) (node (node (node (lf 42334217707533) (lf 3457327) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292645) (lf 113262180548666) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028807) (lf 7969687076654419230742) (lf 7047028807) (lf 7047028807)) (lf 132506789404873)) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (node (lf 16174686377) (lf 1022398488668962828) (lf 16174686377) (lf 16174686377)) (node (lf 16040714439) (lf 104464342564896) (lf 16040714439) (lf 16040714439)) (lf 7584211023)) (node (node (lf 18144022454287) (lf 138550008840236) (lf 18144022454287) (lf 18144022454287)) (node (lf 1405189058262794264) (lf 1022435875017654328) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 16577650839) (lf 9224480056518695862450)) (node (node (lf 99517413531813) (lf 126458467762266) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 6789095451536813932558) (lf 17114325179) (lf 17114325179)) (lf 6510223393) (lf 139105000063164))) (node (node (node (lf 43433863667727) (lf 3473723) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 131955086458956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638143177) (lf 96767089967126) (lf 15638143177) (lf 15638143177)) (lf 909421)) (node (node (lf 14429659287) (lf 3424627) (lf 14429659287) (lf 14429659287)) (node (lf 33538930286629) (lf 16845488142) (lf 33538930286629) (lf 33538930286629)) (node (lf 101553901350691461164236816) (lf 114360215797796) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 17114718383)) (node (node (lf 88521357582479) (lf 139650057355316) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064487963) (lf 1022435876628267088) (lf 33539064487963) (lf 33539064487963)) (lf 136903762043033) (lf 8121147495)) (node (node (lf 11745419427) (lf 138553901154406) (lf 11745419427) (lf 11745419427)) (node (lf 855787295642878112) (lf 101164599672846) (lf 855787295642878112) (lf 855787295642878112)) (lf 107598678076773038304280644) (lf 3211529))))) (node (node (node (node (node (lf 286731) (lf 3178765) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 138555109113976) (lf 1384489) (lf 1384489)) (node (lf 103366442483872) (lf 7969849201842958352398) (lf 103366442483872) (lf 103366442483872)) (lf 134705812644005)) (node (node (lf 113810124955787) (lf 3178821) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189316623) (lf 9371954907919625748556) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893214411) (lf 8560145016600784257046) (lf 13893214411) (lf 13893214411)) (lf 909355)) (node (node (lf 963857191877664914) (lf 3424633) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 93091568025198314593337380) (lf 1044959918052671508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178595529) (lf 104464745218086) (lf 132505178595529) (lf 132505178595529)) (lf 13577312605488510992464)) (node (node (lf 12819112095) (lf 126456320278586) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124557991190806554) (lf 1044959922616074328) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1117015867454570648) (lf 17114800375))) (node (node (node (lf 598057) (lf 3162391) (lf 598057) (lf 598057)) (node (lf 15637749925) (lf 9297942734051098345516) (lf 15637749925) (lf 15637749925)) (node (lf 125907840344261) (lf 6051252713483388846100) (lf 125907840344261) (lf 125907840344261)) (lf 131407143297191)) (node (node (lf 5436088337) (lf 3211601) (lf 5436088337) (lf 5436088337)) (node (lf 105015105872015) (lf 138553095848026) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082829) (lf 91269800181786) (lf 114912724082829) (lf 114912724082829)) (lf 2056363)) (node (node (lf 10805780629) (lf 3506559) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424645268) (lf 1044959918455324698) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8855446076609772716176) (lf 108863999754296) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1085497268139327664)) (node (node (lf 10625756950164884619280) (lf 1687630) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12685107381) (lf 87970325725196) (lf 12685107381) (lf 12685107381)) (lf 17114603739) (lf 136905775456473))) (node (node (node (lf 10403029131) (lf 3178789) (lf 10403029131) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 9298167915131978907694) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023044291) (lf 104463537258516) (lf 127008023044291) (lf 127008023044291)) (lf 62129454227529)) (node (node (lf 1812127763) (lf 3539291) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914660876304) (lf 8855464099248444571744) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14027448523) (lf 91270202834976) (lf 14027448523) (lf 14027448523)) (lf 16175177933)) (node (node (lf 120409073901723) (lf 139648580960286) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107989974287270054) (lf 1022421580158320678) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12618104419557713788950) (lf 114362497499206) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2007219)) (node (node (lf 12013838499) (lf 2031736) (lf 12013838499) (lf 12013838499)) (node (lf 12819325103) (lf 81373390077966) (lf 12819325103) (lf 12819325103)) (lf 17114521759) (lf 1007707))) (node (node (node (lf 95117487743115) (lf 3375413) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390243469) (lf 138550948364346) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094345) (lf 7010483406417541988374) (lf 7047094345) (lf 7047094345)) (lf 132506789388489)) (node (node (lf 98966248267922) (lf 3391851) (lf 98966248267922) (lf 98966248267922)) (node (lf 3959840803) (lf 1022420478901846028) (lf 3959840803) (lf 3959840803)) (node (lf 44535523156041) (lf 114359947362336) (lf 44535523156041) (lf 44535523156041)) (lf 8523735119)) (node (node (lf 17044242358287) (lf 102266661453876) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515673) (lf 1044959920737026108) (lf 1515673) (lf 1515673)) (lf 66526426882121) (lf 8389566565)) (node (node (lf 1026919682362613922) (lf 126458870415456) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 140200551768223) (lf 6493974567954688507918) (lf 140200551768223) (lf 140200551768223)) (lf 15101206689) (lf 1720444884832141374)))) (node (node (node (node (lf 548899) (lf 3326221) (lf 548899) (lf 548899)) (node (lf 7046766631) (lf 94568603549726) (lf 7046766631) (lf 7046766631)) (node (lf 13356277955) (lf 108861181181966) (lf 13356277955) (lf 13356277955)) (lf 9003074085041039229092)) (node (node (lf 927837190414786698) (lf 3342661) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 91277957943850287122169870) (lf 138552290541646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893198019) (lf 114359276273686) (lf 13893198019) (lf 13893198019)) (lf 1958125)) (node (node (lf 3825410071) (lf 3375485) (lf 3825410071) (lf 3825410071)) (node (lf 103915996995749) (lf 1022407285433204758) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085556937) (lf 127554489745446) (lf 123709085556937) (lf 123709085556937)) (lf 13577312604388730732592)) (node (node (lf 105014032031887) (lf 139650460008506) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399583387) (lf 15571116136) (lf 103916399583387) (lf 103916399583387)) (lf 1794139) (lf 17114783975))) (node (node (node (lf 1646737) (lf 3293463) (lf 1646737) (lf 1646737)) (node (lf 3154485291) (lf 8412553061706957799468) (lf 3154485291) (lf 3154485291)) (node (lf 125358017388738) (lf 8560009907512451268628) (lf 125358017388738) (lf 125358017388738)) (lf 9076843046387410583718)) (node (node (lf 11879456911) (lf 3424599) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 138553766936676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062963875027697860) (lf 103364428267546) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7584194661)) (node (node (lf 14563942553) (lf 98966650126366) (lf 14563942553) (lf 14563942553)) (node (lf 12819308711) (lf 1044959918857977888) (lf 12819308711) (lf 12819308711)) (node (lf 14698602707) (lf 104466221613116) (lf 14698602707) (lf 14698602707)) (lf 958515)) (node (node (lf 1297089471455625232) (lf 125358150811726) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685058221) (lf 96766418878476) (lf 12685058221) (lf 12685058221)) (lf 15101255839) (lf 136905641238713))) (node (node (node (lf 11476787339) (lf 3162407) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350181) (lf 123157382692916) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035945575462789314) (lf 127553281785876) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 66528037642313)) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 11879702673) (lf 9150621013826612281444) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 7969822190140798730272) (lf 114912858267791) (lf 114912858267791)) (lf 15906676909)) (node (node (lf 981871590588432522) (lf 1409068) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1107989973884518550) (lf 1022431476434206768) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311441748119) (lf 118761215164496) (lf 119311441748119) (lf 119311441748119)) (lf 2023603)) (node (node (lf 55528894308389) (lf 126458199326806) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564831) (lf 6789077437138304417806) (lf 1564831) (lf 1564831)) (lf 1144037465285902494) (lf 2056411))) (node (node (node (lf 112159850864778) (lf 3211577) (lf 112159850864778) (lf 112159850864778)) (node (lf 103915460010125) (lf 8412643151291691417676) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270279) (lf 8560009908611962896406) (lf 14564270279) (lf 14564270279)) (lf 136905372803241)) (node (node (lf 12080840853) (lf 3375473) (lf 12080840853) (lf 12080840853)) (node (lf 12148170899) (lf 1022435872064864268) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 91270471270436) (lf 62128917192783) (lf 62128917192783)) (lf 17114734831)) (node (node (lf 10551816850933027127318) (lf 119858847760436) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12416622745) (lf 16845881406) (lf 12416622745) (lf 12416622745)) (lf 12691900403601495359512) (lf 16712114405)) (node (node (lf 56628003282983) (lf 126459138850916) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819308721) (lf 7674566188674247294990) (lf 12819308721) (lf 12819308721)) (lf 843875) (lf 1148555360443678910)))) (node (node (node (node (lf 1597579) (lf 3260687) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 98966650126366) (lf 7046832169) (lf 7046832169)) (node (lf 14161633475) (lf 127552879132686) (lf 14161633475) (lf 14161633475)) (lf 57731273252903)) (node (node (lf 1140973581) (lf 3260743) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155303) (lf 8486511193479468286030) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698504331) (lf 6789122479731647971354) (lf 14698504331) (lf 14698504331)) (lf 1941675)) (node (node (lf 5972893717) (lf 3473789) (lf 5972893717) (lf 5972893717)) (node (lf 101716973625493) (lf 1022435872735952918) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579089) (lf 107763951239216) (lf 132505178579089) (lf 132505178579089)) (lf 132507057856689)) (node (node (lf 10671546511) (lf 119860458373196) (lf 10671546511) (lf 10671546511)) (node (lf 9224227824150619963546) (lf 78074720927756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1126020317460381850) (lf 2023655))) (node (node (node (lf 109962438312080) (lf 3244315) (lf 109962438312080) (lf 109962438312080)) (node (lf 11611234467) (lf 9298167914032467279916) (lf 11611234467) (lf 11611234467)) (node (lf 56630687948871) (lf 91269397528596) (lf 56630687948871) (lf 56630687948871)) (lf 66527500755045)) (node (node (lf 14026940557) (lf 3211609) (lf 14026940557) (lf 14026940557)) (node (lf 26941189365801) (lf 138555109113976) (lf 26941189365801) (lf 26941189365801)) (node (lf 1062962225558880396) (lf 108861986488346) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8389501029)) (node (node (lf 50031738740763) (lf 1294366) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819259559) (lf 1022418281489170468) (lf 12819259559) (lf 12819259559)) (node (lf 14698569875) (lf 118759872987196) (lf 14698569875) (lf 14698569875)) (lf 811091)) (node (node (lf 15100813465) (lf 138552290541646) (lf 15100813465) (lf 15100813465)) (node (lf 1135011022429913260) (lf 107761535320076) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 14698602703) (lf 1121531563521933496))) (node (node (node (lf 7453250302387237781643) (lf 3440941) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651620) (lf 9298185932829023305780) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899528773) (lf 7010456384819777716246) (lf 4899528773) (lf 4899528773)) (lf 136904835916005)) (node (node (lf 12013756563) (lf 3457381) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 9298276032309361573990) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 7674701306558673305632) (lf 13893198023) (lf 13893198023)) (lf 1957999)) (node (node (lf 8043618172539877081226) (lf 126455380754476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1405154423310975000) (lf 11812167728) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 119311441649815) (lf 1859795)) (node (node (lf 10773348927599102173218) (lf 139652339056726) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 17114325151) (lf 82472901722126) (lf 17114325151) (lf 17114325151)) (lf 1843297) (lf 139105000128748))) (node (node (node (lf 1171471) (lf 3359035) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 123158993305676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012101) (lf 90170020102166) (lf 15638012101) (lf 15638012101)) (lf 9150634525732254580904)) (node (node (lf 1252047977019793426) (lf 3482023) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12550824099) (lf 1022431474152505358) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192777) (lf 7010609514903689986084) (lf 62128917192777) (lf 62128917192777)) (lf 16040911055)) (node (node (lf 88521357615247) (lf 131953475846196) (lf 88521357615247) (lf 88521357615247)) (node (lf 1531963) (lf 1044959921408114758) (lf 1531963) (lf 1531963)) (lf 136904298930391) (lf 16443547829)) (node (node (lf 1324114368627277863) (lf 139653278580836) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 12685090977) (lf 91268994875406) (lf 12685090977) (lf 12685090977)) (lf 1859747) (lf 3514795)))) (node (node (node (node (lf 106663500726410) (lf 3227925) (lf 106663500726410) (lf 106663500726410)) (node (lf 12416524455) (lf 8855419026968287068190) (lf 12416524455) (lf 12416524455)) (node (lf 11953940561512800755778) (lf 7010438369321756573716) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 131407277777095)) (node (node (lf 2214731789) (lf 3440975) (lf 2214731789) (lf 2214731789)) (node (lf 131403519221903) (lf 138552827412566) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448781) (lf 7969714100451206758426) (lf 5436448781) (lf 5436448781)) (lf 1958059)) (node (node (lf 10268893333) (lf 3383707) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424759972) (lf 1022408385213284378) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8265082710607389065360) (lf 127555160834096) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1085498367919587504)) (node (node (lf 1318945) (lf 131955086458956) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 84671790792716) (lf 33539064504365) (lf 33539064504365)) (lf 8389402701) (lf 66527500640313))) (node (node (node (lf 2885787659) (lf 3211553) (lf 2885787659) (lf 2885787659)) (node (lf 12550791339) (lf 113261375242286) (lf 12550791339) (lf 12550791339)) (node (lf 118211393167559) (lf 101165002326036) (lf 118211393167559) (lf 118211393167559)) (lf 62129454243881)) (node (node (lf 7674638256168252850316) (lf 3359067) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 62125695672361) (lf 8486529214475047567450) (lf 62125695672361) (lf 62125695672361)) (node (lf 12322920481182758551622) (lf 6789140497428692369440) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8389500973)) (node (node (lf 102815008776339) (lf 125354929586206) (lf 102815008776339) (lf 102815008776339)) (node (lf 16577454247) (lf 1044959919126413348) (lf 16577454247) (lf 16577454247)) (node (lf 48934106587159) (lf 118760007204926) (lf 48934106587159) (lf 48934106587159)) (lf 2023669)) (node (node (lf 2617548835) (lf 1835104) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705567) (lf 127552744914956) (lf 69823216705567) (lf 69823216705567)) (lf 14698537119) (lf 1121530463204868280))) (node (node (node (lf 1206988890464952330) (lf 3178801) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 97318390292621) (lf 117660227125306) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416069) (lf 8559982887014198624278) (lf 5436416069) (lf 5436416069)) (lf 132506789404841)) (node (node (lf 1243022086067363858) (lf 3457383) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 16174686353) (lf 1022399588180606988) (lf 16174686353) (lf 16174686353)) (node (lf 13893165199) (lf 7969876233336327274528) (lf 13893165199) (lf 13893165199)) (lf 7584210991)) (node (node (lf 34636831121435) (lf 139649520484396) (lf 34636831121435) (lf 34636831121435)) (node (lf 1515701) (lf 1044959920468590648) (lf 1515701) (lf 1515701)) (lf 9076770979996205891734) (lf 2007157)) (node (node (lf 125905692598437) (lf 131956025983066) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911243935) (lf 7010456380421731205134) (lf 105015911243935) (lf 105015911243935)) (lf 53332287299617) (lf 1139548161054703804))) (node (node (node (lf 9961448981879765196810) (lf 3522875) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8707709976289488437388) (lf 138552156323916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 6936804516513626652694) (lf 1663051) (lf 1663051)) (lf 893003)) (node (node (lf 10671546515) (lf 3473779) (lf 10671546515) (lf 10671546515)) (node (lf 33538930286613) (lf 1022407285298987028) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912858317001) (lf 127554355527716) (lf 114912858317001) (lf 114912858317001)) (lf 16040714415)) (node (node (lf 105014166282391) (lf 112162668904506) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124558541550665770) (lf 1044959922079203408) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 136904298930377) (lf 8121147479)) (node (node (lf 127005338427555) (lf 139653412798566) (lf 127005338427555) (lf 127005338427555)) (node (lf 104466222612656) (lf 103363622961166) (lf 104466222612656) (lf 104466222612656)) (lf 107598678076773038304280612) (lf 3227913))))) (node (node (node (node (node (lf 548875) (lf 3195149) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 139654620758136) (lf 2751782949) (lf 2751782949)) (node (lf 1597507) (lf 8560145012202737745934) (lf 1597507) (lf 1597507)) (lf 128108474179749)) (node (node (lf 113811198828687) (lf 3195205) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994319) (lf 9298185946023162839116) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980291) (lf 104463671476246) (lf 13758980291) (lf 13758980291)) (lf 811051)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 15234924564) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132506252353743) (lf 107763280150566) (lf 132506252353743) (lf 132506252353743)) (lf 13577312605488510992432)) (node (node (lf 87421577519247) (lf 131953878499386) (lf 87421577519247) (lf 87421577519247)) (node (lf 105016045559987) (lf 15235481688) (lf 105016045559987) (lf 105016045559987)) (lf 1117012018962432152) (lf 16712130791))) (node (node (node (lf 1188989886728962064) (lf 3211543) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 12416589993) (lf 8412526040109193527340) (lf 12416589993) (lf 12416589993)) (node (lf 112163609419970) (lf 6789122476433113088020) (lf 112163609419970) (lf 112163609419970)) (lf 9076870068535266394310)) (node (node (lf 5436219409) (lf 3244369) (lf 5436219409) (lf 5436219409)) (node (lf 131404458745999) (lf 125359358771296) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 7010555466210603302938) (lf 130306155323589) (lf 130306155323589)) (lf 1663147)) (node (node (lf 12416393365) (lf 3539327) (lf 12416393365) (lf 12416393365)) (node (lf 12819308723) (lf 15234973722) (lf 12819308723) (lf 12819308723)) (node (lf 1728595) (lf 114361557975096) (lf 1728595) (lf 1728595)) (lf 974965)) (node (node (lf 1297089471455674392) (lf 117661569302606) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12685107373) (lf 90169349013516) (lf 12685107373) (lf 12685107373)) (lf 15101288607) (lf 136905775456441))) (node (node (node (lf 11476770955) (lf 3195173) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 8855473078959908634670) (lf 1417261) (lf 1417261)) (node (lf 127008023109831) (lf 107762072190996) (lf 127008023109831) (lf 127008023109831)) (lf 62129454227497)) (node (node (lf 10134659219) (lf 3195229) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 9298185957018279116896) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 7674638256163890004000) (lf 114912858300559) (lf 114912858300559)) (lf 16175177901)) (node (node (lf 120409073868947) (lf 98967589650476) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974287270038) (lf 1022431475763118118) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12618104419557713690646) (lf 118760544075846) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 2056439)) (node (node (lf 11476983971) (lf 2064508) (lf 11476983971) (lf 11476983971)) (node (lf 12819325087) (lf 5682272792713718054926) (lf 12819325087) (lf 12819325087)) (lf 17114456223) (lf 1007675))) (node (node (node (lf 112711552835723) (lf 3424565) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577765) (lf 8855419042361449857082) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047159881) (lf 7231844335302459260950) (lf 7047159881) (lf 7047159881)) (lf 132506789388457)) (node (node (lf 10201768082) (lf 3441003) (lf 10201768082) (lf 10201768082)) (node (lf 1482931) (lf 1022421578413490188) (lf 1482931) (lf 1482931)) (node (lf 53331750412365) (lf 8560262115688654241824) (lf 53331750412365) (lf 53331750412365)) (lf 8523735087)) (node (node (lf 34636696870935) (lf 112162266251316) (lf 34636696870935) (lf 34636696870935)) (node (lf 2039993) (lf 16845865020) (lf 2039993) (lf 2039993)) (lf 66526963769417) (lf 8389566517)) (node (node (lf 1026919682631049378) (lf 131956428636256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819341497) (lf 6789122473134578204686) (lf 12819341497) (lf 12819341497)) (lf 123709622460577) (lf 1720444884832075838)))) (node (node (node (node (lf 1161964990027153418) (lf 3162383) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 3825541157) (lf 9297933719155262193694) (lf 3825541157) (lf 3825541157)) (node (lf 13624713411) (lf 7969930266636251168782) (lf 13624713411) (lf 13624713411)) (lf 8707908163813707907236)) (node (node (lf 927837191354318991) (lf 3162439) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 91277957943849737030778894) (lf 8486484171881704013902) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698537163) (lf 118757322850326) (lf 14698537163) (lf 14698537163)) (lf 1941731)) (node (node (lf 5972893719) (lf 3391869) (lf 5972893719) (lf 5972893719)) (node (lf 99517816152213) (lf 1022408384944848918) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579145) (lf 101166881374256) (lf 132505178579145) (lf 132505178579145)) (lf 132507192074449)) (node (node (lf 10671579279) (lf 113263388508236) (lf 10671579279) (lf 10671579279)) (node (lf 105015911211163) (lf 5903597691702104670220) (lf 105015911211163) (lf 105015911211163)) (lf 12765696388194831515674) (lf 17114783959))) (node (node (node (lf 1384601) (lf 3326231) (lf 1384601) (lf 1384601)) (node (lf 3959791659) (lf 9371783753541599313964) (lf 3959791659) (lf 3959791659)) (node (lf 125358017413317) (lf 87970862596116) (lf 125358017413317) (lf 125358017413317)) (lf 9076870067985174806694)) (node (node (lf 14026940559) (lf 3473751) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 131956831289446) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 936861435992506508) (lf 7969849208440028119066) (lf 936861435992506508) (lf 936861435992506508)) (lf 8389533805)) (node (node (lf 14564139161) (lf 102265185058846) (lf 14564139161) (lf 14564139161)) (node (lf 12819308695) (lf 15235022880) (lf 12819308695) (lf 12819308695)) (node (lf 14430134467) (lf 107764756545596) (lf 14430134467) (lf 14430134467)) (lf 974947)) (node (node (lf 10805829785) (lf 126457662455886) (lf 10805829785) (lf 10805829785)) (node (lf 16980091061) (lf 101164465455116) (lf 16980091061) (lf 16980091061)) (lf 17114603727) (lf 136905641107641))) (node (node (node (lf 13624270987) (lf 3211559) (lf 13624270987) (lf 13624270987)) (node (lf 26941055082509) (lf 136351522422836) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575865450695) (lf 5903651740395191353366) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 66528037642281)) (node (node (lf 10403111059) (lf 3375461) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 9298194966416557129828) (lf 16174686383) (lf 16174686383)) (node (lf 16040730831) (lf 8560118000500578123808) (lf 16040730831) (lf 16040730831)) (lf 16980484301)) (node (node (lf 981886983952621714) (lf 117659287601196) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515577) (lf 1044959919931719728) (lf 1515577) (lf 1515577)) (node (lf 14564384967) (lf 127557308317776) (lf 14564384967) (lf 14564384967)) (lf 2056419)) (node (node (lf 55528894341157) (lf 131955757547606) (lf 55528894341157) (lf 55528894341157)) (node (lf 2089151) (lf 7010438366023221690382) (lf 2089151) (lf 2089151)) (lf 1144037465285836958) (lf 2056379))) (node (node (node (lf 918828891648401546) (lf 3227961) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304812884133) (lf 9150512914241415659596) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012103) (lf 87970996813846) (lf 15638012103) (lf 15638012103)) (lf 9150666052579048063176)) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 1044959917515800588) (lf 1532083) (lf 1532083)) (node (lf 62127843434513) (lf 96768029491236) (lf 62127843434513) (lf 62127843434513)) (lf 16175194319)) (node (node (lf 10551816850933027127310) (lf 123157382692916) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 16711622837) (lf 15235317828) (lf 16711622837) (lf 16711622837)) (lf 103972048137830297584074776) (lf 16712114357)) (node (node (lf 1324083581899038754) (lf 131956697071716) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 12819308705) (lf 7969714093854136991758) (lf 12819308705) (lf 12819308705)) (lf 1876195) (lf 3195139)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 9297996769550045495326) (lf 7046897705) (lf 7046897705)) (node (lf 8338874188302428700867) (lf 5682272796012252938260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 108203214782563847118798918)) (node (node (lf 2214731791) (lf 3342663) (lf 2214731791) (lf 2214731791)) (node (lf 97318524477583) (lf 9371954909019137376334) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 7010483408616565243930) (lf 1679437) (lf 1679437)) (lf 1958115)) (node (node (lf 3825475609) (lf 3506557) (lf 3825475609) (lf 3825475609)) (node (lf 134702591025317) (lf 1044959918186889238) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353737) (lf 108863462883376) (lf 132506252353737) (lf 132506252353737)) (lf 132507057660081)) (node (node (lf 12819095703) (lf 123158993305676) (lf 12819095703) (lf 12819095703)) (node (lf 9224218816401005428890) (lf 81373255860236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 6510305357) (lf 2023639))) (node (node (node (lf 1138699) (lf 3277083) (lf 1138699) (lf 1138699)) (node (lf 12550774955) (lf 9372080991117006307372) (lf 12550774955) (lf 12550774955)) (node (lf 12027664488512367419458) (lf 96766955749396) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 57731273498665)) (node (node (lf 11879587985) (lf 3227993) (lf 11879587985) (lf 11879587985)) (node (lf 62125695688749) (lf 139654889193596) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062963875027648652) (lf 114359544709146) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 7315693645)) (node (node (lf 50031738707979) (lf 117658348077086) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819259543) (lf 1022420480512458788) (lf 12819259543) (lf 12819259543)) (node (lf 981902380672499858) (lf 127555966140476) (lf 981902380672499858) (lf 981902380672499858)) (lf 811059)) (node (node (lf 15100813457) (lf 139651802185806) (lf 15100813457) (lf 15100813457)) (node (lf 1564735) (lf 108861046964236) (lf 1564735) (lf 1564735)) (lf 17114554583) (lf 1121531563521802424))) (node (node (node (lf 1155085) (lf 3457325) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 9372080995515052818484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416071) (lf 7231817313704694988822) (lf 5436416071) (lf 5436416071)) (lf 128108608659657)) (node (node (lf 14161240211) (lf 3359079) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 9372081028500401651824) (lf 16174686381) (lf 16174686381)) (node (lf 113813078204559) (lf 7969849211738563002400) (lf 113813078204559) (lf 113813078204559)) (lf 7584211047)) (node (node (lf 1302559) (lf 131952938975276) (lf 1302559) (lf 1302559)) (node (lf 1405189058262892568) (lf 16845766704) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 14430134423) (lf 1859763)) (node (node (lf 10773348927599370633253) (lf 123159932829786) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 12819325103) (lf 5903651735997144842254) (lf 12819325103) (lf 12819325103)) (lf 6510288977) (lf 1139548161054703804))) (node (node (node (lf 25840603766799) (lf 3391803) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 125358016593996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564335817) (lf 91269531746326) (lf 14564335817) (lf 14564335817)) (lf 9150666052579047833768)) (node (node (lf 1252047977422454807) (lf 3359091) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12550824083) (lf 1044959917650018318) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 103365099356196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16040911023)) (node (node (lf 105014166282395) (lf 136351522422836) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638710399027) (lf 15235334214) (lf 34638710399027) (lf 34638710399027)) (lf 123709622509721) (lf 1135043461982748852)) (node (node (lf 11745435815) (lf 131956831289446) (lf 11745435815) (lf 11745435815)) (node (lf 12685025441) (lf 7674638246268285353998) (lf 12685025441) (lf 12685025441)) (lf 1876069) (lf 3383707)))) (node (node (node (node (lf 204817) (lf 3277077) (lf 204817) (lf 204817)) (node (lf 15637749927) (lf 8486529181489698734110) (lf 15637749927) (lf 15637749927)) (node (lf 1459221259681833026) (lf 82473304375316) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 131407277777063)) (node (node (lf 3288473613) (lf 3457359) (lf 3288473613) (lf 3288473613)) (node (lf 105015105904807) (lf 123159932829786) (lf 105015105904807) (lf 105015105904807)) (node (lf 5167947789) (lf 8560009910810986151962) (lf 5167947789) (lf 5167947789)) (lf 1859787)) (node (node (lf 10805780631) (lf 3408255) (lf 10805780631) (lf 10805780631)) (node (lf 9002857885867424759956) (lf 1130507970409906202) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8855378520966094717072) (lf 7010609525898806263864) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8892402629997261095088)) (node (node (lf 53328528793625) (lf 136353133035596) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860085) (lf 6493974566855176880140) (lf 68723570860085) (lf 68723570860085)) (lf 191321466421324) (lf 13872496543863466164312))) (node (node (node (lf 5033271307) (lf 3244321) (lf 5033271307) (lf 5033271307)) (node (lf 11745452171) (lf 131953073193006) (lf 11745452171) (lf 11745452171)) (node (lf 127007486189767) (lf 7010609506107596963860) (lf 127007486189767) (lf 127007486189767)) (lf 66527500755017)) (node (node (lf 1204243) (lf 3391835) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 9298185953719744233562) (lf 62125695672337) (lf 62125695672337)) (node (lf 12322920481182758551566) (lf 6936714450018637217824) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 7315497005)) (node (node (lf 120407194820755) (lf 126454441230366) (lf 120407194820755) (lf 120407194820755)) (node (lf 16577454231) (lf 15235055652) (lf 16577454231) (lf 16577454231)) (node (lf 48934106488855) (lf 127556100358206) (lf 48934106488855) (lf 48934106488855)) (lf 2056437)) (node (node (lf 2885984291) (lf 1867876) (lf 2885984291) (lf 2885984291)) (node (lf 69823216607263) (lf 5534689832924518449166) (lf 69823216607263) (lf 69823216607263)) (lf 17114554527) (lf 2056315))) (node (node (node (lf 1207006482650996746) (lf 3244337) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 103915460059301) (lf 119859250413626) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973286981) (lf 84672461881366) (lf 5973286981) (lf 5973286981)) (lf 136904835915977)) (node (node (lf 151734215417874) (lf 3506535) (lf 151734215417874) (lf 151734215417874)) (node (lf 8855234388183685070992) (lf 1022401787203895308) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16040714383) (lf 107762877497376) (lf 16040714383) (lf 16040714383)) (lf 8523735143)) (node (node (lf 18144022421519) (lf 1425454) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416622761) (lf 15235219512) (lf 12416622761) (lf 12416622761)) (lf 1777753) (lf 8389599349)) (node (node (lf 125906229502117) (lf 136354072559706) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866543) (lf 7231817309306648477710) (lf 140200551866543) (lf 140200551866543)) (lf 1585320401054597152) (lf 2089087))) (node (node (node (lf 9961593097067841052682) (lf 3309887) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1433647) (lf 139651667968076) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 101165136543766) (lf 5302231115) (lf 5302231115)) (lf 892971)) (node (node (lf 118208171532435) (lf 3252619) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638464533) (lf 1022418280415428628) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573325) (lf 96768163708966) (lf 123709085573325) (lf 123709085573325)) (lf 9372026984762097385646)) (node (node (lf 10805829783) (lf 1523770) (lf 10805829783) (lf 10805829783)) (node (lf 94905178124558541550665754) (lf 13959454800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 136904298930329) (lf 8523800679)) (node (node (lf 15503515811) (lf 136355548954736) (lf 15503515811) (lf 15503515811)) (node (lf 104466222612640) (lf 7231979438893234110478) (lf 104466222612640) (lf 104466222612640)) (lf 107598678076771388835266596) (lf 3260681))))) (node (node (node (node (node (lf 286739) (lf 3244301) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 139654889193596) (lf 3288670247) (lf 3288670247)) (node (lf 4765294659) (lf 104463134605326) (lf 4765294659) (lf 4765294659)) (lf 130307497435301)) (node (node (lf 783713206245908618) (lf 3227973) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 34637770711055) (lf 126457662455886) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698520779) (lf 107762206408726) (lf 14698520779) (lf 14698520779)) (lf 614443)) (node (node (lf 1677910037) (lf 3187075) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740197) (lf 16845537300) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573265) (lf 114360350015526) (lf 123709085573265) (lf 123709085573265)) (lf 13577312605488510795824)) (node (node (lf 105014032031895) (lf 136351925076026) (lf 105014032031895) (lf 105014032031895)) (node (lf 105016045559963) (lf 16846094424) (lf 105016045559963) (lf 105016045559963)) (lf 9150593986187843141784) (lf 16712130775))) (node (node (node (lf 1253521) (lf 3227927) (lf 1253521) (lf 1253521)) (node (lf 15637815465) (lf 9371756731943835041836) (lf 15637815465) (lf 15637815465)) (node (lf 1026932878649893058) (lf 6936696429023057936404) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9076870068535266394278)) (node (node (lf 9731956877) (lf 3260753) (lf 9731956877) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 131956428636256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 96767358402586) (lf 114912724033677) (lf 114912724033677)) (lf 9224444023323630321834)) (node (node (lf 14563877013) (lf 94568603549726) (lf 14563877013) (lf 14563877013)) (node (lf 12416606375) (lf 16845586458) (lf 12416606375) (lf 12416606375)) (node (lf 6107619411) (lf 118759604551736) (lf 6107619411) (lf 6107619411)) (lf 958563)) (node (node (lf 1297089471455674384) (lf 119860592590926) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 16980091067) (lf 91268860657676) (lf 16980091067) (lf 16980091067)) (lf 15101255887) (lf 136905775325369))) (node (node (node (lf 13624254603) (lf 3227941) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131685) (lf 8412553066105004310580) (lf 26941055131685) (lf 26941055131685)) (node (lf 963883583378350274) (lf 114359142055956) (lf 963883583378350274) (lf 963883583378350274)) (lf 66527500738633)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 8855473106447699329120) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448519) (lf 96767761055776) (lf 14027448519) (lf 14027448519)) (lf 16980484325)) (node (node (lf 120409073868939) (lf 102266124582956) (lf 120409073868939) (lf 120409073868939)) (node (lf 1107986675349635222) (lf 1044959919260631078) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12618104419007622332438) (lf 127556637229126) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2023651)) (node (node (lf 8338730055520019054755) (lf 2080894) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 5903633721598635327502) (lf 17114325179) (lf 17114325179)) (lf 1144037465285902542) (lf 2072827))) (node (node (node (lf 112711552868493) (lf 3473717) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 9298167921729048674362) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 7674566193072293806102) (lf 13490512069) (lf 13490512069)) (lf 136904835899561)) (node (node (lf 98966248267922) (lf 3457387) (lf 98966248267922) (lf 98966248267922)) (node (lf 12550840499) (lf 1022425976460066828) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434573) (lf 118757993938976) (lf 62127843434573) (lf 62127843434573)) (lf 7449731119)) (node (node (lf 34636696870927) (lf 113261777895476) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711622809) (lf 1022431477373730878) (lf 16711622809) (lf 16711622809)) (lf 66526963769369) (lf 7852564533)) (node (node (lf 1026919682631073957) (lf 136354475212896) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12819341489) (lf 7010483402019495477262) (lf 12819341489) (lf 12819341489)) (lf 123709555343520) (lf 14093884496544902529086)))) (node (node (node (node (lf 1204363) (lf 3211535) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 95668115193886) (lf 7046766629) (lf 7046766629)) (node (lf 14161584323) (lf 114358739402766) (lf 14161584323) (lf 14161584323)) (lf 9003074083391570215076)) (node (node (lf 927837191354310794) (lf 3211591) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 97318524510375) (lf 8855419053356566134862) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893197963) (lf 127553416003606) (lf 13893197963) (lf 13893197963)) (lf 2056429)) (node (node (lf 2214797333) (lf 3416479) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447573) (lf 1022425977131155478) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 103365904662576) (lf 132506252353741) (lf 132506252353741)) (lf 132507192074417)) (node (node (lf 12819095707) (lf 1671244) (lf 12819095707) (lf 12819095707)) (node (lf 9224227824150620029098) (lf 6493893502061884063756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14698569883) (lf 2089207))) (node (node (node (lf 1646745) (lf 3162395) (lf 1646745) (lf 1646745)) (node (lf 3959808043) (lf 112161729380396) (lf 3959808043) (lf 3959808043)) (node (lf 1630279) (lf 7010501419716539875348) (lf 1630279) (lf 1630279)) (lf 1908841)) (node (node (lf 10805715085) (lf 3490135) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 138553901154406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 8560145018799807512602) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584194637)) (node (node (lf 7969822190145161576596) (lf 112160789856286) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416508055) (lf 16845635616) (lf 12416508055) (lf 12416508055)) (node (lf 14430134419) (lf 108864268189756) (lf 14430134419) (lf 14430134419)) (lf 974931)) (node (node (lf 10805829777) (lf 131955220676686) (lf 10805829777) (lf 10805829777)) (node (lf 16980091053) (lf 103363488743436) (lf 16980091053) (lf 16980091053)) (lf 15101190303) (lf 136904835801273))) (node (node (node (lf 11476885643) (lf 3309863) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350157) (lf 138550545711156) (lf 33538393350157) (lf 33538393350157)) (node (lf 1035945575865442498) (lf 6493947550754970746902) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 108807751488355205487591464)) (node (node (lf 12013723795) (lf 3391845) (lf 12013723795) (lf 12013723795)) (node (lf 11879686313) (lf 9298240002412830916708) (lf 11879686313) (lf 11879686313)) (node (lf 14027448463) (lf 101165807632416) (lf 14027448463) (lf 14027448463)) (lf 16980484269)) (node (node (lf 981886983952621706) (lf 119858310889516) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 66524279119913) (lf 11811971120) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577667287) (lf 127557845188696) (lf 16577667287) (lf 16577667287)) (lf 2056403)) (node (node (lf 10773132750418941878306) (lf 136353804124246) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12819226783) (lf 7231799294908138962958) (lf 12819226783) (lf 12819226783)) (lf 1144037465017401502) (lf 8389500989))) (node (node (node (lf 112161729912970) (lf 3277113) (lf 112161729912970) (lf 112161729912970)) (node (lf 130303739076749) (lf 9371873843126332932172) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399365) (lf 6789140491931134230550) (lf 14027399365) (lf 14027399365)) (lf 9150666052579048063144)) (node (node (lf 1252017190694215698) (lf 3441009) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1466531) (lf 16845471756) (lf 1466531) (lf 1466531)) (node (lf 53331750395977) (lf 7010591500505180471332) (lf 53331750395977) (lf 53331750395977)) (lf 16175194287)) (node (node (lf 10551816850933027094542) (lf 125356405981236) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 16711622825) (lf 16845930564) (lf 16711622825) (lf 16711622825)) (lf 12691900407449987383320) (lf 16980549861)) (node (node (lf 10847144907794660253730) (lf 136354743648356) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12819243169) (lf 87970459942926) (lf 12819243169) (lf 12819243169)) (lf 1892579) (lf 3260675)))) (node (node (node (node (lf 1597587) (lf 3178773) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 126454441230366) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 5903633724897170210836) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798886)) (node (node (lf 3288473615) (lf 3162443) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221927) (lf 9371981930616901648462) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448837) (lf 7231844337501482516506) (lf 5436448837) (lf 5436448837)) (lf 2056431)) (node (node (lf 5972959257) (lf 3539325) (lf 5972959257) (lf 5972959257)) (node (lf 134702591025301) (lf 16845553686) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353681) (lf 114361021104176) (lf 132506252353681) (lf 132506252353681)) (lf 132506789224625)) (node (node (lf 12819095695) (lf 125358016593996) (lf 12819095695) (lf 12819095695)) (node (lf 9224227823600260169882) (lf 82472767504396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8389402715) (lf 2039929))) (node (node (node (lf 1006739467) (lf 3490079) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 102266258800686) (lf 11611234443) (lf 11611234443)) (node (lf 12027736546106405347394) (lf 7010591491709087449108) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 66528037642343)) (node (node (lf 14027071633) (lf 3277145) (lf 14027071633) (lf 14027071633)) (node (lf 62125695688745) (lf 8855419057754612645974) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695823) (lf 118757591285786) (lf 1695823) (lf 1695823)) (lf 7315693613)) (node (node (lf 10404224882845061103626) (lf 119857371365406) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12013854871) (lf 1022421580024102948) (lf 12013854871) (lf 12013854871)) (node (lf 1761367) (lf 7969930293024530235454) (lf 1761367) (lf 1761367)) (lf 679987)) (node (node (lf 1008894837821472912) (lf 1753174) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 34638576082975) (lf 114358605185036) (lf 34638576082975) (lf 34638576082975)) (lf 14698602655) (lf 9187586568371679461560))) (node (node (node (lf 42334217674763) (lf 3408175) (lf 42334217674763) (lf 42334217674763)) (node (lf 90673421238057828838834188) (lf 112162668904506) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973286983) (lf 7674539171474529533974) (lf 5973286983) (lf 5973286983)) (lf 136905372803303)) (node (node (lf 7748434236364146507923) (lf 3408231) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 1022395190134030348) (lf 132503030833297) (lf 132503030833297)) (node (lf 13893197967) (lf 8560145022098342395936) (lf 13893197967) (lf 13893197967)) (lf 8523751535)) (node (node (lf 18144022454295) (lf 136350985551916) (lf 18144022454295) (lf 18144022454295)) (node (lf 11511308765289616048152) (lf 1022420481854636088) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 14430036119) (lf 1728691)) (node (node (lf 99517413499043) (lf 125358956118106) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325087) (lf 6493947546356924235790) (lf 12819325087) (lf 12819325087)) (lf 6510288929) (lf 139105000128700))) (node (node (node (lf 25840603750411) (lf 3440955) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709976289488486540) (lf 126457528238156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638077641) (lf 7010555464011580047382) (lf 15638077641) (lf 15638077641)) (lf 9150666052578913616040)) (node (node (lf 10671562903) (lf 3391859) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 15234875406) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298454544) (lf 104464611000356) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17114718415)) (node (node (lf 10805829787) (lf 138550545711156) (lf 10805829787) (lf 10805829787)) (node (lf 34638710399003) (lf 16845946950) (lf 34638710399003) (lf 34638710399003)) (lf 136903762043081) (lf 8523817079)) (node (node (lf 15503532199) (lf 136354877866086) (lf 15503532199) (lf 15503532199)) (node (lf 12416589985) (lf 96766553096206) (lf 12416589985) (lf 12416589985)) (lf 57731139018789) (lf 3178761)))) (node (node (node (node (lf 335889) (lf 3293461) (lf 335889) (lf 335889)) (node (lf 11879653541) (lf 9150611968144450551838) (lf 11879653541) (lf 11879653541)) (node (lf 1459221259950293061) (lf 5903651739295679725588) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 128108608413863)) (node (node (lf 5435957261) (lf 3490127) (lf 5435957261) (lf 5435957261)) (node (lf 96218744414351) (lf 125358956118106) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 87971265249306) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1859755)) (node (node (lf 12416393367) (lf 3441023) (lf 12416393367) (lf 12416393367)) (node (lf 9002839869819446395028) (lf 1022431474957811738) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8855446076609906966672) (lf 103366441533496) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1085498367919390896)) (node (node (lf 53328528793617) (lf 138552156323916) (lf 53328528793617) (lf 53328528793617)) (node (lf 68723570860077) (lf 7674566187574735667212) (lf 68723570860077) (lf 68723570860077)) (lf 15101288663) (lf 13872496543863466164280))) (node (node (node (lf 1812062219) (lf 3277089) (lf 1812062219) (lf 1812062219)) (node (lf 12550758563) (lf 138550143057966) (lf 12550758563) (lf 12550758563)) (node (lf 127008023060679) (lf 7969840197942238478356) (lf 127008023060679) (lf 127008023060679)) (lf 66527500754985)) (node (node (lf 1543675923) (lf 3440987) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 8855473103149164445786) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12322920481182758518798) (lf 8560027928508030550048) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16175177957)) (node (node (lf 102815008776331) (lf 131951999451166) (lf 102815008776331) (lf 102815008776331)) (node (lf 16577257623) (lf 16845668388) (lf 16577257623) (lf 16577257623)) (node (lf 65426915254295) (lf 114362363281476) (lf 65426915254295) (lf 65426915254295)) (lf 2007267)) (node (node (lf 11208532131) (lf 1884262) (lf 11208532131) (lf 11208532131)) (node (lf 1432179320012783646) (lf 5682263785514463297550) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 17114521807) (lf 1024123))) (node (node (node (lf 9887797121270329483274) (lf 3260721) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 103915460059277) (lf 123157785346106) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047028805) (lf 6493974572352735019030) (lf 7047028805) (lf 7047028805)) (lf 136904835915945)) (node (node (lf 1243022086067363858) (lf 3309929) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 1466419) (lf 1022407284762116108) (lf 1466419) (lf 1466419)) (node (lf 8781587041621250719886) (lf 108862389141536) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7449927759)) (node (node (lf 34636831121431) (lf 136351119769646) (lf 34636831121431) (lf 34636831121431)) (node (lf 16711622837) (lf 16845832248) (lf 16711622837) (lf 16711622837)) (lf 53332287348809) (lf 8121131109)) (node (node (lf 810742502202319010) (lf 138553095848026) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12819226783) (lf 7674539167076483022862) (lf 12819226783) (lf 12819226783)) (lf 15101272273) (lf 1720444884832141422))) (node (node (node (lf 9961593105863934074890) (lf 3350935) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 26941189349391) (lf 8855419052257054507084) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107553867) (lf 103364159832086) (lf 6107553867) (lf 6107553867)) (lf 909411)) (node (node (lf 14429642899) (lf 3375481) (lf 14429642899) (lf 14429642899)) (node (lf 33538661720085) (lf 1022420479438716948) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178595533) (lf 101166210285606) (lf 132505178595533) (lf 132505178595533)) (lf 1974385)) (node (node (lf 105014166282383) (lf 119859250413626) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124558541550600218) (lf 15235416144) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1117015867454570696) (lf 8523800663)) (node (node (lf 15503581351) (lf 138554572243056) (lf 15503581351) (lf 15503581351)) (node (lf 104466222547104) (lf 7305766415188206534670) (lf 104466222547104) (lf 104466222547104)) (lf 130307766132901) (lf 3293449))))))
set_option maxRecDepth 524288 in
private def p30086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x894335871a948f1d1434b873d0cd21c6423a87b09457289473f8a9f144a29d435186970f9a1c7c5428b651b2602cc13b836d157a28ac5234abd873a25ba542c7cb157a00cc28b8513158a16545424a9f944a29d43a2873d0f6619ac3348697006639fc38f80b70805294e05b8032944b29d43a887450f9a1cf454f866116ca0dc43da8b5f0256049c18e8b0705f6294c5238403073e0b545124a9f8e8a1cf43d8812d0f6528ae1d08a2a94eb1d1439e83650f6a29d454f812b165d2a7e53a873d0e8a0d943d986690cd63a1c4f88b2f153e1a5c38f8aa5816a00ca53ac73d0e8a0d943d986690cd63a1c4f88697154a2a7c38f803301622bbc5c086a10962126c53a4e8d900a24244124a9f8f962a7a552c73d0e8a0d943da8e8713e21f2c2be8aa5153f3a342cb8a9e9d271f2c3e485c6954b2e042ec8aa49d2321143fc4e8f8ade1ff601287fd116d3a3654f8aa50b32143c53a4e899d121fea745c8b51d1323f445242d785ae00ca423c8fd108d3a1e3a286970e7a198438d8e8587e21eca741c0ad00653a060f48346829f04b4019414d829e003c0a64e7f85b60b640194e7d858e39ee37782aa9ce30dfc738858c9cf30d2c1a18e77819a39d608f81029ce739742c986a70a6614c4119c2370466006a1eec7c90df20f72738c87b1102230a725c7c90f161bc43f54e0b9c961faa455c9051155238634487031c16238244fc8cb113d39be1128e6d817200ca735c88110f5236e47988da9233246443987e18f821f84398837a9cd336244854e678e0a0ac41544e658f9a1f543a1838e9cc70e9c3eb4df78bd637da730c77d0dba1f7a72fc0ab0111397634e87530b25396e11d8e169cb310cc30a4d6584761f341e183a71ac9395e23980329aab1f346a983951aaa0bcc6c1c2f51c411f5e3e687d70fb21d0c6c1482f920e20ba72ac83f1ca71ff40124d538f9a1a9411f82411aa5394641e886d91fa21b2727c7cd074e1f62438c8c710e1393630f86729c971d2c1c74e498dae1f7a723c6ef0e3d239e47386889c6b1b14486c48d1c691fc63f8890c9c8b139c3834e4385da37f23fac7f512161f42720c23b0d4d22ee48d88ba8fcb1f043f24e3f805638f601781b69c7711146a848c98dc61f923edc7cd0fb51fce3f988c89ac31f346b04e15848204fc2c1c3d71c2915fe2bf802f0b0538e63ca8101069538de45d87f511d61c1a71ac6ed0d4d123e247848b003538ce3e0877d0dba1f8230cc5eb0c3138c62f786f3088a1e4431643dd87ba1faa717c21d042e182a716c5ef0be608026adcd5b0fbd38ae0d9836307f938a63fa88e10d11389e16683fe9c4b243c45e4e2189263882711c051028a3886248801a9ae71f341768d729c3f1224242801a8a3f147c45e4e1d802e052a70dc8d9123d38662f885f30035385e1e08e158f9a0bb41cb4e138efe1f7a44cc8f31131384636687d89c1f243448788ec9c1b355c4754e0b923623aa704c6d71c0f1f043f04e058bda1dbc363860a9c07021411d83db0555380611d82aa9bff06c42004dfd8f2a04041a24dfb9bea246246cc90511b137e6117828891c7238c3444df7886618626f8c8db11e622b23f3c7e71be20a2213fc67d0d0e1c1c13f84bc8fbf1f043ef4df59236242a42cc8f310b137ce3e0822f07720a343f38df190b223cc4904def811e02340078027020537b61ac802510de1ff647487fc9bd70bc43ac80d1068937a620584488c3b187414b82008647085c0df81e286330c643a183229bcf099c0344de59032378e484883a9bc3026c0d04ddf819603243ac4ddd85ce0e3a6edc7950205376617283449baf1db40754d518f2635426eac5490a9e1d626e9c0d50b1e14d2311c5ef0c461a9a6e8c1bf03c2077c6e7c773063937360df81e09b970e7c43a4dc98986177c28d4dc7846208cc10044d389a61044223429d853a0e340e282429b87370c6e2844d0896131c20584aa9b8b119c23484aa9b87134c3374dc18f9a08d43534dbf843600ca071c0c701c536f610883529b7705240a5838d1b7316443534db7818e36d609280e29b671f2c034806b1b6308c43688daf890e1a9a6d6c469098e14826d5c46d006536a6674870119c5369e1f58cc69b4b09ac0344da3818e0c4c0714da180d201ac36882729b3f0fb41fb8d10908b2424422488d920e22326cec7c90f0636626cdc50b0065366637c83d10fd5365e058806a9b2b1f1c363876f0fa9364e1b78d9186e200ca6c7c4770065363606280e89b17009c2c04d89923621ca28fc7f11239146628c802b0a3d361e3e68235074a0e4a6c2c7c107721b9411787e51ad20dfa6c1c693071d360617383209aff17b430447db87220e4c3a186930fb535f63ca87589af71f2c24385929af31f1c36684870fb61d042c94d7782660e0a6bac2ed0eb135ce1e0838e9ae31da46b7c7c70fad35b63b286bb07421f426b5c7cd1acb0bb41c74d5f8f8235aa43ac7c11aca1fd44858d5f10ea1fc448e8d6b8fc61f9439286790fa1357e1be872b1abd35a648e8d67921e21d26b2c7c110e624641be87310fc5358e170837a9ac30bb411d838e9abf0dfc33e87d09abb11cc33a48a1901a241c4504d5b8d122474471c90f11c535663ae86b90fa1355e48d89189aab164c3ab83949aa7164c2988533003535462f786f503fe18b2337c411089d19b633680310cdd) (ReplayFast.packedGroup 6 0x204a453c8e9114d224e4748892910f23f4443482791fa209a40dc8fd1035224647e8890915f232c4574837919620da463c8f311cd231647988f0917324144814865920a2192445c90511a121fe43f888a915321fc45c489790fe22a244ac87f1129221646388de90fb231c43e4861918e2182427c8c7109d1fb648487ec91032424462484b92122212418c9091061120648384809003241c425473991f61ce23ffc8f50e711a2647286888903225c2404025900200923fcc7ff00491fde3fc80248fdf1fdc012400d8fde00323f6c7ed001921ee43d88811ab3249470348bd877604cc1be87370f820dfc34387310d06381c48e890f117a1632464c7c111910dee3e2837a87071f141c1437d8f8a0df21c0c7c507011f0e3df8d588b1b1f0c2c645fb8bd217ea2fec5e90bf93b362f88ecc96df1f245b74a338bde28ca764c6c31d9115b63e3856c9cfb08c473e461d843218726f3c0b11bcd38be2f68e2e9c071bec7014e118f8e3842776c6e31c2537763e68ddc9b9b085c6e6429d809e0a726ccc7c91b311fae3e487ea872f1f341cb45938f96164a0e3c5f3038d10562f884148c5b17bc316460b8bda182a315c5ef0c5518a62f786288c4f17bc31346258bde18921c7c7cd071d0e463e6839087271f341c943958f9a0e526b6c7bf1ad918362f6860c8c1f17b430747d98f8e1f623eac7c70fa91f4e3e387d28c131afc3044e5d8f963972775c24f04962e92774c3c7029913de22a84f69dcf021c025804d809a1a9a772c5a302993b8e609815919713b8668d8d190f363432029c75901ae014a76fc69f048208fc3ac852d8a5a14bc00d40538d3e1a740298e189dbb1b7430b4edb815a131476b4ed98e7e1d1c3d84ed7809a022276ac23b07aa0aaa769c6b7039a094a71cc2ed07ae38e2768c47d09ca12f23ddcc070506340a1b3c36701f20d1a3dcc7b90e761eea767cea70bcd3b36235847108293a9e2bd8ea69d97048408f87b4992f00540668201069531960bb85e697d32fa46328163192d3b2637684ff0e3d142637685090e3d3b1e3c4836701ee0d1275bc87b11023ada3fac7bf0fe93b161178ec4967f1e2459f4ec587721b9444ec7bf11393b0e0888dec90c717a446688630bf60c0c317834d0f653b063b186b30fa31efc3e8485591e6215275fc7430f653af667a8c4105fa347a6b1c22f1ac53aee37685050e3d3ae632b8df58dd21c6a48cc1cd19d922763e88df5123121ce479889c8feb1fd44394eb7924a38ca75ac2cd07923ace1b284009d630c0c469c8d311e6219a429c8d1120a214a755c69b0e3d3a861028b469d133a840124d9185220a641cb4b7786ca0f041a14b6f8dd61faa59fc36507960d0a523c36507961002519c6e90c4d28b637782cd0e3528ae1b287890f6518262f68608944b0bb41a146098ed61984304484191e6234a3fdc6dd0c291ef647e87fb00491d1645481a310fe210227bc4f71d1200922b6c56d0e7a1d145238a2b0cd61a5c516871f144a28cc75586570c5e17d43de87510dfe1e5c5c08b2f01462dbc3d78b5f022a0b6c01985790242049c6c88b7708aa3abc16a81e7167e08346f64e91804a3a440e74eaf8ec61acc2f4831f063a07241cc85fb0fa23a4e4688905122136462258019059a1d443a28201068d2dbe5c0873d0e8a3aac59780a30f2e2e1c23081170bb613dc45288b591fa22d42b7456d8e7a1d145238a2b0cd61a5c516871f1d56195c37f8797096e2e0459780a31d5e1ed45c381170bb615b42268e93015636422b6cb81170e118425b874f0e8a14dc2b688b511fa229427c8b6f1d26156c0558d97823e00ca5b7c495089237a40098b6f0932365c5774eaf9d5e15e401980ab0a9a3a4a757c4b70f961f242268e93015600cc2be85c69d5b0a4c1004eab94ea2a943da4ea99162208e48388229d4f15f40194aa582522a9247bc90f11ee1ce2749cb8116ee12e457c4a2d944a28ac5238a2d0e8a1cf474987b50cd63642752c1a3158b2b144134e9b916620664848818945b291c5128a2b1d2602cc05b85170a263a6a513ca27073a28b2751c45d0add3a6e2fa8b87165e3a6c5774ea194861fe274fc8b511fa3a7641e81aa9d3710b45b7849d0bae29ca749c7170bea1e5c3d78e9b012202dc28b85090a263a4c2168e9d0a9a2dda74ecb5f16aa2dbc597821108a604546f64e998b2e3a6274dc7af0e2e19ac3cb8b5f16aa084401981050242049c58b8b07017e037440c890910d60d6274cc59914e52a7e05f80f0946728ac3358a470d2e28cc38f8365153d3a5e5518aa90b2a29ea6f1c86d10b920166f18804953f1d1439e87b5153e3a543e587c90796173474a8509006615e42e54e958afa3a1e28b8032953f1d1439e87b516d61d443a283b51d0e2a7c0194e87876a02dc2004e818ece23e648288f90e7139be47e88b49be320e4406c90710192b2645a8ac591fa20f2519ca330e8a1cf455ec3650f692ad63c085411be21852519c7c9156a291c5198a858afa39fa533c8a3148724244024a3394561ebc32b8a47150a2b2473f81210efa1b743e68a6705621ef43a8874505aa0b345198a43045a0ee474087e6953f04841a24a85948e28ac38b866b14ea2e042ec8b2e94eb04ac5524a2b8e7a1d141b287b2944b291c3a286970e7a289451586610e361c6473787b29457291c34b8a9f1456)) (q (ReplayFast.packedGroup 6 0x1f7a837c1270b013d5e3658f569ed31f347b4506d9c1a1c0a835d0650242040c2a583350f4541a63358032a0cf148432b844ca0cb033c06887a2a0c702dc2f281b68f471ea43d18758a0c3377c825505f812a05640d0505d81a2033c3ac505b8082029c034806b1fea021c82cc4830df640da40ac8951029415e37a82a8a0ab02fc06f50538d161a6425744b5896a1a44256474581461d1427a505181b6413e1a98871103d4136229840701ba40d420c504b824603920f7c61303dd4126411880101de07b40aa827d010d411e34986a509614116521884b00be107c12285f503cd3a7e74f8568a08722544165041883221fc405503f8172148a684cd091a9d40f60598520a07711b422650398d161a6425850378da23db281ac87f104140ce0958586a06300c40148520a05f18c420d502d8f5e19d2815c4590f7940a61728fe2a04f1e4c37a81ff0c4d409634886a504e53dfe3678f7ea047128c25486a6869308340858e5286830d243a58340a043132c045501f81a6010c1c48150a03b034c3ac501b817e037280cc2e50eb1070e0e181e2a02f180c0f150158c0a19da809c0c701c9404619883290eb10cde19b87589f533ea406e500f8c0a10a2806c0c101b9402e2638557088d4026021806aa00f013c0a550059002210a801c03700fa0174800ca43101d3ffe06d8fb501e13ff620584249ff70bc400d4ff98f1a1faa03fc03700fd3f367e688109067030c09c80f1104e20ca7fbc82f10053fd602080a701113fce3aa8747068d3fc63e28fef0fc3231c43c89210fc13fbe39687351fdb381c7f5cd6906f53fa602280b300d53f9e10f81e29fcb08840f04fe38f120d0a7f0c15d02123f440618811104e03c27efc60508593f7645c879e9fb7149c5514fd98ef615842a04fd78e620dea7eac0c301dd3f4e04b809519893f4601f807c9f9f028c04c8be29f9b209c0774fcb8f2618b27e4c46116f51fee3be8e331c361fea7e3c22f0515325e2338c969f8b22e448f4fc38376073a7e0c26303c135f63e682ed1af93efe09380ea9f7b04ac2c0802b036d3eee05780709f7302a40464fb781b63ed640c88249f67029c0384fb18dca381a5f3c16317cd3ebe17683449f5b083c7294fab85da0f041c84f9985da0f647cc8f9a9f53202440e4fa59ca63e927d3c7770fc53e9645b856a9f473b7c1c743a98d9e0ea43ea4fa18f123d627cfc1ff06953e760668102921f243c100801102953bbe1af8eee9f371e3c1ec87ea9f331a6c1cb4f978d9e1f527cac6cf1f270ebc3ea47e78dca1f9a7c8c6f30f2211143124f8f88f219da7c6c1cd0ece17ea7c5c68707053e261de87e29f0b0ef47c24dcf86b60b946e74f87873a23c27c2c6e50fc93bbe1728eee9f070f041ad83a307f93cc61d28f309f030d941fe4f7f8ee21f527a1c62f0bf53d061e383a71e823d0c3ea4f7d8f1e36627bdc77911f13de605a81b69eef1dc47bac3ad0fa93dce177820091f70edc11788fa9ee30b941af831a9edf08c41554f6d84621a9a7b5c1cd06053da61738edf1bb93d9e23f86e709813d961c487589ec737ec3f14f5d8ae63d727b0c7731afd29163728a449ebf1e147ac4f5187863d427aec7871eb13d6e3c18f598eda0db43da4f5783ba182a7aac6bb14613d4e1738390872709041c94f5184763caa7a7c0790dce0a2a640c15702b632027a6ce5503413d2e018802d0b113b4603c86e71da13d2635282769e8f120c2e44f45805200b40db4f438d161a4c4814f418e761d0c3f5869b071d3cfe33f87de9bc7378c1614f3d804e148a79dc38702993ce613686a69e6f20643fb4f358d9210a2799c6fb0d4d3cc611a838e9e5f08d47954f2d808a01a2795c3a31bb93ca63ac840f08493c9e1e18efc9e4b18bc791c42f0c493c866fd87d09e3f070c0ef4f1d8816111a78dc7d11cd20df278cc6f10f1611ac78bc4790c493c562bd865d0f613c4e0ab8c849e23338c66f84b917dd3c3e0668dda9e1b106443f80249e171b1c3b787d29e133b9c26f4f07920a1e74782c8cb11fd3c0e6738cdf0a7a31b247bc8f712393c061a6831a9dff012404348dd8fe22402457c75f0c661e7a44fc47f0a4e235c46e8e25113e22bc2c684c102c6151a430c8610ff13bf611d838e9df70b841be4ef98092023a77bcce919ce1e6c6674ef58ff221841604ef390961062778c7ed101d3bbe3b6831c9dbb03cc41187ee9d5f012472f4e9580920222165c2cb059200ca739c6cd0fa539c61d38d949cb302b40464e0b8d9a1f526f9c0b7036d374e5f7815f17a5372610f81e69b771da43d94da7844e19c26d1c2d3059e00ca6c8c5610f3935de11783829ac7089c33a489b913622ac2a04d4581560232684cd090c26351264bc40b0895218e3b3886296ef063c6dd4ab58f7e3aba552c7cb1ce5246e3e28e7084ff1b9c13f47e78f821f9a487c2f1192d24262f58ab4920f145474a49058f023962481c7c91c1523f63728df291f71f146bb48f58bd63b721b3c78706cd23ce3e68d9091e31f146b147fb8bd61fea474c2251549239e1768b7691cb11d46e448df8a92374a46ac1251b4523461f68da686ff1f141bf45f98bd217e230ac5eb0c291f8e3e087e28c2f17ac30b48cf921e233a3ffc91b0ffd232e48d88d4801b23a4006488991d22222424c8e910912026474880890bf23a442f481391d2) (ReplayFast.packedGroup 6 0x198435f871aa3d7417408151e9834239441ac51e7866a0cf43ac51e588d6111a8f1c83b0355478624b8418a3bf0104053806a9eff06147bf51dd844636aa8ecca43109647628edc4750bca161a8ecc49d231b1064002805c9b43010c6d04ddf818e46326ebcdd701c90c566ef80e4860f0c541838758a38f06248e351d7893a01728eac027005616228e9c1571e9947462068426a39f000402e4dd79bae377a8e6c4071e190c5e11486728613039c18483170eb1472e087900ca3930c3c6db4045808a011c35351c78aa23dfa8e2c475024215442c051c38c0a109a807c473201d4706143807aa1f7085c87d51bf897201f2141c163050601ea8dec1631fa146ee089846122d905e60bc905aa373062c77f405f806e126402f4f7f82423e7274cc0a700d13a5e0578032898b131426886a6953b0ec47bf4a719d323a5c54e859b14e13a6674c8e96a36f27148dac9b90b32263a8d9c29105361a9a8d8c1891f3946be29e80f0a35b02cc251804700d946ae06082fd01b546a6016802f0c3e19d28d3c20906a540562399014a34b175c564c1a3159215a28d1c6030645468609085510205467e3fc919d90e20d4a8cdc4590c261fe442781f0a33300ac01484290032078a7d6c10d08ca3eb28cbc1090186055c75280eea32b03048c9c11301ba3a6c2b440d18aaa0344081519189ae3b5a8c7c20d06a5463609380e4a317136c2234d8b8056362a0e9c2050376074a8c4c2290442182a8c3c4db1d2946167da80dca307012c148808aa303068c6f280dca2ff119c26d8f1c9b1f02e46c7517d852a0804008808aa2f711747295179807e01ea8bbc1971dcd3f864a1892d077224a25abc53d16290d5608a83549667012470c4afd812a3f8213cc69f04f12bee57d8b3316ae0bfc57e4af3812a2bca7c9c6cf0e7e3e4a13cc2791fce09da563c35f158d45d617d811101b545ce0838ea1817e03ba598cb311d422cea8b8c2ff1f8545be3a987550bda1cfc1918e19063a0cbc06b516d9ca6207406e516b814e01040435145a28a06828b4c00f01c9456e729879b22b5459e04d91658072016a7f3c5ed0be63f9a8b1c1270b114586072831ca2bf11c4214515d863a0d1457fc11b018a039257dd15d15fe0be457d515d85f60bf459a515b90de0d5a598c20f04162cc28acc09b01462ba28abd12b164545561898ac6a2a70104045513188d644c28a8c46b0b11453e1418af4a0db1aac836512b8bda17bc895514d824603aa754c0f11d5215a289cc0c701d144ae8959139229718dc32089eaa293024c7295147900a068a8a2c839104603ba563c5ed0be6446a561cac3158219045634ac38c6618dc5615143801e01aa8a0c10901e144fe035800f01cd44f64df8633137944ee5c58b850f362d7289cc5ed0bde27d431989eca26f17642eb8b78a26b133c7fa51338bda17c42144885910a1fe2898c5ef0be21534225512f9486016a896c46f084d2d6e59d8b0305fa2d6a895c5ed0bde44a64f789fd0c6227da893c12501d5448e2f685ef22462702892c02510fe107a891c9bf0c6226f2890c46f0166129c2914eb787723adc4784ddb8f7a376a430c861057d447e19182a8a23b02cc28d511b8442078a88cc2c70e35445e063911580863862889c5ed0bde4446017802d0ce1443e23b8717221b02e4290510b8dae1ddc7034f578ee63d5a726c46d1c991ff63fe8568a2131fe44388dbca20f1a2c34982aaa20b1b2c6bf45538242154c881c46b0b09393610e8e4ca203102c21448b7911222da87fc3cf080143f641d881901b5376e41e81a8866f376c19b50fb837e077a87cc0b100d13f662938fd8a1ef0bb43c98344a1eb0bcc11f838ea1e7183c1118d7ea1031d7c84050f1816e02e41ff50ef8d86144c876c0af096143ae36184ff09be416c25850e981523bfa873c7150e221a9a872c5270b19438e1e08400a1c31c841fb87b8a1bf364c019866b0f7141d683a88fea1bb08840f34f698f223da21d4c76907513d0e39081c91e85436e0c785cca1b31acc3198f00a1af204c41a50d58f120d12869c6c10fb1434635d90cf9e421f7a866d0cd0f7215ec2be87239cfe1c86391868b0e41433628b85df0a2a364c3dc50cb8d86143c38c49058bd62412727c6c11c9d43263758f9aa18f047408150c58eae163c6a9839691bb23743ce50c38ed239ca783c6d90bd618dc7834e9d8f7a3a72860c6410f3942fe0a18390a17b0f3472550bb8cae28aa6bac7cd1ae942e648f88b90f3942de11a83a51ae507763b981dd216b0eac18d50b384020d0a83fd07f0bf542c6403805aa15f1e747828614a15b381c341837aa1571e7c854c8b911dd429e3c88624a14b1b043e950a38ca21ba438c4739839a1ce442085faa1433f14703509f8446079a84ec4730859426e2198eed124221cc25d5099879a1faa84bc433121142563e4878f2031424e36b86af09e21c0a848c22d06f5423e3668f76a11b18bc1588704a1171e4c3ac506d8dae1ddc320906d1c0d4226139827905a601aa780c921123e210445c85fb0f3e072478050878e960c6a83cd079124142161738d810636049407248ed86da1ee2467c8cf11d93f767ee891ea10719042fd907f0f3d420632085f8a0ff233c480507d917241ee38185d50f3941e64628704a0ef1e241af8dd8a0eb355c3ef50738eca0e743e850719c1a))) (q (q (ReplayFast.packedGroup 6 0x3c563c28f14915f1de44575299899e4a6280bc223202d476e09591daa38b177c8e25015844640528e1c47323853f0e1028fc2a1031aac84042798d1a09e28c3c18d230d40a61af9028920b1b7c48250a38d7e428a805c469201501fe049807e9f83087c7e04fd381323f4a7e7c0a51f9d23d63be88f4953f041c54f4ead84323ab2473c78911cd237e20788dea543029c9504e9980823a6295fc123202544062339100a2a7029c8a952bd88e244ca78ec4671e3915b6347856c9bd3119c6f452bb8df6021415752b987b235aa938c2eb24e14ade6c4837a92070f1c48152b58f1e1faa959c6790cfa3fb20eec2e506b60772958c6610ed628aa343c3af0fb10a3603c86e7077a381c490885910e60a3434384c0a55f11e42c4414f844a053a956c427002601b2955c21f03bd4aa623b8717254f089c33b48b7821a101c29e841d116e15aa952c0b300e14a8e23484c708994a860208ff50df6021a94fc185253a1bec77f529d830a3a5294dc79b06b14a660c98e58a52f04343de4f6183be3d840f041d1841617dc0dd81d0a3071dac305404d8156022c8c1804ca52b1c4c13282dca52702b42679291831a3a52947c6fb09bd3f7e2398fdea51b030408980dca5170854944c1190f794a1e362871ca50b04643cd856ea50702c4923528181563bfa450c8a109e949fe24e9002a0cf131c2a690670b0d49f60ac9178a4f71a2c34d8272881b10342125279a47a26e26c7c2271b1d49de028804f0d4d49d605c82270e2e0b72939c0b70a454876059921ca4e30ba400d526f80320782936c4cf24d702b428d52698dda120c933c6c30d4d49960a2801aa4c7047452943e38df20f8c3f55261a366497e0558ee6a16b0b9485a525d8e821d243da525b88d211227e6d1bd01863f32156c80d104601f400080ee854f0ab434d82a6a4b335bc3b4877112e905ae0b589baa4871e249215257924a1f92929c5930a56173a928c2c507f549163e584a900863974022523ba47612aa91bc3cd16dd43be79a84b0895b12b425886c9220143ae17683c1248538f637187de9b9f17c42f6802f085124560548e9482db047406891b10b2505ae91e882f138a166c4dc898f090e05ac3c783cd16de16e44e089a31c7a1b6427585b51f7a26dc0b68593122a270c2b08d4a922b268c4998d9d12ba3be4922416d8d5a066c9298913122a23143f987030bba18bc2b09237138505ae2cd898f090e271c0b68dcf138243bc0db8129023a24cc1a09259123a248c6b387f1106e05ac33e87cf0d76252c92b897d077621d41bd813105be164c3a4834482d7121c87781b7025204744e392510f9624cc0cd92530b2604c40b5897d028a0bb40a38e19068a1e5487585ce82d70eec839887502d625a41cc873b0e960c7292cce611f0a26fc0ff895c9b9f24cc2cd898f090e494435686d71b9e1c943bf87770efa26dc4e189bf0b66268c27592591226242c4628d570e063e14317902712b949663e883991dde25a41ce8d6d12fa252c92bc2ed1e61373e36b86ad1266166c4c7848724a2066c7248921123e247446288b90fe2494c6e787890f26270c4df875d0c6e41ea6e7c59b131e121c2c981311c92248c41b891d0fe2247c45c8921118a1b5c35687cb02d625f40a282ed1e62051c70c875912961d6c6b687d112d20e646e7416b877641cc0b5896901da49561ad8dd8a4a71d24862897d20e625a41ad8dd9023a03420b6c9c71266166c4c7848724a20ed41f483ef07da05b44db85cf0efe3b243f189c11242247c48e86d7118a22e43f886ad078225f4839896905ca373c3ad831ca4a3048c07290130196164a6e7ceef1b9e270c4de864120f505b61da8487033614ac2d98593134604c44648923106e05b403c83c912b9493e00980170a6205242c9524d8e860d12875c6c30dda13fc87584ab0816371422590a32201492e3c78b6ea49302bc923c04300d1491603c8c0e9c7b02dc71e8520905f06c4417923d9376165c4e2482f905e48f272bc6c3044e1c5c72b84aaa4870d941a252418d5a41ca91fc75d219d48f60d889baa4771b4403484b4a4731ba431252378e921d043d8523582ee164a417c155137227143e5859b131e121c0c1818102ee05f42db85bd0b7639742c989b7138e268c3a087570e9243143bf8eed0dc641844be892111b620bc1dc895d069607fc0f48df7137d20be6038c431962321401f80bf203604e441788169d4302fc750501b820e406a919c5570205407652191fa81ab035480e5231893648be01b809300b948b60dd81eca457116c7295147a28e0172914c46b006546fe01f91bea42f028c0848157242d489e0b391bea44b05f40db5223832644d2910c4690996111a90fc4db03023fd274dc0dd1d3615aa90ec4a700d53a2601c809f1d1247f290dd02b10223f428c7c2fd231d48660958588a42f394c13dc82901dd09c6138869304f548568218438a427005c80752118f2619ca907cfcd22f1422e00a820105e2422a906c17320b543f687e81a2a41711cc214510583be44140f15209825a1ebc23c8584a40f02bc0355205815e01a2901c40b08ce1092900c4a70a3547fe2388580a3fb027c24c805ca3f700e402e4ea58212055c75280f0a3f308a401951f7821608548fac0ef23e70d648c2c87110553a8608391851d4147c60b88f9ca3df00dc049807ca3db) (ReplayFast.packedGroup 6 0x234c18253d58a5a156a7bac6c70ede3dd29e9c3bb21214f461e08e629c8f0b3472353cf85c21ddc7f6c3b90dca08bc7f653cd8a5635f29e5d277029137f61e58dfca7931a9415547398eee1f042f486410e714f1e03982ae919b362446653c585ca0d6c1a153c383d23c129e0c91d1ace42420d4c83903514efe328871aa77b066c200535b88fe4d6a9ddc78f0fd61bdc2e453b9958a03d29dbc2d502d60fe29dac69b04ed4ece37292169aff1afc6bf53b18d8a09d2928c3ab24a13d8e0fc83429c5f3d8c6b64d819e5e0bb46e883a306b63d44795873b0f2643d41c88d810d260c747178aff06813d8e3bb8f62a75f0d0c0f493aaa75b07e497853ab8c6623d29d4c6c504ed186636e8618a74f4c2c87a82009ba342dc17683a306b649541a18aff1ba14d96016836126c94e962da92789583190456053a39bde300e1db807918054e8611882c520ad4e7e35588c6a5d30304828460b83be4ba4305517d843245f29cec3b725354e6e0548088a73302d49cbc21905b948de3c792369ff70bbc7fd53959a6634d43cd8d1ea7274a94988871ea7230c2c3ac52dd82364b729c7c085054d4e3611886c5058e4bd29c5c6ed09fe1c729a7ce5d269e164a9c4cd5722154e1e3c98a32a70b085c10053838dae1ab479050ad8f961bbc6d8468590ee247c856467f8d0a19fa720c6ef1c814b3e37792cea70311c42c4537f8b724b2a9bec3e116dd4dee1c586a6a69f14c4299934f0d4d12be27f8483095d10b6237842c9f6f02fc0838fb6a6734abc23c9338a6f31bc43124f6d8d9e3e4c7b6537788e210b29bac2311ede4bc47fa93729c474bc40fc8e22a6e706fc13a452f890e12c206bc0ff0a5e035a7bdc5eb1ef5160e2c19371827e04ec70c4edf8f2a3b7a9b7c81b11494c96258932509654db61ef8e66a6d71b2425853698de618929b3c0ed03d20d2a846c1fb21194d960818344a6c71dac879536188c61ef29afc18906894d763c28624a6b71b9c46353178daa4c5a533ca6709e94d660df82008c2f1b5431b87790c2d4d5e365860ca6ab37c40d151478072026c8a34fb79f6e03ba87ec0c1021e43f29a9c6370ef21e7a9a8c6d90e094d3e11e823900354d3606a81489ee31db47b8534b87be3e7a9a4c7790c294d1e2f586df118d37466e88318a68b14ac3ac5343803210848795341876a4b8299fc42909694cf60ff8342a5cf409c9738d50a677028c7525339805a19da99bc5a5249d4cd635881cd0c82420c2fd87311d614cce35586410e054cc62738702919f233c381532f83d20d341a1468991161a22996c6f10f16189a461c7c5117e230c47c8e6b0d0a0e0a995c4710849227e219889f12094ca609989dea64f004c00b8148a64b142c2145323890612c2990c01702a54c7e06a81529b5f1b0c6d7531d816201b298dc6bd118d4c6609290129c8b1b6472253178c6e1c12569c64115a5420e3559082a62b011403553138b3e052a988c0b100e14c3e345869909554c3636d8704a6170f546b04e1d80263872984c01701d14c1e02290f8a60b009444b84f4a607049c07353018886006a97fc2ed1bfa38e4881c21b04013c5e2c291031e2d4bf605992469197232c4754f098d361a7c3528f08a5f70484081505783fe415a7cfc7931f3d4be606a814aa5ef09dc8ef82a6a5eb09dc8ef8f6e8827104c29a52f38eae0e242c952f18552397c15752ef80260222962c2f3258a0e5a305c6750c154bb62c28121025a0d02974d0f3006211cc9744e2f9c5e0802975c20106814ba60ef860a9e0b1de436a86370c2e3c143cf51618d6209526aec6df0866227c30c460f8c16357430750f38c1e43cc0ef508584760f6c1cb406f808601ba7f2ce2911d536061739085018e36047f2831ca10b0b9c84281e1005a08848b052e7845211b433b52e585aa4b8e362871ea10f1cec8434e7583fe4b2c1a58343002e39d2970c1ff0f26409c1a1862f069a1e7a846c6f50552423431352df8476377296ec0c502054b6e35987630bf54b6636884b29b3714446cd52d78d56190442088c52102125c3814dbda0f20adc15c8dbca5ab0e7c4a54dbda21624844209081123e22e483c86410eee4ae43ce811922f621bc6de52b98c823f7488550798dae1aac885864120f13e6e7cd869b25714b4e3c187ea9ccf1bd481381ff0c5e399a95bc90b0d064ada968c2351ad54b3e11886c50d4d4b3609987e50fc61a0c340872f12354b2e6a89027259311b422352c79ada37ec7c252c5802200540a552c38fb235bc345873b0fd528be35a86b7145d42ae8558704a5833f148854f219e42381a743c5151d0d4a6e8398e691f0d4246170839b2121474e08491d2a0d319a48344fa38f9a3e8a833c5df20cd46060879180a34b045c8d24e9b82263a6a8e6c4532399466e105919a86130494184505182224142783c7811e0d3b7e3e68ede916f115c45b528b82324a6a93fc465251548fe049927e9f9b058c7e64ea581863a92913c099244d422e716908aa42f1ddc91f51d98186485a84dc09b23b10a0e01f8282a0bf045482f4ffd8dc6426a7f7c46f1ff919fe33f8fee9ba3085c6e85295844e4a52942c465250942d61ad90b4a35704448d551bf813246fa8d7c10d235d017e04c805ea49f12449275171840a45c28bec0ab22f9400e0499002a0c7048c83141ef841607ba816c2292059)) (q (ReplayFast.packedGroup 6 0x7fc50b42c38ee22712146c1e903fe4eac557416f8dae1b9451e40779ea2257203ac77727ce3f14860400b9b0224cca358ec91242247446d87f102de166c760800b12fa51b42e9877728d60eeca16807528ce257203ac77100ea01dc93c4075a8da51ac3a1873b147201d453b40778e7e257496a90ad138101d61ad83c9275d002e4998ec928d651b40b7859b123e22e44908383001618cc4df400ba8da51ac4998ec91242247c45c816f123a1fc42cd8ec10b2e1ddc1de942d0706192431786b3108217a44be839f2846270411783bd28da1ddca3582f70eb61cec3748a330c4a07a421787e711fa0a3403b80750586217442d88470902002c204942a870751ac359884128da1ddc2f482f70eb61e7c3ce92db0bf204642b2820d12fa07aea11835308123bcc435416f92663b244918837123a359c48f88b911562484462887328d61dcc3b6877114c64c1c0f58aaf02de1ba43798ab115562a2c355943e82df08bc1dd946d0eee1dc439d816f0c5e189c31281e9085e23f41468a8b1f222a6c2b085450a82058c1c1416f845e1b941dd946d0eee0bdc3ad879f0f3a0d3408c856502de07a43f388fd042201d4884416f8ee251b42b08a9b0e861cec3168347085e11140768a8b00f212fc2ed816e83d724cc7648921123e22e449188370ee2298c98383bb11b651b43bb946b05ee1d6c3a1873b0c664eac45787fb0f3a07a40f5834d0232115c1a380ed06a621bc729819f00ea05ba983c77111b651b4a3587430e7628fc9838aaf275622bc0f4834d07920d0a983c77128ce28fa764d46d0eee39843f18f850776260ca338a369c9b1dfc4e74dfb9bf61f926e8d3e31d9112be39d876d0ee61b0c39f873d24d213fc24194810dda4f146e891011c9a12bc983871c9ba31cec9e281c509be012c6e88242a9031bb416683c90e3a4f14726829f09bd51fe1dc87e49d93503428786c30ee61cfc39e86ed24d23b242d782db1e12440498384aea8fb0f2c6ff54758e821cfc39e873b05aa100c183836906d63a1ca3a431183620c42a3dc22b11c551e61d58f4385aa3d0ca3a4fd78fca1f8c3418fd6a6cf4d9c2a3535b845e4d6a461c8c30b192dbe1ec8b6ea8ef24847c254758d8a49ec38f47e18f821b8c23e87e0a8e721244374a218c62288285fc3a3217d51c61ad83faa8df1b5c3f24c059bde3012a36c76d138550f6318943c9c4f1dc45384311879e0c4471343838e6e0e0aa35c773137936be3778daea8c71ceca315469879649529a0d3410fc5519e1ad83c90e861cec99e54658e261a9a85fc3c5217d518e1e08dd086230c441668dfea8c315442bf4dfd86b637f2928c3b91bf13f761ad925095a31ddc7ee93e695572ac455986411555221631b863115a1193e442864ea8bf11ac225545d83f208e4154545b8f0e1eda77acef50422084c3cf53bb879a4eea98fd277263d47e623b91f89c931dfc724545986ca1e243da545781ee0d8c1a254558eee1f7aa29c7590f5a1622a28c03700f5513e1339282a89b1da43e9544b8246038aa24c81d01bd3cce11d8f32a81f02fc8b648bd877622f29f0c5ed27c139063e68e40a6ff16d49bf4db18f9636c29a1c6c926854b1611f92c49b5f1f2c6d7528b842a4a2a913c03f244d0a0e04b8282a7431dfca0750d987924e8230cc77d0c3112be36184ae9edb1f1c7b645838d3e160a7c6c6b71f1940b623c902c9eef1b047bb47638ec64362780c75f1e013ac635b8f8d039a3ac2a23c10f22d9507e1b4941e9c4f0f3c713544588ea146a9bcc01504851e2e3c59378a887143c25884b52072121490590ca9caf1b0c38c8e570e3d28d61cd8a34a883087c20150a98c824304854943f8db213ac381543d8daa1c0a7ffc0bf1ffd50ee117837a9c8b1abc72253338db213ac99954398c5e4b6a7c5c40b084d38966b38e251f15446636286ef223150de2758706a86b13c43578706a8671b5c381543181363d3298dc6e3263550be3e585ef0dea36c2a16d10b123e22e483685d521813aa60868ea8a857073c2fe4f8b9f161632a14c5e90d6a508aa13c6c51d75509634c84b2a8471f14372822f118d43063af90c0a8431b744fa4a6b89d613c453553fd8f8e4ff297ac23125e9507e1b58e86a83b25541cd89729fd30b54138927b04e63fa497252cd810a0f3c16286fb1edd22f645e8d692599506e1669419879e37faa0bc2310dde0b1c15446818d021632a06c50f281950562738a8aa82713c48364db3808a36caa08c6c11459503e3718e06a81b1b0c723540b84b20994353540984621b147238a2d04e6088c74354078a1e1c82a02c6590f221ba421f8624857f217415f44218d92387c00d842109553c8635d8f20a8074acc7905401875a4ffe3b88d6ea7fb1bec7b650a78dea429a9fdc6c50e354efe37493bea7f31b3c3ec53f7a60218b29fac68b207212cc2378520a7e7009c16e53f18f1a36629e0d3c122153c9600a8148834f11f43818f25097506960d2801d034d423611c908ca7df0e8479053bf8d7e4efa9f6c4770a354fae3e2822d263711f498d53e98a5a4c042ad92af0c494f9e3bb8e488a3f147c70953e5859a3b229f1c2d51d914f862f7866d17154f7e2a88344a7bb37341a3485390a63b4a9b4c79326d1481e02192069b030f046c053db85624f661a684009ce71dbc73953d78772442a469c1cd1f1a) (ReplayFast.packedGroup 6 0x1c436280449067043441945fd81a2164a257c1e9278d0c1608f91b084a7247c432892110aa210435b822d05c20e6c3b381cd1f1a094c18184af060a17f422f82131d852a6e1cf822d07722a66372889c95170ebc7084a878d764fba53dc3cb28ad29de70d88f494bf11a42254a5d875651c252dc72b0fa123ee3c088fa94b30e641cd925894af07f47e54a3da12235a49d04a3b856a391251cc5e9273d1fd63fa8380946f17bc2f6867294671f2c6d9489d913a28cc3958fea9467381c392889c9463392c1004a2f879a2a743c7800b075a0d6c9e2831b1b2a3732514c6ad0fa1285e39583808c4f18b431384112591283e356929a9417088c0f0491585e608fc1cb490385da002c1ad83a3063522ee63f815d17f51a066ab88bb0a4e1a0470948fb8dbe37da460c6d7219d22be2488414913f08741a0487b85da04043ca92ff28ae4fa242ec6eb120520de3e593448ee70ebc9fc47378e6e1cbc1dc887b1aed1dc69599403256e1f423b6c00b1ed11b861728dfc85872fe463e815d199d0a363e286e08017002c3b98771058620dc2cb8aa680171dcc005828d246e2a82146c00b246e1dcc005828d0b6a2a62146c73b00161dcc1e6874306b60d144608a1910ba2a24457946d113e1dc4a35876d0eb614dc2b0857f051a2ab4a3393a3147923063b9800b0e764df42de8aa0915f1dcc6c0800b246e298244fc00b0ee21dcc91b8aa690bb1dcc00588370b722a8241bd23700151dce16187710ee626ec3fdc59713711dce3b982c328da1dc4a3586b300161d6c2da89bb0c8250fc47788b90d6a26da3b9c00b0b72268a3b8c00b246e1cec0058d9912ba002c2d689a3001616c449986e700163604a36946b0ee20ed41db8e4b14c216a42d189830c82296c52e8779113d1dc66c0897d00f21cec005946b05861acc3df946d0bd21dcc3b685a90b461b8455086410ee11b86099847f26b621e446086e111f51dc62d68d990b6242f41e692550cda3012370c7370b190a363bd84330dbe0a3235ac77b1b2106f636c81bc8bf31b8430a45458382090a005c00b138d150635284aa897f05cc48a44818eee4b04860428d8c6642ba0dec641266105be81389be8017002c6c0897c801705bc005895d0796519c24089be82df12fca36828d037a51ac359816f0eee1f042f482f70eb61b941dc87df1b7a24849ad89a31ba2270225fc00b051a16944dc428d80161dc40b792790e821cec14644af84ae027412943118b5e269a123d19d105506f63e0946d28d617a43b9876d0ee20bdc3ad831115161b8c2578aa308fe12fc5558ab127ce1aac03a8ad11242247447181191082231484085fb0e061c1422e820d048e06f42768e90897f1dc40b7800b28da1d0c25f855d0a8a2aa42b085408a8b06c428785e6897f05bc3b88311151612bc551800b28da1ddca35875b0e861cec71e891f115622e43ce862f0c662abc25f86e9155218942178fd90a8337f454d44af8622002ca36877728d61dc43ad87430e7616945548837123e37f41e59255115622e454d848101da158455780750f3a1514558862f0a810c4625b877102de1254a36877728d61dcc3b6875b06222aac55893e70d561b5c03a8ad11242247c08c8841118a22e484085fb0e061c1422e820d014a1ef4452907b09e90c460b7800b0ee237441e5835b095e0eac9db428d879649540c48d7a82df1fec005828d06222574146800b036251b43bb946b0ee21cec37283cb06b6518c9e285f91bfe07a41cc83ab056228bc90b8a63077205ba146c00b28da51ac2f487710e861cec42e8a7b0d6a389c85f85bb14c62a2c41b847d1242508c46d83cb278a0a3451f485d931e216e2cd89ba906f51b43bb8e610fbe1b8c3728a8728ce28ea3fdc8370ff61dc4423ca791562166c55348378ee21fec005946d0eee51ac3ad93e70d561b5c3208ad112420d3446287030e0a0ac453885bb106e433c1cc882f08051fee3fd8771236d20dea0a8a7a8ff7169400545f987960d6c1fe44bf8dd2432a240ce61123e22e446c946d28d61d0c39d93ab265e22ba222c55d09c2179a1c1c115035639441a942bf86b6100a0f5c47d285105be11787e6801751b43bb946b05ee1d6c1618383088a12fc005816f141628c41dd86d703d505be3ad946b28da1ddc1618383088a12fc00582f709021f8c49085f902de27040f5c7770fc6248442086b30bd201d483c92b920da4b5c84081190422029423087bd03d60afa2fcc8db28da51ac3a1873b06b643641e4834303d24eac4df44bf8d663b048678ec512161b746ab87e30776282c50790d9142d002e1618445073251aca36800b097e21041c186b3137651ac3ad894b0d8a51d4a3c81b30a1e3a1c0ec8fe8897f1ddc49087e309030eec4994445870651b4161946b1b0228a42228399097e120453045418dd23c8a25fc6b327ce1b5c32089211082231484092db0e061c1420b8497039213841588a57204a1b4425544819b020b0c0058a5f088a0e641c18a2928da51ac35987770eb61b1416a94751d76296471e89211082178c7a14445a8da51ac35987770eb61d0c76090cf1222242c36e86e51172355c4c19341146d0e0ea3682c328d61acc6c087770eb6102486786e5070510261cf897c870736044be946d058651ac35987770eb61cec1cf8ec1219e242c36e8d570fc60ed41dd93c5141e)))) (q (q (q (ReplayFast.packedGroup 6 0x46745c58631226e2bd4476c8ed22552bd65b6919d16f218c42f985f11706325c08b80c51c5a006c0208af48f6f2db48ce8b8b16f218c489b87470bda17bc2f985f10e7e1edc5ac915722de3b6489580c51646006c0208af51ffe38b413e8fc1169a4e1476a516f96da467434a87550bda1a342f9873f0e3a3f0418d8de7001e4f528abcdcf01d53b668ab912b192f18c45b685ef162a3b647528537192d373e6e78b6c91a71d9c4694e8b88c213d47458568a27705648df50ed82ae395a589c11702122c4a5acc117022a2d62716c63102b23ffc0d1827d107e394c1018e2d16613ffe0ac935524f92bce0518af29fb3065c0434ed996462dec58a933b16af2e0c5ab8b729caf030c7544b8ba7c62db2318c631165a2db47ff8b8b03022bda5c5c5ed0be22e2c71f942921da109a5c5d2bd15ee373c34a869d0eaa02a4a3391df27c601047fa8e991cae021c2d08b8b029a0e947934b8b858a3b6434a869f0d1a50945c589fd22760fb41f982a904e645548b74b8b9fb22e2a876c69d0d1a02dc8764ac39586279a7ffd41516d918c63188b6d226611bc2f784b71bd217c42f6920b1ffe4af43a3873f285650b63d8912a9fff2dec25c8b729357041c7ff46318c622db4a0a8b6d0bda17c490580730d2a1a74a1684df16e61a542f6868d0bde26b4a3189aa8c6301cc5b686950d3a17b42f7842f28ae4f8ca0a84df16f626b44d58631285626baa07c107281d369e2f685ef1b4d4a2622b92889b4f1c5c6d354678d3a1a34258842aa8c718c438c89aea8af1a74217869500e6138426f89a2a8a72e2c7ec8b7ea85b17b4880542b8d2a1a3438c54299b9e06daa12d19d16fd10ae2f685f1085546762f685f108de46728f8c11d23e1508e0669114a82b11bc89954038bbe05dc05b93ef825606da9f4c0af036d4f8e2f685f124154f56899802f01c94f1e0b881b6a76f400402d53af88ea160294dc3f325354eae23a8586958717b42f78ac2a747031470c5169a2d201a283dc0c520f5297e2f785f114bd4e8605481b6a73f086414a8e2ca31f04448c7537d806e016a8dcc29923714dc605181a2a5ab082c3fb435786ae51cc0e752c184d63a62721c0411bcd07b610481ec82f71a5434692c11c8605ec38d4e43a5aa1a345168e47043a390a96ac2cd06ca0f2496a8400a24f18cc31889fc9c1f1c147078a289e471d1c2f685ef0e7e3c8c3d94a698eaa449a52ac839034128d64bc8a07073a262a513ca2714d228d452a5345961a2c543098b0e9f934d144ad4b71a6e22dc25bccfc908ca118c5bc4fc99f922e0a9b8cb7b0c262d12893d37121090c3e1879126a6b72e2c5b685f716794d164c5839f140d23367c688cd21214d060588032a663118427c4a3788f2089c51b4a498d2a1a341f8871a944f289c1d0839f14914cbe34a868d0e3d4c1e10e8200a60311e451b52ff88aa45b296ac7470eaa0d141a1811d0d2a17b434685ef0e3e1c6c23b80b7043a41a433952c18bde17cc9604583859a160a960c2d9059a080295bc3c9059a100294dc7470e7e1ed292cc3ab080546762538426a29f17b42f9821f05ae078253ec59b14f944263cd8dec9fe70c8c1a14ead8e8e1d542f785f3068a3ab47f950cb8d1a1cfc3e950bf85fa4142857c20d1d3941ee0c991a0a04b1cfc5154ffd81420e0a54bc6d50db22a5a7f5c7470eaa0d147f983c902f7087471640538e8e1d4c3aa874d0e7e05ec0ba80529fd317b42f7802b005219c27ecc70116a13da62f685f304c23d5610f81e09e8712c42154f238f6a11e46d34b33819a2cca782c4790ce13b568a78b469d9b0f242004ec9a16e252a728d1d51c8b11d42904e4388ee28da71cc6930d361c6a559c9fb140a18dc5004a8d813621ee08781a08b071bbc76a40d79c2a38e43708a8d15660bb4080934b0b060f5c72187cd10f60e442e083f30b560664045802b1c8a03ac06b4e4583fa14b43ca94531ca121ee546813b10f537de6218c35050a2f0a43dce3903fa0bb41eb852d020216ac00d8e5115664d2c6fb887b0b121a647664ab387ae390c71c8101025a391409f813b1ca12a3671c83d71c86086c9d383a715662a342e189c6956737dc08087951d922acc3b2946914992ace3ca810115663b263b0875d28d2293a546c3d71c72390c10d93a707320d340f48a8d1d923c8c7828f43216e27fc7aa87d09e87242c6ab8e609e4737dc76489fd151a0f5c71c8e4304364e9c1cc8a030efa1b74779c6ad219d3b2654682ed07ae1e54a2b83d71c8638e410d93a707e23b240f4862f11ea236448f8e609d930f5c7218e39043616dc3908e8724f13a0e23a8e870b112a4e23a8e82951b27e476482ed07ae38e4721821b274e0e646fb834d0f2a16dc85b945707e23bcc488890b1172355c4fb87770f3e18bc3908e870b823014549859715193bce3e886bb12a53b264fa83d71c8638e410d93a7073237dc4fb89f90dae3b1635692168c33398470d86189c8b0f5c7218125025a38e410d82ed02020e5c72280d704823942748ccc1174609346634e518f2a07f498093d49c8b421448a82009c4f00640fe84489bfb1eb46ea4df787ae0d947214dd18d1650926dec5d90bae352a6d9c7870b11364623e8ffc980b1b8ca2a4ad18cae4d72556c6bb28f52aae00b844695530b9c85f4aa7a3663b9a551c3bb1f1235a46bb4aa180d6) (ReplayFast.packedGroup 6 0x35d49a648ad8fe2359c17090730cfa0dea2a3c5270a8e3d9c43988ac9c47051c34c848d1c454086345869109bd407605f8107209940465db849d1a7d3ffe39d87410ab53ff608b81150f4108fe11f9264942f08b41cf8a170fa13f0619a875884db09741368f8b89ba135c3534f73832a040a18fc00b063d3dae08f80d120213d0e6a284dd24bd37d632d8df49db33b6c04680890a42146c02586ef24cd018604d80609dab38fc2c34e8182ae03c252bc0951ffd19de5d68bbb0f362ee221aca03133a16644ee441d9026224c03e800508690c5e203845308390c1e1108759060e405c3018677062e1ba452b4e7988b6028c08a87f69c87024c3f74e3b89960222716c09b01462eda714d2a500d609a40224e198f2a156c08085cc9b9f00ac01486749b4f0d047b98344949b1d743b28a4c9993026c8fd4a11824e284265dc6ab0ef615848544c978ef6158486041a78db2231443984e7034d318e08c80a50ff930e61ac918501e92f9e05690209717117420c4b838da208dc032827496f3010c9894b71821a03c25b6c3d50dde2d9e11d82a896c71b3c13882770382078a5b0c0b91b1e053c3d94b5b8d7e19848c14b598cb21c625abc49908b63c325a6c6ad27392d2e2e285ad0b7216fc9dd4a258f1e0f645124b478f1e4262128cd0f175609446764b4585da0d2a5a1c7671ed52d06005909496771b0438f48518d6e214259cc2f905f630c259bc2e11fd92cd63b487d496671da47ca4b31873a2a661dc8a9896471dfc8674ad18dd22b4254cc22f153122761cf889c947b0ee451e4b1f86ca1ee258dcd891aae0eec7eb4b1192422314a194b0f80160db43d94b0d8dae1c12585c6c128992c2611d83d520ad2c0611d8e5b05da38ec0ff8793257639e257bc6e3219d2bce2f48e8095db15843bd87a095d732ec17f8cc895cf32545f38c6295cb045461c4ae3a20e391a428c5e91c52214476948539f1a0e6c42948378f2a002c172883694cf48bc25c8a6695c302ac9cb4ad7815a2b5a56fc21d08da187c3384add88ce3e2a56dc031087a080256cc13b05ea421256bc46909961472562c16722f1297e04c922a94233efc005831491e708641f78340909b055c084914490872b140d045f184223ff21dfc3cb07fd04d626385f081fb06040db40db8d3a1a342594083824606da00ec0210856026c04a8b23003a456456b8b19273e2bb457083bf15ce101c309808315b64a4c56e80c302ae036c07e84392086450207ec3bf15ce14dc29e8aeb0bbe11d483740db803a026c0418adb0042456404a8ad716464e7c5708b1915da0efc573861325262b740ab842b080e024456c80db0a7a2bac23a884c81b7485454f40838136007404a8ad71666026c00e8add1646025456b91590122020c7b4801d01362c8c04a8ad7273e2b8456f842b22b22c6457685f7077e2b9c30985ed0bde03f4572815b03262872041cadd273e2b8458c8aed0d3e1d54571839501b6020c57280fd85324a62041c5ef06ee056c4c1892d0c26020c2f88ae681b74e7c5708b1915da17bc55d8ae506ee056c4c1892d1c32184c07e8a5f15cd007659180a301221a7c3aa85ed0be61cfc7e0813515e6390c59c8041273e2d845a2801d10862c7c1ca80db27462aec1908b0116ce0bfc1bb815b03262842421c5f30bda3f0459c9117160245c4122928281b704d45918af3273e02443a387550696010414c8fd8803b028c09a85f3164617b47e08b3915e64e7c5a281bb0082386405e8e43003a007c04888431092207406d90491621036e5b093a316020bfc06d4135812a04d457b484d829e3ab21dfc4cb0be104d694980411c322c8c9cf8b190be617b47e080910eaa0efc2678e5f011609f44798b1b0be203ec05e842b0d3a1d4c2f78b0916162c3458793450376101c0f789830b2604d442645f18bde17c492d4b1b9646010404884cf011609f41df8e19017a4e7c58c85f30bda3f0400e801f162a2d1c59d93a316062c6c06d8817100248b258dcb030be617b47e08b3b05fe2d6c1f88b629577064414c8086826b10ac2f685ef037617dc3f6813515752c6623b8da6877f0efc0aa9134877f010404883bf099e022a43ec40708690efe2f98b230bda3f040208e19273e007c13e887d10560efc4278b1b245a2c6243ec0bd003a03ba1dfcb23053209f40208de7273e17cc2f68fc1003e20ac43e884f16620efc59b922d16852cc65a0922d16690efe1bb83be964702845a84b2188aa394a589c4591ca52bd6070881923c510ae5b692bd085523b605591b88f6f40743fb442b96da50542154631900a0182215cb6d0bda17c4346842b0d3a3d0a215c63116da467421580a301422bcc5a593e3233a4e7c2f685ef22022dc44df442b8c622db48ce91370bda17bc5c58b790f6e10ac24a910111da2e0c5bd8b73160626fc57a8b570866508c27a8b23114a206c8e54af5a326465405e9115164523b65b68753226618c48ce8b8b03361a7447685930bce1a3439f87d324f12bc64db89bf0866268a476c02b248e1a5434688ed05aa1c72476c7470e7e50b23dbcdcf2026373c07587b722aa2db48ce8b8b16f218c489b88ed15ea2bc457f8b1295e31a543468b6d233a1c748aa86311c5a2bc45988e9c95e34e7c197919715e12bd65918b211632045c1078e9c91db2e2c57a88ed16452bd63db915516da)) (q (ReplayFast.packedGroup 6 0x3f3c5fa4ac18c6e2b02385c10f15e91c2604d8095171d19e638586790e11383e2ec8d16983f1ab43ae8e0e982b32d46718157191502ee77c80ba977f2efc60f815d182951c604b8beaa8db119c019546b8bb2353262bc15d18ad35262ec85d71a91519e04b809d17194ede9db91eea8c702fc079545181425142a2bcc8f02ba304a52ac07d101a2952a28c09717dd456e232915aa88702cc2914e79903239e2a16c00703d9413e088904f01c128b651682cd220d4f6e0ab8ea09f6b2a7c7da901aa3ff04ac8ff5361904645ca93ec36924f93a2622d8e88a63f1f243e585caa63b116c2039040902b12e48df881510f94b2e04f87ef0f7a203440391ef09ca0172879c0c520953f066c6800b1f810c36005830d0eb137c6131931c99ff33fc1038d0c99df0bec17f8cee80f706846f8807aa15f1a9c2c8931ea06b40d418b4f27822a42ba76fc21526c1091e083824722e50e4e1c9801a992b0bb476f4a6d93fa13c42758a6c891f0f0c7938f3321ea123a629c64111992f6e6a892cb1e3a0064879476785c20e6c42993db0ecd2f366298c9502ba2f6a5e3cbcd02ce056c0b28bc6979b2b9c0ac815717993f062a58fc0a85705fc7dc5429821a3f32808c49d131d2ece808849b092e2ecaa12c1830fd5508e5fb84b91a295056106821119d90946128824d9dd6093284bc3e307c205f46d348af8dbe425a0a8c151115e006a52dc39f045a1aec52d837aa81304a405b91f8a7eb08c42f686cb0d4d2276116889ca723002c9c84a9b8d762a6a9f9cd450b9e0a6c14c87ea8007000c02d539d88de40fa8c6c49708b6027c27a88a51146221c521918ca5df07040ef4e5788c2395a8f0c40723c149be10a811120551a8608981170232309234bc6970d42137a07dc00f01f6021a913c4b9244e205421b404f8092013c15551c38c0a49bc8e1512d815206048c584db25dd076e25380b308de048c90e92a50066004c0ed912ca40302cc23792009593045c5644e1f81721c5c23b851c9b7706fc30e84730c0a3734a058e1f23a1324682e90c697af04ac2c04b33805a4fca585cbd7192205746274769879a10021c0cd71075a25a41c08b3312950e066b883a712fa4e7458583650f121aac3b48dbb0c5e0e02585cb0b138118b626384cd0c594f8e2ed8cb4a7ab06b409753c788c215ba9d1c0ab00654e7e302909e87030b841c0539d9e1626f29cbc0a9015610029c3cd6928dd4dd610e8032a6b3063c1fe4507831e172a280c5070a0200ca4f2c4f109ca26ba4cac9e5132a139c4d4508786da421c18c8a111eb14d564a8839b12dd4bc627589669b1300ac01882dc90c7329c65a870119710e06116839b0f2e0734429886311a61d9c15d8d8902220e041ac886b10324032870c36524d523e6018802d0b010a861508edb0d4d0de61bc88f89a3b06b40d7906899e72bfc7834c3d99e6347417e8c3c9e0f40a46e6861485d30ba40f04723836a06cc78390690af617943914f07836a06cc86f90690a2a4382484cf070c6e1ca44844f7b84223a7230ac2e506be0c7a29cc77b11b222e47bd86150a721e7217ac2f502760e42580c75f111622e42fd879f03920d3418d43d58dea08ec1ea81ff1cb62c049788049055d3cf60178f3c8453088c114831e95e70b8457948f58c5e07a447a522da45a291a11cc1ff04714d3626385c6948b1b7436b8a44a697026c42650bf818242fa9a2c0bf22e9461e0549186a677027c8fd48ad873a22b2820d1fd0932410299ac0c302c604e2711c23b1cb60f54711531b8bda1dac3ac531385ca0c6a986c12723fd4bde2a8844182fa4b7211cc6f31f96110404283df055e08f411c8ffb003603ec9a552b987723ec293ec3fb043e0c6a935c7850ca6499e3b587b2a4cb11a4265926aa4b704648cf465b842e4d62036c04500d907de0fb865b270d48b653d8e7ea44b06bc0d68032a42b0ad4986520b972e2ee429e8bb4a3c7010c0a44e1b88de1472247c2f5091d24164828e1b1dd946e605882dca3471ebc20141378186059409b519d85f6414244dc78108661b7c23f8527113612ea8c2c7cd0f9605328b8c277046e08d40a4424d975e093467a4dfb9bf628a2518cf7d146139b623a8e6c9ba7374c0b4816118d944de08580ee9e13043429e84b91d151ce635b87389dab002c89b40e3818e038a50bc6bb142d2ab60958ed4909b030c42647bf8f7e2ab20dec6ab0379234e35b88d28d471a8c784423f809e08fa3a7c74f14213cce3e68f3290a708b4429516f823a4f1a8aec11d2449189e34c86268e6f1b9439b50a98ebe42a282ac10720a9456606091749c7702b471d487d88a621f255dc0ab15752b8614a8ae096030f545805157840a48b2517c2e5145d43a60499450a16b002c85a431b80160c6a190c00b06410c76005831c8eeb002c3ba501782e643a239ec00b202d0c2639e873f0e821cec1845155824a049c3dc476380161d8a780c00b1e011ce63b08738a28b00449ba514184624bda89bc2e522b92dde93b8b76a26b1b0ca2151338d324fd288bc2c728113c263498f08a22b1d8499a4e758f2639d255ac00b15693ac63e0931a8ecf1d9c75850838ebe420a854c7772571419e23b9066a13311e41138a7496af12643de880700ba00145ab40e38246038c7a88148a12b103c905506f8016468a590c0a316413d9e1d089789aeb) (ReplayFast.packedGroup 6 0x3ce48ff930e97bf2f7c68d4f398afe1e0c3f5819902421604238930e99af17f41f0857f0f0623e472587eb20a611c466b8580973f2e7c78fc0a128cd3c667258c549ae31b4413b4cd7824204b462a4c678212045463e4c57991e31e43808c8a97bf33f43098d1497a31c0469e4af595ea44ba5e7d3750681091e17e82469597098c9ab493598ce24d40ac8c56926b2f7c0ab8bd08f170d941e68c548c771e0c8d08015019e0d941e68bce8bfb18ec37f85fd1b2a1f649618d710d9e31ec64e878b07a20b722fecc0f126a362c2bf8783159618ec6b88cd70de20f342dc85fd0fd61be40464f138fd21a9a66bd3bb126b15fc565863b12692b2e2f0857f1f7a0e042de91b6926b0f4c7c0489b85323512378c941125e166c49c463b8aba1bc431d8127126a15fc2c285a30b5a16c42f08f1925ba03940078e5f1596226a635cee3193e31b40b28cd8985730ac66b8c6b02ca327a5dbcbab17761c045db4c559efa3152771cee31962057c62e4ee382b63c4a5e7ca3106852e665ce8d4c97233c7c61a463b8dfe1bc449a857f18f632742d685b10bc23b8c7858f8f12662e4472f8d451dae0a64008800f0df23db472592fb03c22e741f8863a97231bfc3788f390afe178449a8c991dc63c2c2d8937712662e4409085851efa1dcc6c44b91979e40446e98b99174605645c84ee38de2303c2bf4b4181a2368c7cc8b4107652b2e1f38ae6954f135c55349358de215fc2d191b70de23c2c3c5c6ff1e7231ec7c7857f0bc2320c2d885ad0b4632742ae8933126a46842a98f7d01f61e2c5ce8ee2926b320c5658bc9126a0234151932c926b218c49a889a95972b2c6414f3988ea177c79e85869e3f312c3808c46926f0564603493582ae2e74647489b92623ce449b8935113624f2565c863159630ac0ad87011a712fa6346944d236d2f561088f4c8de30e043784bcf97d22f540ac8157179d374e24b898e9933099c9884bc99fa62f245f0815d18b91bc63788c0f8b4646da378c6f11932303a6d4c4750a45317e37f85ef0bda3c14a294c0f8de217243c18c5f181e4fcc2e483e7126617f63f58ae70d3204842fe4c0f8de2172462f8e5d1b161e0c6cc808d132a1bfc28c8c0f0f5231dc60a8932981f320c4318c0f02b224ca62fc78317ae11e41f483f30f661fac3a086990b251bc63c186ff07c616f42d888f91b161bc416e83af14e11bc63788a4697c72edc6459125181d1bc62d88783284a1bc447c83f3212d2f260ac815717a52c2e5858be302b2055c5e44be397c6058c62f4c998b724eea633cc6717d6058c64c4caf9ba6329a32fc65f0065320e6d48cc68c7730ac31d430b86163c7a615cc2b195e055c641505da57a37927d7c4b5002612248774f49a04e2e7279cc93109ce24ba6f2c68d0d3a12aa174c2e906390e4e87a82f5072525b6978896c85d30ba418c4ccd85ca0c7265fd0fb1e3e0d0a652d27106391036238840c98f700c463d4c9d8056009c2c24c7b805a161263bc12118ed18c63188de098b7280c4c3839d12e930ae0ad815f18b50196032806724752a4600881e28c7730ac31d8cbf193a3332540c25b04d21a9a535ca6b152229ac2738a8098ef1f24081878f20b9313e91d806a984f1a447a44bf58d164ed25cec6ff184d27965fa8b9c932b1bfc4ca89e509d62632613d14b22513096235844c84bb097479c4c238da212c260bc2e5063d2bae355875f20fe430254bc6d7152d28361ec8fae941328241ce8a0c94db29b44f34ad395d6308c61282f9184d2b3643d8de5239522164428ad315992f763b28a28979b04548f44a21802231ea2f9d105038617ca50fca21143d2e7e0488bdd0e112e765e68c1702163092565cacb02b6055c63b4acb994a057c6274a2181422e7250fcb9d014a02745cf4a1d80264c82321ca21143e18dc50e46398c86192c31c8acaa8e313cc7a64bc5a2d617148a94ae7978a2b9a510c641144131ee00a81528a831a4c2a0463b8dfe19b463d863b199931563c78da6989b00fc52a4bdd899e14825eacbdd02ba31525e3c0a308c63a7257ac0a115e92b9e5738bc717aa05a4626512fa25e2bd25fac10f17e94ee608493b90341327685f8c9ca25f0294a385125806e05746f0807b10760ad4897407f806e1ef403f8807056a016a824d277003517ce2f987588bef17dc22f91249c870bf47db407f9c86203403f4cbda09221a263dc20d042a32fa638c219006531be6388c6f05fe31ea575caeb05f60bf465e4c7185f60bf4638547997ee329c0b18c78a8eb46c4653515b998e2fdc0ae8c789ba7331c0ab8c78977f374c6038cd902ba32125abc49923fa2d5c4038645110e107a5decbbd177d32b610a915a95cb1a845724c5998b2057c656504182ca45ca6a3c09f01462e8a560cac113cd350e6cc87eb0d163d0a5c7c0a3171d331622d9040979b0444087810718c12f0640e880923f518ee32686450c762b2a5decbc102b2055c5de4bc1982e058c5e041ed837607b25e2cbc7179a05840af8bc497532ea46a684591a852ea623184551a8d2e765ce809b01462ea25cecb9d013e3312384c70917c6024c5ce4b8da8ea51e404f8099171951e65cf809317d551d604d80a3012a2e427e9cc9f17de058c6364fcf98ba322c5e9913b19112c3e3c48b0e9833303c0ae8c8a97eb04540848c18971f02546074af59fa6))) (q (q (ReplayFast.packedGroup 6 0x133c5cf8933161649e47858cd6982b3c2c99c4bbd8a5635ea566cbbd0969265660a89950b6629c2533d01b102e208c80f48059f1e201433649358cda3e3c8188805843a38c21f2c38102d50e161c2838102d63aca1c2c381274a0fa454887870aee0c3c8928acd0f9614ac1f287a920d61e8c1c2924f14ce0e24402893494cf1f2c6bd8bc920b610321f2c3e5076a0e043c383990f66271c3ad8a671389449618789329bf73fec1a24a678dae37ea0bfc45514cd014e0bf805295cb043c57250ff8d624852740c1091d013576356943e91e70d844794bc58f0235720c5c18b17893cd60578f34a03f041ca314faf82464fa26fec22323851d3e3a4874e96c311d45b047638ef21d8a3dbc09b0f6d299e04f8a6686af08341ab4c4f8f964d3a54ac79127ed2a0e54a84e7150520163e5852f1f5e2012548c5770dfe2a446278519207a452a627c5b315992a461c08a9117a316cc93c4bb7870e100257acfbf075645a2548c5770dfe146481e8acd0a56121c6bd8a9115e92e0e6618c7502ba2fca548c7cb25e60e1c6fe8a9095eb1f2c2438381061e493c57a8dd506ca14ac6bd87cb0f0e03540a4924f0702121c3d98b8305ca0eca5c1c6d11706403c2594af580161dac1d9915f25b10ec61dd83b0959b0e0493c496d97a234e21c4c75901aa0e22206c593081a227a402c0d51a820522022c04510090ec69c3837c864b15246bd85cc861f0ec418783b107e60ec40968155064a4abc2c4845108ea2e44641810f13761226707946b0142084c7a6432587620c942bb8d93014e02b457a432587620fcc566896d064a0ec4096858908e2475424480432012491c627848722510c964b68acd07620c942db87af28a649e480f87c71bf90c961d887af28a616dc62392790f8e0c946fe496d959a0ec40968bb7255e162423884b512d92ede56683b115eb16dc57a448989120ec257ac7af24f22ef4861896c959b1bfc1d8812d08ea16247b290c30b821462244c3e5188d06460c8840087633d945db87c7219612241d88a110f0e4752244d0cb0f8e2edc1c091d5159a04ac2c483af08ea11c479680691f764c3c24486cd0d4d2b365db8acd21fe17048a94acd8dfe3c2c1c09339224a05542e08e5110c62e446418af515990ec60938fbf076245a28a5d2bd01b52ede5db8f64a2871dac33387b29ecb16dc93c4bb79eca1bfc7858bbd096a0e0499c896d976e25b27b2c5c10b6e1bfc7b28e5099f302dc2904c478aa20662123cc4719f234941238c8aa25f47547288c4ea2531dcc93c4cd7973a335c674512582ee063c2005105830e10027b2c519218649e2722c0ad1c8935063e68f6492db35044b68d12a1df00fc99a509797de400c5d150878bb24dc25e0c09f1781201640280688ea31d443aa8a10a0ff311c7508c8a977b3c2c2388bbd26ed404637d93c9251d2ede8088bb6919f233c2fd50719fea45ac8ef8e9909064ff2706ce091c1a2c327e9c68b0d260aa26c3cd871e5a0e5a6e5c941125a249c6e589429e73087c79c4fbd8efe2cda7c0d0710e0d3d1e35586b112a13ce617481e69e6b450c8254f1f86da100a789d05b14193ba60608c5c9a7f1d0c1a34ceb813202945fb4cd79826323c8928bba98df027404f8d16881f0d7c30a9391081e31ba63bc20d041233aa637d15f201e499a384cf1f0e113156087810918393066087811518752b7623a84b4917722ec6684783a5de1a9a3b4d2fd0da237040a643e395ba474426f406f87c601bc0c687690b5a1e0a556cf7d040101be3b48c1907c6168c0a6806f155a471c1e38bbf1265308ea2b8ce8983301bc2d8857e955b05dc2f08aac981f31e40af8d108f073df477c47698afe01be1f187690b4616c4037814c87532ea45c78e9c80df0f8c60780430ed2177c2d885a30f061f241d487ad00de417497c4a0d9906515c8ad87010bf90ea61f191c70f062832037c3e30ed2168c607806f075246da607c7690bbe3064345944d2072303a60cc76907c616c42d18ee925a52f161518ef89683025404d8b929523500c20046cb8d962a4249ad32b113f2ecc4c7478b9c96227c62a42f385e6006a3b4c8f9217a0f8c8e3878a8713010c1c481488c771bc44ca85fd9832338a1f1c7690bfa0f8c2d685b10bc2177c49a8c9d18f63fd449983cd15ce0484019878f08e218ea4b6c7011a7d1da62fe83e3126a430c2d685b10bc21bfc3b4857d0af617842d88365079a3e042008f2316811da67fa8768926b17f41f185df096a11c42d685b1126a3ebc64e808912d92ef625a86cd1e1612c4242842892db161409083e30bc216c43b449358bfa0f8c2d885df096a105c2158471126a468463b80170ed610a249ac3e30bfa177c25a84710b5a16c42f08faf1b3a023c3b4cbc912650f8e1f186ff1b1639142dc85c5277518ee98787ea87c715fc1b283e31f7a17f449a863b0afe36746c588f90f921bfc3b48f2305ba1b44133825b1e260ff249ac4871e8d2016368825f0d4d1fa64028cc88c7715fc6c585fd0c76364c23884b48c770f8c7de857f11f218ec6ce87831b1617f43e486ff0ed23c8c16e8a110da23d0c5e285b9090e24cc5738935177a1fa41f3940b210e25b45698c6f02ba055c5f04bc58b92120c611476987c63ef43b4452f9af612d4297853108e23cd21f1c57f0f0617f41f18cd7178a0f4c2bf87830fd6) (ReplayFast.packedGroup 6 0x25aa3f0c99d0b2a27722a0d0230e3d090636186a504821504259851300d11e36215849d092e2ba23c5c3bb212235a47d34769815a3b623a2cc89191e184c63a46bd9442287406690488c7731445ec815d1925182635d86088c731b8c90b4609845a1fd22bcc47908ea1c822bbc47115b90e1608081a983ea0d020bdc7af1fd501160d48787008a0e140bd87550aa20d1a1c2c7af14910b5e7359256808b15dc2bc80451cfe0e04022927907ce16dc00e85790aee0fd416585b31a8a28642a88bbe85a30b4416b4325937a252c0e6896886171f043be88f71cc1020637780811edd091e361938a808b01143c3824706ca0f34515874327bd091e3d78551079a1e2a022c1a9008a15e4185872101ae091a185c30b008b1e1c0d4856d142215dc192838506da0eac02286090f0e002c3d9862f137a0b9455a43858702271c0d4839907661b1475c8579070a446431d43858d8a3ae41c2863a8c130e044e243858cd61b147238a931cfa0f3c1c2440f92fa257454d894a864b06a43c389c7064a002c1b687b30d8615b42074325870215e41cc83b30c120c9488c8a2b0ed618e231dc96912fa26fc75b895c8c7325a44be89bd12ba1acc59846098d863ae41c08a4f14c62abc17083250efa44647f68a3e881f103c300c57920d1103e289840e808b15b43b586bf008a46248a1430b8f520c2a123cdf3048d103e38f87871422103c987448580223c921c2c6c51c8e37cc75a43258d8a1984834851300ce4b94829869b233209d2185c78721d6152c6be424786ca438a0d4c01d1381019637186bd045a42443f08e6b0e5a3562022cb5b0ed618241858f28803b01940228f690bda17bc37f83f107ea3c8c9f08639035210ac2f685ef0dfe14dc59e8b5d165a4f845bf820f022a007456084f10c020e120d4c6ff1e4611d42c481211d59011602281a900ca1bfc1fa83e707020e9c2d98f0b100a3e442a885c1029a2e746158932808b06a42a7804500ca1bfc1d783811b32091a022c1a90a9a154402280650dfe0fd41f383af07023c2c1239339214e1214a2793111d32066419244858dfe3c2c99c855d159a2e6437f8a6d090a01d453545499dae46ca206c40d096113b6917900121d10a6e14d8d44890b265454184eb14dd1036242933e83532f440d442479b122ccc2c441a980ca0f9c1f881a9272e091c7b28eaf1dae494c93c41a980ca06a41fa8045081a154431d440d835216dc5384267812a21320d4c06507ce0fc40d49397048e4a447b28324848f1f243c685c31a8506a624a806507ce0fd41f880450dfe15442a7854d09da1f246cc87eb048e40e4058826705ba087c50885370351091e34c868b289e12c20d4cae70dfe279420680b105ba080c1138769048e2ea405181a928e21d12206cb8d0a921032276c54d0aa2125403283e707ea0fc40228537177e13b4a278b8d1bbe2a42276cac3177a17320d4cf1109d613b444a81a89587154403283e707ea05540cc8ddf00ca0fd4022944f171a15342a8849507e214dc548c9e51522152484b4a91971a152478840458dfe019423a910d008a2a441d385c10b660532321c7430685011637f806508ea44341f383f5207e120c25b849501722b0c54887c71e16430c60a86cd0ee63e442c48b330df646cc0228c4715ce190a561c0650dfe11d481f81211522430c2c44a9180ca11d437f8bd1221926562788a828f771eec140828517e524d622a922682d324d40b4816502ce2f4a0b4cbe102d2317249acc07190a058c658489598aa20344118fcf01e22a7c0618c2090c7101c22984388a9315240d047e9844609ac1854549907220ec4118a430fd248bc2a48bd28fd32e5454f8b96881b30b45d18c9f081a31b23b4cc2d199e31b47218cc08de32c9c0ab8b168c87190c378441d953e107441446018fee009442588950c011bc65dd900318251806203902f0871152641c883b1046290c8e780f08a5f04240d044898186210c078440d953e3a348fd438981863a02187c7e91bc1019637f8065061e514c7f4842b082e37948658a711cba402444f430f80ca10ac20b830f0dfe11d45488389173e036c9394389a19610ac2f685ef0dfe2d4459693e1042600745618643110a06742cd91cd070b15345ba4065870a12240328479243101962a78549081a122423c8385061e1bfc378852f230a0e248ea93392012491c30083a500ca16440a6452f8dfe0c3c2448479081a1bc41c285510a921bfc99c8f0b0a5e35ec93c46f18aa214dc059903d288612a443184b70b66120c2668769008a2c9c5978b1715fa2be2297c9950de110362a8893509120e1418786ff23aa4abc99c812d1e1610042068f3b0b661644948936b0c7510362a492790a5e103249ac38509121bfc49a8f0b17a239425cfc0af27dd2bd63268d3c941b18945ce4863899e3912244c385061e47549f78551173e218c1c2830f0a9a320c57a8105137617645c08ba920b628342444af5990647542c48af508a22e4408789bb0bb212245c08f1290c715444314a1f8d924c8a431cb9f070a475418793ef0a9a320c50f89bb0bb2383c6a68c8b1752084c08491d309122f8c431815f0092022469c85b31e752e7e1c28b9f0dfe39448ea86ff08ea148c25484830b66133402287c724f12e7e1c284750b1204ac09684010242041437f8e511f2216cc1878f3b0dfe)) (q (ReplayFast.packedGroup 6 0x198c0194a91807200fc5c94a819db61c54388926094fb195c9834a3f8f1234fc3da4a3d88e64dd2430c10d0226306a3d5ce3b00264882140c281040e21823d2c7ab0f4a1d6250ecdf104c600449554a15993e2fbc0b38cd880db1c44036499582b22652506d0ef21ae46f2504d0e70a3126266408c5891ef28241cd83a11429222e01b93b680eb26ec53c80748fb7229c998462b8c823c02313c7b90f6a1dac84e41d786b6075c989458f8efe4342283c78921d501d603a89ba891b098c1fc407580ea286209ec2631e7101d6315813d0b8e133c26684c3096e172c0aa862721a60e043e383cb0a0e19e424687db21a60e046ca85d727fe1dcc4b589c300ea163a283c6270f8e3654869813d0b96171c31584c3099a141c1c092a9099e4d3425b81550cf2222c246c7e517da2e84246923f092a4e7466d488ba1a60e046ca85d727fe35bc3b9896b1a9e1f5c27d873b096519e605c8678910b085481547e593861d062b089b68c6302cc31892a480eb221403a84fa8cf338a454086319e5a408a315c3ff027a0f2c2e5406d8e2a0b540364627827a49e2310d0fb25de4aea27fc09b0c6112365d0900317d905061dc8d76827b04f40a084ff091a28622c7d355130112365e885930e8235ba1dfc98912ee0e6c4ac4319930a27fc1cf8954828304f40a08d5512d62b9c4e24151a48a01a20a0c13d09fe05046ca83811af23e5c3678a9d0e761d042c986a5092612345e890890646189c33687e5028b2e744e04141943204f427f8bd10b261d240a281410b7614643688aa5077e14641f580b9058a443c6d6913322a61bf40cc832f0c550516598814197a22c4455286d1147d04f60a284ff028204f40a88a18827b28640a0813d028a13fc1ad92fd09c20e046ca8e110a3216ec26388f717b20c641ff82b10cf10c6686e83b507d6094418c44b38c5e28320a0c773027b28640a284ff027a05040a8c3c1261643c41ff8d891561050609e84ff028a0d941ad896b1f924bf45e884e10262316c40293e70dae24844628141031e16ec87883ff0a321484158846f0e0e1aa4259414195ce2a4209ed0b7028a0d9427f814511162f443e590f107fe163c94983051b5a0b145df8a1d1fc2050409e85bb0a32443488786d108de12cc0a8825b04c62b2c17786a7038e1dd43ac86210df9222e0c78b110b9e131c1b2818f09c204c44b583c9076a0d6c195880518b625f47e58a3d073a25c435689790c6e29f2442c98b12b60e6c4bc44fba83a2612247c73b24990c664a4895112b6504c4ab4145943213ec27f8bd117c60fe40a2831925fa16ec28c910d0d9a11bc2594319828a2f8c27d8f970e761d0c9af414597c613ec1fc80b909fe2f445518319028e051487a801b0a622b742e7903f1c161b3439d8743091e4d9416e4319a5fa0e046ca92a905622f44270932718263ce418c88f7110a3d2433cc67911de23ac4458d57182a27cc4ad8f8d12f130569f38e49139d22165378d8911092a8e5f184fb0f963e5c367873b0e863cc45888aa29827404c89c908f1e792f8e27d84ff0792100c708877314dd2f663179369173923de47b893e89f713ec50c4ac38d5a1ac44ac4629940e3d9c4ad44fb87fa13fc5e884fb0f960f041e483cb0c52100c53786c916222b0a314c3cb07920f0427d84ff08062c442e780b905ba362459984c7043e4c4c3144bd1890e123428c4ac396ee49dc5614b9fa2724f5227dc4fb07f92c4626685ce95474c9c93b93cb019a37ea27dc4fb143120164b989ff073a261227dc18f0f96201436884030b9e13345bb80b9059e13ec06680c7025e00ca402c4ff1e7a20142018d8f0f7129f6588946e900b13fc28c848d1e7a13841da81310f96100c4b584cd05620b14a05901306322a8c6e0895d0d52201436d870711d6355ca378a7d140d2e663c48da695832b042ea85d719a52e1601e803b118d289e00590188fcb352467085d519c918a61fe83b501720ac42708d8f1b4631c416587b90c5225ac5c287e5144d2216366842909651f9652287e51242231433c87070d5a22125c2c9f513fa34242eb8ef694ab025452a4ae9823232b23f2ca450fc929be6c4903e89ff13fc50c450d877a4c2c4ae44ff8a1a29bc57484ff0b9d2d6e1ad83f88a1b143450c4b51a6c220e2579cfe1159b0ef44ae4aa398b6288451eca0712c226244a089770eee0b84551450d95d2121c361850d147a1bbc6274a3d95d213fc286848724a62b3451e8af316630f2c1fe4a3da1a613fc4b58a2715ce25844c489d11366256451e8976959b2ba4243850d09fe494c16a83be8a1b2ba4286851309fe173c0c78acc95e70dac1b48a4e95d3434c51f4ae78812252a56ec46f08d21052566cab107f92a46503894113120eec5484ac3a6f21a9a560cd370bb2335255ac71708052ac61b1836100652abe1cf83a112c52a466e58989140625643c589768f3f1ddc83a879e95071d7c3cf4a79970a175c596451f8dae147c2c64a6f82863552536c7c515e529ae172835f1ee21e249ee4a639ace1fc452d4a4f8a2614340194a498382087c7b04a3f938a28862cd898e943b34ec2eb8cd8943336f467385d519c528063e58e34932b0254626406d816601b24b5cd3312cb175c66848f793fa25cc4aa8a010f16261244ac6910d321c7a402cab10b3629e238dc71b0a124dd23fac9650b2a) (ReplayFast.packedGroup 6 0x36820a8c17b00a617bc09a87190e7e054493c90a522550546029857f0856105c6f2862f01b602cc34a869d1cba49140a885b3289e4fec89747198856105c2f78de502f611d424a813500a6458c029842b1e9616243c6812116062c5480e913116e517be42385ef0e31211e0bd813500a61cfc2bf91d51e961e34595884716f651146d485b3214a29c2423c42b092e1764539478d80a64c022f7c5ed0bde44f238cc053138505ee09a8a79137504d6865817b0bbe04d20bdc17b0d2a1a3438c838682f7014c09a86950bda1a342f78a3702f504d62f38135070e143c282878d0b3e46da0a7c0b908ea053a3d7c98312a60e7c4fc478d8bde2bc45ba438780a6448c9f0417b8e3e19b2029c05302f62af42f283870d1a2cd40b54053957a05ec3a3873f0f1a1ebc55e8847070e1e3421584171bca05ec09587470d2a1d54346873f0f661c7c5828fe906363cec0db83fb1f7e014a3d7d0990f651e360bd83f70f5d0e1e0bd878d025601141c385e5275d0e1e3a3873f14960e1c3d94a4b8f1a05ec34a868d21321c7c7f4868d289a10ac20b8de502f604ac34e8753108e06dc91a8a70908f17840bd478da53605ea1c3c3f302f71e343a3873f06ca1ecc58c8abd08f23c8c0bd8847150a3f9c1c381271cfd0e1e21584171bca2bec52583871ba62ca2542c755063a0c6c093914e908f1e343a3873f06ca1ecc55e8479150a3c8a3d7c7af265e514c5638846960b1d1c34a85ed0d1a17bc39f871f1e0a1eca423c42b082e17b49ad89ec8f1b40940bd91a3157905ee0bd8abd0e8e1cfc3c6905d16323a123c6c17b157a1d1c39f88470f6604b45b0878c908f05ec58c878d993208a63c6898e82f72af44238475045201143a3873f02f636f43d9417b957a0114114884708ea1604090817a908f1a3434a8b050e3a10ac20b8de504525134a298846960b08a455e80450d2a1a3423c871f222616021c3c5d916fd08a655e85df0856105c6f28abd0452377c72e8be884532af42ef868d289a2af421584170d2a1a7c3aa871f1bca2704a298c5f0f5e3fa4111822908022c141c390091a7101162b98044960b10ac5968b7f167a2c145928b5d041a39e48d54f3d808a1602782c2231e092af63a3873f15793cee34a869f0d1a1c7c1398fe900e13cde06691e29bb3376498983410f264e12798c35b26253cb623292969e53065496e4f2589ae1bb426792610e3d3c7e38794649e2b042c08a8c6c921b4c7c4864f138d7e3d526dccaff033133fe3e58db89827304c67f4a15942a05840ad8be08dd71bac2a047518e961d42780c5cd177a173a630cc1d02ba2f0a5f2c01501d12f2e05a82dc921b172c48685ce8c7718ec5e58be502c631825e5c15902ae2f2a66dc4cf1cb10d1666d8344829701442c8814a9dbb02dc6d64aa5954a32da76ccd330baa34c276bc11d1c89109600c84249d6f49243b9816a97c72f8c69444cd899a33e2759c01103bd3abe37486729d5715fc03a4e81805200b489f4e51818e478a365cff90b9109e613c82711546021c3658ee69c8b040c00a80cf21650e4e1c9813f0035390e3bb90a10f411c063808d4a9c6b082c5894e319c223eea5b1cd9516c5382e106821519f52f8e17e8cfa96832d045f18ba29bf708246fd47018e02353a6fdc10b1db930fe61f8d169b9f1b941454da78f76344467e828717ed332e3c3925d0ab530fe68a8bf71a2620546534c398d263aaa0e2c1c526e517de30f9306841f083c2fb4c378f3630e2615c7951b4d30a608c8111187d2f463e6937a95cb1a7461544cb815a132a034c01100d11a865e8861f1b9d197e57286a10cbd132e26585208cbf332c08881151851197632e865e985f33bc61782f9186d372e2ed8e569b83186c37e452188d214823c1d09f04461b243c14dbd825a16026bec6ef2719095e0e686b704ad33867298a69905244da3abc14314d114963ab852508661e0445588d919c135e689c80e90a6635ea6bbc3b905ae50ea46ec75d11b935861e78d60919f1aac467451f8a4e147a6b4c0190895130628786c3096112be36f843310e6236c26084af11f5356637a935c9a9b1bd415542558d620ad4115825495d71904575430b8bd60c2a6a4c22f07723fc23b3c6410ecd350e0ba817121a910f621e865d26d134fe3ae879c9a7309d41d94d378eee3ec2684c0331cfe37d2679cdc5089933960058f5f1e2a3c7c2be8da299270d9483b8c9319e5232e465931687a70f4c7254ce1a6ce23ea56cc74b0f6929a65348ad907b6390448a8e20914302644508fd099b7440c1a54cd78c823e320d3c7850dea1abc0d34cd5859a391c6a881ff24ca0a9a669c3cb0f2632fa656c78906ca1ed43dc87430cd2347491646598dd21e4c32c928708d248e230cc4330c31326e31b8c1e91831ab43ae88c0863f2bfc18f4c9387563b52640c12722a131a637782c725c531669f5895098ab4ae40a0cd6902811e9e3d3840098a311e42c046918d221a6438c4c4f88d61602626c74b0f65311e1c0882e92db25b46884c2b8f961a4434c84872629306e0ac9002982b3cdc8ac4c138412084467e4be39682024c5f741c183821cf25ecc2d527f52f4623691a926e92e868628592966308840ef4b11805e009c29049899312326c66a816518d12b2e3e38c2717ea3e4c7b68ee6954b4f8c64f4aa3a7ea08c488f46638cca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22a427c8c13042a4f1c37f8d1b0f2e1a821a4c0bf06920bf4a2447e997ee4afc61a9207092a05dc0578c7919d606dc2e985e11a3211840bd8d150f53041c05f940f01ba080c40e88211b5651b444488a91a36344c20f86491d451116490891f118a22e438184450f3919860da81b3006510a62b984290f7219842b984290f7208941b88e870fd5198639085150a2e364a260cd9301f2332a224c983026624f2214c5730b4e19a433586570e463d742f385171d0e364c07c8ccb025e4c2422442d188520b44330913488530b44861850f0e4619ac76785e70ae64824013856d0f1229e43d480b100ce19845238b7b0806141c60b8dcd0fd20d1a168c723280e143c2f3857d0af60b4434884c10d8612ac0588ea7043e460c214801321f11fae3dc83f70bcd1be637c87ea949f126c8a3413786ee04da517c03701364b2c6ed49e382c20a1403d49d59d962dea4d4c00b192a0e8c6b948d3897a21cca3b485380de3d6a39cc0451f411b561e48c688a531b5464d42bd85c20e6c3b086d70efe19040e68853222a1ce44698aeb119e084415e85288c43188487d821f271d262e3ae8777270525c63bb862b2215259e2c18e471db62c52477c3bb073a2c6c456890b123a357a45fce6113e91dee1728fa1161e3b1c6284741876e0ef44c5471f92fa1d044de41f783ee0b3472383c91aa2415c0ff8cd5047a0a9c5278e3b035a0d8c95b45bf87364f3a2c6ce871cfe1c7a1e9d0bd0b7e16341e985b513b10f4e2c693f10b7e48dc4fa8d6307a616a44f1458d8b7e16345a589ac8b1b16fc91b89f5070227dc47789d91396259c4f18f0b13d611fc293877b1ac616c449e8133280216344b88a6d117d259e65d8f0b13d523be25b89f500de272c2d189e309d6158465d8d4b13d639cc28c45bfa46e16fc4e045f9a46e27022dfcd631bae1ac42fc93f112ba16fc2e185eb0b5216d4477896712720a344ea496787a626e2477c9a907a6269a2fccde30c6e1b546eb8d630f8a17e45178b471efa1bdc4ae89a512ce1d8417090ff0a7223ba2fccdd71efa257415a84b71bc61ac457885f89baf1dcc4a54d639e8225f23a0c969119a252a1e9c95d0ee6378c1b9858b07a6053449983b70266375a1e9c38112ba17141e985c300de1d046b18d191b530ad44a54d638e821bfc2e98d89221a358c6a58dd909d636a26f1c381138537663a08d4e91c317a432088e09ba7075c3468aff1ba5375e1e68cb09bab042c8d3828710d2208c400942d226d374e1ad8dd89b7b1eec6884dbb87ee2efa4f4c9e90b2a27826d8c6bb0fa136be9b689ea8a3f11fc28f48c18d2a274c3bd8a048ef333ac04f916b17551cfe6b68e9319ad18063bc88c0894b002c3c3836d1eb218043d943bf8e7e0efa250c4a509421a9a60bc403182e0eca6d4c637135936869048bb69aef0b2c76642758cb60d1a0e1cffb0386018c13a4ac981362b22634cc691aeb2af476d8e7c9a93506c6a48e4697b708e45ed4d498a2e14545584d41879232c269cd38911d533fe16a925899e708446f18358854b396415282a099330d1c0979374871f0fac1f8838e976f2edc2014c9187460ffa029c05319fd317e0298f1e8dd7014c375490d80a624323c1c0530f052f460298bd09413014c50447a580a61e92540c05315010c36029830c80db014c0364be980a636ba33cc0530cf118c602986309403014c5004a2780a6289a35ec0530d791506029854096ff014c6a04b7b80a647aa5bbc05326292a9e0298aa684bb014c12e4b7580a63f025b9c053215d0a8602982a096c3014c6484b5d80a636ea5abc0531ed509b6029826c967b014c7a14b3580a638a2596c05324192cae0298f8a9653014c7994b2580a6502a3b4c0530ed10c1e02983069633014c6ba474f80a61d3a41bc053106d28460298a109467014c5194aa180a62a8258ac0531c812c1602990ac9607014c93b4afb80a636c256cc05324bd2b1e0299058957b014c967404d80a60132557c05324d1131602984c4950b014c8d9417980a605e206ac05301a90c56029831494f3014c6eb4a7380a6439a19bc053066d292e0299176946f014c82d4a1580a641824afc053206d254e0299064928b014c83547a380a61e8a465c053204522760298ee69117014c6f5484780a637523eac05316ed1a9e02986a68eb3014c3ac478d8d5a50ca3aac3d512b91d4e2038438857f0b541d582be8a5314a48dd474d8d5a1ae44cd44df80a61bb434986a51e4a137a3a3d473231d1cfe5578947073a25121c9d0f507251c6604f8e8a8d3f239c1b283c11cb61ee448a8a7c8bf31de431b88cb0bf115266a28053015615220e2c1c504011a764c383b912bd1a563bb8e4c8d1b0d6c666466f80a6479a2f9c053279917be36b86e3135d17b63a18ad8899b0ed450a442b8dca352220bc6e51aed09063378cf2846b08d412043df8bc613321c3c09311150e161ef838481030b1c04041d78756075a114c45b16ad01ee04a807a82f7026478441519fa6450209ac6bb1139036e10690be80a7036c02990cb02d5036e06d842b082e3794287838681b7432c02991b71cba481c2f1822880a710ac20b85ef1bca05ec23a813500a6458c38c862f0856105c2f78de501b602cc0bd8475026a014c3a387530d3e1d543a685ed0d1a1cfc7a58589025a04840a887d5063a49e42f98e5d1d5a) (ReplayFast.packedGroup 6 0x221c82a841f08320bdc0e5800519da41141834329896e12fc5fb830984be0c1e5d5817b0fd1097e7d49230830b125424c8089a40e2eaa010ccc704be177c0448d191a2600840c24089998e174c2ef8d1908ba02245fb809500c2465c65340898bbe346466385d316aa4a4c2678ca7011243b45d585370a7a454c68a92a308d21bd426991df12be3a6212fccc701aa331c68b80a30ba6465a0f2caff18f100862d585a70a6e174c2f18cc703ca008427b8c791d4a03520f2c5e3198e00ec0f28bab1fea2fdc04a91a483cb178c663803b0ba62b220c2c5d700c2329c0928d1508ae14f487640d580c2329a044c1170076175c04d81a31076022468988191072208c9468039228e30d424a80d518f2030c75291af0a6e3454092c4c71e3903565aa80c5023613dc06a85550ab2289c07340d58236031408b803b034620e4406883d1e52040c688819317ee376c8e08cfd065e343493f94151fbe346a044c45d2135018609291c718f203540448e0f024a471c2e98061025a2d540058185031e0b944239077275506160928089238e31e40848e0f25262fdc23a8061025a00ec04a8e0f06d250040d08033128220ec059859b148648bc5d54089824a022401d89bb238e177c63c8d170212421c41d881920aa377c61a4125824a061463c8d190bae045c04480610076066c0c7818d17ee02540d1883b1032415461a91c907fd04960c28c791a32175c08b808900c200ec0cd89390bce4a4c5fb8095034620ec41f8a431032415461a8125239223546768fad1a3647e40598bab04a24df20c2c08900c200ec5aa8185001606245ab4185831224aa044c06100760bdc6db8c35011234642eb81a51076206480d81e518f102265aa825f013602545d58bf7146e0614044425f84be14dc03082f71b6e30d4087803b034220e44118a9f238e31e212fc06104be022663c806105ee022212fc32d065e3dfc6888cfd17ee082e153828712b907960c4893281ab0184044cdb7186a00ec8b98c35021e00ec4118839210e345c01d929317ee02540d04061a77a0f2c0cd8bb7033600ec68693bd00c2100c1cc82f7076a04540988b55125a1214170837d1cd6245c492808912820ecc6b68ec120e62f7449d86a90d7224fc9df892f09fe24f45d58e3304be1bac4a1408985ee3c2c3b981e5127624644934061a77a00ec0cd8bb708060ed41e583c9079a24ac496892912860eac1d686e5124e04d44a0403d88be346a01dc15503360224657915b2526345c14f804915d6303c1848b53169e03547078e9d060e06ac1058bab107620fc24d8a43114e018402e84f509f21ac401e803b26a21b647f2420b84160cac67e43078112066c3f5915a81ab03540cd8089195e456c9498e0e831728dc5d540d582aa02240cd915b195e01245758309035620e44468d0d2526345c14f8f2719da20f46078b551d3a3b7c1018c131a3606fc151818b20de08042fb84b70676184468a80d5086e101400d429f88c2115422d8d191a2a344c12ec4db02c3153478e408984ba34642eb815504ba346404485370aae34541368457061205843fe426d8146026c04a8d171756488c5fb416182aa02242aa829f194e135c5aa81611a1a304c10a94151a3641bc07c833682c302242ac85550aae05540cd8b5516ae0cb419783290016344467e8161040a082c5fb8ced1a361e94301830707fe4374015826d25390a7e12e80890aae34542ac85550a6e2d5414f8c35144e363214fcd1908ae0a7a2a5c33918250a7e2eb9194811305540448d17053e133c94c87ab1a2a3544578429f84ba34640448d1709ee055426b8103023e2fdc04a81611a220ce460985d7053d13de22e84571a263454205900a853f05541848e9c8113055426b8103023e097468c83090146176c23085cf002600640448bf702c2344419c8c131d39022668c84610bb6028c08f8d0d004e00b4017830916aa464404380890df612dc26d8d5109ee0a7c19f8b2b0a960854a0a8d1b20de17fc4ea867289ef34546a8827d1a321184016802f16aa33f460987f909ee213c37f81f322ae2f7c67691110cea18142ff93f51f424d8a2e7c15509ae040c01385cf1a22056c0b08ca717ee012494f8eff28ba006a2e7c25d1a3211842ed815509ae040c08f83090672304c2a5c0a31d39135e12e8d1903360334653815917ee135c2678d170bb6179c4dd44d7819a329c0ac8bf70336031461a800f04ba34640aa8089011e02b468b85db08c2135c29b919489af3df42f385ce84bb05541848b550242152c53c8d111a1a471c8d0855101a2329c00b8015001e033c062833d0672289c0ac8c3518262fdc575825d1fea02248f28bab015a345468b845509361eda12ecb5509ba133c26d84d71a2e345422a8b21182a207468791ab19da09740ef81e5263631ea575c091014602242678d1694f3152c1968d108a97056c8e38ca686132d5408b81150212043c68c8d0d18f230d406292dd06620ca4184854b0eb11fae0aa8b55146d0d262eb81aa84d72d5405984a7154105ee0bd85e31a2d05ee01685d3023a31e40958d19024630d40948105015e2fdc675846104d63454a11853d083a51e4903849502f509ae68c8c3508c233ac6868c79069233b413588170fd6208c24a900928f245ca135d055268a0bdc6878da504d63aca3f5c4611a1a207441088a71ca6)) (q (ReplayFast.packedGroup 6 0x6440d4877300e106a60028a708323079408a808b1a2a080c0188155000a16ec88e8d171c1e11540518dda830f061c0458d15005240240c88177198d06465d58c79000a026c1078c7902aa4ee20c3c08903ca0d340c393bd198d022e68a81e5069a022c0448191220a329a0c8c089198e079408a8495069a080c0c881a90bae383c8e28d18835302246638155228e068c5d58839101a06a468982051a2e46fc105c19317ed06a62298dda83230224663809503222fda045cd15041607941a6849518f2042c6638061194e09ac5fb8029032e21349a580a31756345c02084cf0352022a135cc790406001404a826b07122bf47528825096e383c52191cd1992344c9008baa84d731e4002820f8a6e14f447c8d188417082c0bb8ca68417055463c80c303ca44dc41588710216080c0168031000a0d640b587970d9a1f4c2c489bb1a323ffc3f24205800a480489086ed04d507961b08d0c838306346534173899e1da2073c02d000a37cc0168031016e4dd467e808918f2055407380c3017e329c61a817302ea512c5fb8d1105ee3752073c155011231e40168031016e4dd467e822319da06ec085820301de20ac412884f10e2455c8c7835304fa30d417b82f92896039c6878ca7001e0fa401c8d110fda0a1c2038bf717ce3452044c0891a2e02dc002915c82e3223c40c80dc82cf01145eb4089800a45748798c3503820fcc686811107d234440b88ca709c20474002802b015202bc0d7808917ee2a445d58167200624e44988495093213c42778d13127e4b2c28486ed282a181c1f141c182e2329c8798c350336343c0f288d11a1a456440f8871038107960b88ca71a1e34441bb8fab12f905c6002916f01522fdc0b88d0d065a0cbc6cf81d3841633f20b8c11d02e200149f48bab22de02a45fb81d3100e48c20e9d0f3186a044473791f10a6e471c68c84610baa15a20e0c11107320d3417d83fb0a960d4a044c4b7284648cc2ab8aaa804309c45fa8c271545001604480051a32044c0108c34800b02242f08cc7022a34340028c79021e30d45aa818586622842030c061198d02260c28cc701aa022468c85df030a331c01d80891a32001463c85d31a2e028c52790870aa22eac41c883b107e203442588a7038212dc0e98195032634445fb9423158a479478e827d050e00642028d1319fa125c52f845b083617dc27c86451a35074e25b812102063fd400b91e5284507060c28cc70076345c8438839101a174c5278bab0146001463c8b551fa22fdc0c98a36830b02240c2411fa10a2572044c00518f2022457f8c3481c311dc9ba40898aba001463c85d301c2047c0448cc70bce00ec13684f72302469406081e48113001463c80e10ba62d542f1817d16ae345c2308089194e4a340609195102e2064107853710022eac19690c7002a0cbc67e81c122da4b541028d1b0e7a33b20e0ccfd16aa007c3bc8ceb04fa3f4c7fa921f22ae07cc5958ced03822f7a044c5e31a2e001463c817d01c239dc04485a7065103860028c7903a64a3465380e123e2178c2d380891a2e0ca625f8cea8113001463c91f10a6e05c408e80cd0ba6178c91985a71a2e12fca118e8b092a126c04440e183a634342ae800518f2174c66385e7007609b427b80e10652376c114c83d069e22d20e9c00518f2174c40c883b03a6331c136832883a734341148bab0ba6208445492851a362074424800518f204740578337067e11dc93193750406088c67e8ced05fa074c8bd8fc30bea344c12284a725590cfe19b800518f234342e9882111524a1468d881d16aa345c230817d0ad214dc8638e531826505419c906f067e222a19bcd0d04522eac0028c7916aa178c68b817919d508a62e9882111524a1440c883b103e21c410782290136178c66342299a36001463c85d3065208a466343298076068a114c47724c6088c8c78cec841f2084454881d101215740028c790ba6345c2f38461093604742b4933b03cb14dca3a418b842a2c4a010c1e5000b0014010417b96a2068a002c5e31a2e2d540028ceb18de06040c540058ba6178c00285e11a3205ec61a820f1a2e11840868ca7018603b45aa8ea902aa51e4114849b031508a623085691166290c74584b71fea4e6c5d5803500b9083e68b8461021a329c29b853d1a2a083c5d58c6f0072126c02e88031016203444b830709ea13e468984b7198a08a420292c91a35083e29e8d15194e03b4057921f17ee33aca3c820f092a125c071420f8a7a345429f853708c2043409188a1096e3c7468983091b56346c1078ced06520854686831322990ca6086820f08c24a5c0128e8f114a21fc3cd84f92106107a184c0310406111c2028f0c82f7001465381070186178c68b85d301ba205c40e880d1012178468c8461232614dc29e8d15060e344c24b933b175602bc90f8ceb02f61ea2183d17f1e3a2fdc67584b72379038e9018d12800b001495f8c34800b178c68b800517ee03b408380bf061100162f18d170ba62d540b98b2d202e12fc0248bab096e038c6378c35020e02fc0028d1508aa126c27a936f01b900165aa8b2d097e13540028d1308ce178c2569202830b178468c4005a57e30d405f81070bc6345c07685d316aa0ca40028b2d231a2eaa002c0ed0bc6345c95f8c35020e02fc194818508b6174c67584f5260a229445182031036) (ReplayFast.packedGroup 6 0xf468c800d198e018468b80e38bb6061a030c08b17ee018429b803d1a3205d463c853d1a2a45fc68981a9109600149329221092a038a030c191105a22a401e8d19001a331c0ba8c79021205540308ca71b96345c1028d1308ba175c2b441a9904a06460068cc702ea31e40458bf702aa02240e0403d801a331c0458bf7007a345c0c68ca7014605d40d4403d801a331c0ba8c7901162fdc01e81551526049c0968c351a1a02fc8b9882b104a208c43888191072463c8ba8a8d19da343c9608baa82eb022c105416196a221ea030c00d00c1022e0068cc701aa00140068cc702ea022c63c8191021202540aa83e101123f3441284b702c10646006808b18f2331c084809502aa14dc244408b95fe022a0bac08b026201cc0068db881170034663809502aa30d40458139903220ec43d40f19e7a1622045cc35001a472c663408982123f52006c18103062fdc68881d3027200340f28d18801b04e4045800d0a6e022463c8177194e030c0c08155021a14f468a81ff01de1134414881301e104e6045827d001a022463c8177194e030c0c08bf702aa04e468c810d0a7a34542348d1719d6483a09cc1830302022c7be800d0a6e05dc6538bf7007e022463c80c302aa001423a846b1a2e345480891bf0b8e203c2c588310271022e0c18d1103022fdc0bb8ca7007a022c68c8191040218440f2847508e211ac0ba41e5801a14dc0028bd68323022c68c800d0a6e022463c8177194e030c0c08bf702aa001400c81b903fa517c68a8bd7007e11d42388d171a2646fc2038ef082eb345468b8d13080e24d2045c177194e022463c80c302aa043413d800d0a6e022463c853d1a2a01f468d810d02ee329c061818303022fdc01e8155000a204c078808b08d2345c6758fad19da06fc0ba408b8186060c0aa808b02eb28c4077882502c320c42e3858b21dd03c65fb84b7098e3f446758d16811700640fe844a80fb11b42fb861f1ad1003601e8177194e05540448c790186022c68c8b711052204c0c08bf7001a345c8df8d1519d6060c688803f238233f48bc827d00fa4894236843f1a36196c7d68cec80fb05dc6538155011231e4061808b1a322dc4412800d1a2e395c0c08bf71052204c01f8ceb00fa139427584b7237e3454425830701e211b439089cc81e3344c68c844701c710145c5400d81c603c40aa808918f205dc65380c3011634645b88829112606045fb803f007a0014228847708de11a46898d15080e21f43a9800d096e18445ef81b9155a171c2c5883281e305540448c7902ee329c061808b1a322dc44148893104a212c0c08bf7007e060c01e80050b6e170c2e080e308a211dc23784691a36344c68a8fff080e1d4c006861117be06e410087951c321ec4296823d1cf6449c18b408b82aa05dc0c0808b01c700f4912408b88ea11c42358c3e807b00f4653817701164f640f2408b807a329c0ba8060807b00f4663808918f2030c0b08155011231e40f2810b0a6e03c4415884f01160d34101802d005200c40c081830a9a2fdc68880e31dc2088c9ba8ced19fa0a1c0f64161807a331c0448c79018600b401481e5069a080c018815502c2060c0718bcf1dc1058601e8cc7011231e4061800503ca080c018815520661e5c071cc79021647d201ec03d01c6022c0148031000a058425481870bae34642638dad0a9a37d42264187800a26ea0b0c08b000a26ec68b80050bb634642a688f881cf010425184cb157a2f9a01ec0e3092a07940aa8bab007a331c08a830e807b06045d5808b03ca080c0aa8bf7030e331c0448c790216030c01e914914d100f60448c790216024c01e8d1708b611846898d191f9a12dc0b0403d800a00f468991011e1605aa01ec0e70079061e5fb8bab01c6125404581e5040600b40148155000a045460d91470f6e12dc2748d170a421b0c6fa8de91a26117c22e8d1b20ce3462071c08b03ca00a40188005030e2fdc0718191098e146a0c8c2031a2e06446638095022a395482f40e3830e2fdc04581e5040600a40188155000a2d540448c790216030c1078bab00d6004c1358d1719d609b4223853701e220a491580e284db345c67581e5011231e40858bf7096e3f32135d443223a1324550420f83ca022463c810b00520014045820300620554049820f1a2e146c25b920323de344c40880e7007a1ef2107c09303ca022463c810b0116080c0aa8ce10323116c071418781160794101802d02aa00148ef92651756345c6378187198e022463c810b018644dc415882910e248ac72983591a2611843cb93811a31061e045800524ca345c101819318f20a7c8ec408b83ca00a40188155000a2d5468a808b030e329c0c88cc7011231e4061820f1052204c1358bab03022fdc8df8d17288644743768aa084d7061c65381e51a2a0644663808918f2030c10788290216022c0148031000a09ac63780930a36133c5fb426b840600a401880051626394c68d845708a6115468c8d131a2e4ddc3328522841f022463c8155226d064668a81e50406055408a81911756026c1078d1708aa3d32107c155006200a4016820303ca34540458187194e06445d5820f17ee0014936420f81360454002826b1a2e146c10784b72436346a135c455145d083e002851b0a4612dc8348fd110221ef494484531a324e0468941a9909a31e20c8c08b0052))) (q (q (ReplayFast.packedGroup 6 0x156c2db8b5686ef0ddc47544c989ce268a260c98d11f62662225c6c90895121e77689b68893409c4cc43678c5e3d22078c12b0bc203c2167cb97172605745d1428986ca0b4c1678ea70bda1e2458f82d505123b3c6c78a7b08ee1ed43b5925d1eb200641b393370b42147424386d11af235ec9928f3719310d9e16a83650f120b4c1678ea70f6a1dac58f82891d9e363c88890bd0bda29ec22483670c5a1742224c36505a60b3c75385ed0f122c7c16a82891d9e363c53d87b50ed6444485e847707022b7c26085d109fa46da144c2d3059e3a9c58f83650f121ed42f682d5058a0ac400c81b103660fbc32e848f1fc63b5c0f485a90b3e25744be89330e82271c4ae822f148a1f9c144872f0e621df442b89d908923892256c7b30f6a088c2be86611b46100a244c5bb126508e611c893289071b944ae43938ec219040e688ce851b0edc23f8133051a1ccc393872d0e6a230a17ac2f5072512061dd8134866f0cdc60685d917d9119e78783428897120c59444439b0225d21bec0d70d290b5e9e983bb05ad0c2e293830a828305041be443f8d9e41c456544378df60f2416292f488370eeca3741cb8ebe190435587771242247c42088c5117229b484085fb28662c348608a830a4e11740e58c6288132f6423b92e486bb0d740ec931287c71e54513416f8c5e18dc0b743e1a15226f21e8c35b278a0d043ca92dc84e32ac495b421d843a1ba468480290b190876374851516b107e639187210bce0b6c16c8ea683eb30e4a048e3882db1ad47e28e6081770e8c1e089a906b61a3496e90f680c3478c05d404f809e16a44e3404f8ae6270c3bb855d009e01844e2875d02da252c0fc879d0f4218bc1a681f513821b5c4c5863702ce0e6420489bf12d20b943e68791065107e648088ff1ace1fc46ab8d6d14b634dc4b4807712f907d62ba85711cfe01840fa89c482db15cc4e18061138a1d7402787770aea15c42ae8da302da27043628ebb13461b8c703891f11721e7431781f58e42167c28791b482db1d742408271131626f43178f5712d20e74056d0b712f901866eb855d0ae6270c02780ad0aea15c4122806112ba05b44e086ef0d8250442c6862f0cca393c38f416d815a25a424093c1137a39c44be40ad9eee3dd44e08481137901860278573138625a405685bf12fa0f0485b8d81129625a4030895d0dca059c73189c482cf1d843bb8a8680c336044b48761216e252c3bb930b07aa0e641d389bf138a1b74790404f8aea15c42b9855d076a16ac4998061077a0eec4e0895d12fa39fc4b386ef16da396c3e687950d821afc02781f90eea14b458c406193861ddc49983bd077625744be8f5126160f541cc83a7137e271431b88dd00c102b6080879502aa1f1c29b83cb1422310c7da8c8480c32934514402f8d361a4c056889c8033141c47383650f120f0417690b70f9a00640178061080208641f087b924ba49d46c78717263607fc8884061816e04740708b1f08ea17940b3402f8032239c1b283c1216e4c2c1fd927504320f4200cc019005e06d41f2402f8a0e006408e88e706ca0e0485b802f1cb607d4924916f23e23a9c3dc8a3d0b3e0f8a017d0b711ce0d94283802f003204741c083c105da4e641fd80610062087458f804523e216041cb8d8703621a940b6841a80c3141c00c811d11ce0d943c483c105da10dc1cb89150d36080432e8061163d10de08e87891a8645bc8f88ea70f7219742cf890e805f0064013c72307c9006628388e706ca1e241c083c107fa100410c802700322c7c022802f256e0b6c753922915a208047228915028649e2017c01907820d941fe8b1f008a009c28388e7080208641c0802f1d4e02c417691b1072e354c20dd047236d00be1e0836507fa006458f804511ce100410c8507216e362c16e91c71cb5006601388e706ca0f04200821907fa141c17687cd005e011423c87a312a60b2c862841b0ca6080400c853488370f041b28401004e00bc23c87cd05da1e8c86288e704324d041c0909507c712d48db402f8bce28644dd402791ce0d941e0840107fa141c3c482ed216e00bc0138a7b024203e476587b90bce1dac1f192370d3e1c4c1c5890c87c7086416e81ff0ce10f860908e6c87a32c7c1b2847514ea0ff21c4c2cd1c8e1c8447a8fd286fb1b94a3f43779aae4f9a19fc3291eb10cde2eb85d517d50cc66468c6d0bb6322a18fd3c50cb60c7a194ca1106390c9636b8f80861f392445f43078d5650f2179c7770ee10a7e1dd88c884f71aec54c895c82931b64a1b40d381a60bcc0a442718eee42e4885426d8c8242aa135c81322f108f6371807911a5083e43c89211fad082e19e8b7525b9081608a80a11ef507f610882150e0907b666c89371961079620b895c8097012c59541d393aa29aa0e0c6151eb215b450841a98f2a399c0ff8d510dea423411e8443152a3fec07f8f9e8323181484a830c830f40d406e417588c204643fc40e389b23c7206ac31321f500ee2678cdb07a2494c2e6400d999a4e7a002c03b198e00340028f4502d63c2ca00877303ce0c94676408b9c963092030d2290c4900ee006803b126500f630d84d9207500360068cc701aa022c5fb80e31a2e003466380611756026c0d48a43007a34640ba8c790212055400280c3199212549328d15108646ba071c03d1a3200340718cc680c3) (ReplayFast.packedGroup 6 0xc14655849d065a34ac1408d33022e068c41c880d033a2fec01f91c1063506760c989328237033c69782c719a20a040ce8d3303a2046c0c992dd0451046e0678d2f033a34cc0e88cd11a3e0454163828117f608a408d92dd1e5246c40aa8d2b1956068c52b883d04fa0a1c4368d01251601f469a419d99a2347c08a80cf1a5e0b1c1408121238e32ac0ce81a3107220340de8bfb1fa212dc8f280171ee60ff20dec46b0326462c00b91a0833b471c655846b058e33440aa8159234206745fd40cf99a22d9424f8121238e32ac0c281bd1a3e12ec0aa815902b646840688bfb1a56005400780cf067a1d6455d8005040a17c422c8ebd0e7a34d225dc1bd1a3e127c8e38cab030a3104668810f02420a0487e81a31d7a20e441e880d24de471469a8d3108f2088c22a91bf00662f545fd80ab1a1d06f624f91c7195606146208cd1021e0b1c140849d034620fc9048d351c6a0c6a0c2d1c7195604841638b6525ba3ca483d81551a562fec0c2807b807e334468f8115132a01ec4f184b9050e343c69881bd1a01127e1638cd1050234cc08b849f02364b7479491b102aa064c6958cab03462fec41c883d14ae20344368285050e44ec6878d011a620cbc6c78d1f251634d224fcd3308ae334408b82c7050231041148305195612740d1883b10324a3224ec15b093908a662082291a6511f668f820d08f908a666881171d3a347c6688117035608a4385447d88fa33d224ec32d1a550b1e66882810a6e15442ab8d2f1a66115c6688d33022e175c74f42818146026c04a8d31175e488c5fd426987c636320f7c17317f507462308281201634c2012c10d0a7a34b469a845903a2343c1348317116e220c43f888d10c621f430886130c7e12dc68081ef004909a669a8d2d0a7a04340e88d0f0aba1164134888d116215ac9ca86490fde026c1fb8cd084d30744687845910c621f430886130c6618d425b8d011f4a07be8be809317f5074622c809d04261fdc3f78fa51096223418b863310c506ee082810b00660d8468f40a79f66091402080a716ca37c412d826919ea13148a98e1f04fa0b1c14a8d351c362b5c6808d2d1a5e06ec0e8900503dd121e5b280a3014202546988d0f17f6477c74c86d10946096c2628a8522a511f668f8b650412084410a8d011a1e34d49098b5c88e72d9404f80931a622fec229c18102e510be2f08bd6883f12dc25c84bf17f50c6e1978d0085d70bac18d429384ca17fc505428188ae1174697840b1a590316062828107ee347a062d0991a6602d4837821f16ca048c06280c7019647746c78c7f1956422c6978d31052a0a4c29e8bfb02d22052140d0991a6604641a6845d017a003c00b81bf043e310465290fb03c6098c2fa8baf093a107c43f882101b909461fb83ed000a09441408d2a88572f04806436986d2510418d4413880e114c20c4393892a37f2178c7850f221612129d1af2086094a13fcdb30b01094e29e88628493089423780b91b2d064623993130322088c3028789242108f65928e21082506f610c8e6c834f0a54940419d802e462a05dcf5107460f0405d89030d1a196c1e840ad8f260bc43ac4077833a27144d184c90d5e08f40d380770492248448e88c50fe206f43c6862f137a3d5c4b49073015909263bb86d90fbd01de6028921123a23143f887c312960e845738a3b00ee25a20d3c1a7138508f612489c6834f09244e387c1034e06744d1847d0db213244e28599137208f44908873118a0e4c4db8d9104a626fc4ae827f147243844de43938b3216dc4dc423d9dda135a0d3c19d034e27142cc89b90b36167c4dd41a78492271c49989a3033a11f426481a7047a25741298e49136d094e4d1847d0db2132412941a7834e2742129c92110e6231425d878d085e18bc6ac8af0834f11f47768d91047a24844fc81a712b909260ce89c510b616642d189b8833b0f4c032c381138601944d184c9033a3654a0087d90ee61a4c9e8897d04a64d54124419d80ca36544dd89a3137a067499940658702268c26480650ede270c1d383af12fa26f4129c7c508fa1b64357825311c104263c5893280cb0e641c089a308fa1b6426483d3074e0ebc1d680650fa63c2c34981090492251c4b183931301092623e86d90d5e121c24f842b126609244ae449f8db20eec836867f18b2083a243c7c512b625e44f9822d0bd21a2466b4249879e06c4124895b12f21d9c4f9424988fa1abc1248253845a252a124c7c50db2238412488c5268e36ba124c9210b56121a084c98712ae25d450289ef0f8a08b41708a3910a2219c43c82b1056a2d0c9e9895d069a50644994065875a0ebc1d383d307320e044d184c9092a26ec084898712ae25d450280650d3a0eec49982490b6e1f82124ca0512ea255c36c88c1136e1f7c6c8825313ee27bc3638bda821326ec24a86ff0a320eb41d783a707a6268c264810909a906764758d57180a271a084c9bb07a6271c23e86d90d5e1f043bb8c05064a248448f891d1246226443988c525ae22ac45c87f3097a12eca1980970c9a192c084902b0fee201c4258317093e00dc02d824916fa238a084c7770ace17747fe8109033a1ca4499854309af16dc4db44d58732268c2e3847d0db21abc24a89e90b2a1fd43e08c05129e25fc0328921085608b41da88c512ba4d1c0d489d889971e1c022945b0a56)) (q (ReplayFast.packedGroup 6 0xe463f80131882041c68f91f32081017e01c9293117500fe9498039280622ec01dc03918fe004c7508c408027029c08780a700be34c405b803918fe04c4009815502c605945fd8d2b0bc6464401d4013807231fc06180a700be34c405b8013007e11d40dd80ee807f029c02f8d31016e033c091803918fe34cc8d78d2f0bc611a495184c71dba146c3618d08802720ac43880131a66029c02f8d31016e048c23a8033040600e463f81bb019e476c3cb8d9306b2347a009c825007231fc086801317f600fc696845d105a22a442580c300be34c4045847708d234d4697853d04a60c5c319856a8117209401c8c7f021a004c5fd803f1a5a11740568829014e017c69880b7024600cc04582031ca502b602f8d310bc6029a045c84b00be34c40538b6508e62ebc74c91df01ce12542098d2e807f017c69880a716ca11bc2f18452802700e463f80c3014e017c69880b7024600fc0458093012e2ebc6878d8f015a34b423784a7243a00cc7dd8e8100263d5c21340ad80be34c405381231b1e34d44158871104a00e463f80ad1a0202d4697846911d24a2c68f40b58c26094a056c0a700be34c405b8123007231fc5b28c71043211a4697840704a61fb430881b904020a5c14788cb1669022e01f803918fe04344148813104a030c053805f1a6202dc091917904fa022c6878d8f1a6a3eb467a821f006611bc2348d2d1a5e101c1298e350fda184468081b90401022e01c8c7f021a204c053805f1a6202dc09182831a02038469a846504263eb48bd914919ea34b40ed8bae80bf033c053803918fe0464655808b012202d405480af000a2fec5d78163015a34cc0868461023612dc25c8d2f1e3a34b406588251052290c409914900be0acc8bc40cb823232ac04580a701522fec0568d33007231fc08680ca823700e4a148c7e815b029c045802b019e10ba045c11b17f6026408c8cab007e02b406780a7007231fc2f0930d1a5a056c0458baf23ae3fdc877408b82b602b405385e102362fec08c8cab1f5e1d3c0bc808b15ca48d20bcc0990072283463f415b819e02b405385e1261a34b422d811b17f6026408c8cab007231fc0b180c30246162c04591bd1022209c44391e11a5e44dc8a8846b1b26347a045c0a7015a178408d8bfb019e12dc25c85c90b8e34bc0c1808a823702b40538123030217840db40cb8186058c07740ad815a34cc2308baf013e126c2708ed9023232ac8fd880b112e13d425b803918fe201c41380c3019e032c0aa91af1a5e3c7425a898e8197032c655407b91360a8c03d80048197029c01c8c7f209624cc007816327362fea056c4e11db2046465580a7024600e463f8b651376453479a916900161b440568a3717f6058c49940ad814e412c06580cf16ca16bc0c089a317f612e469780ad0481046695f80a6821f4afc65540cf814e2d9482580cb07c64532062c1251a59029e01c8c7f19a2031465580a70ba602748cb40a7814e33440678d32818b029c6998cd1018a033e2eb89ba818b00e405385e7252622ec98c93591265029e0538cd1013a174c01c8c7f1bbe465c65540a793762d940938cd10bb234c423a827f14210276051809d1a61028604d8487175d0276050809b012a02746878baf17f613f4053409d96ca028404d80951a1e2ebc5fd91df22a6128c2548a8480f7081c680403980f605f40678d1f023632ac01c85e10aa24bdc8d08c410222471469880c5013a2ebc057915c818b347c1048211042a083423e8d011a1e34d467a80c51a59027674491ff1a5900e608d807b023a05f40688039021e2ebc049809f013a2fec6988d0f1db6133c14d85e307de164c36585cc821f00e403d811d02fa2d940ad81790bc62fec04c8d30807334cc01c8baf15fe046c6558c410182033c68f8119021e34bc22b916d0422083423e8d0f19ea34b409e85f5030d043e08d8cab018201ec05780cf1a3e046408e81d122da080c10a8dab1a6900e60678d1f1a66046408d8cab00f604740be80391a5e155c0e892330882005c05e8c41201634c421584991a5a11f48b64039823632ac0678d1f1a66046403d811d02fa03445b284570072394c40e810f251a3102087c26925b900e608d8cab0072033c68f807b023a084410a847d1a1e34d40878d8f1a61046e03d817d023a47c4066811b175e4afc2ab8d2f019e347c8e38c291a6614dc0ad85d30bc634c424d841f0e31056e4dd8df31db1046e5bc93e8819f033c5fd807b065a34ac1978d01050e25741fb82a6819f01ec5b280a902f2457457f83ed175e178c2f08c4107ee34c469984610936044c067842b0b4e47c4655410fa63a34b2067c005175e027403d80a902fa2d945ab800b011a4e6c010801116620cbc1288d0080f73344067807b0bae34ca03dc0cf0ba60b1c668828116ca04848e38cab00f641ec0c981bd188246840688d2f002a003c0878d1f1266056c06d8d2b19ea0ce43378abb0e7a304c69a84591d861e5ca30410f80f6064c8e38cab19a21274499407ba38e32ac6688bfb007e046c69781851882043c03d832d1a56278c687814f1a6212e44ca407b99a2046c69791c719562fec0ac812100f634ac0ca89328237048406785d3058e313a067c2c719a2033c697811b060a0cb46558d2b033a06f45fd8205021e31046c6835f0aa5081652b82870635067666882c70236) (ReplayFast.packedGroup 6 0x8e04e80990116017c02381b303620fd41fb83ef056203ac03e893312ba1d040118d95014e434c01240a7985e30f2012c97312ea25e483c896e804706c4499808b008e257404e874100fa06cc02f80eb01320fd41fb83ef0562029c0118d21188633dc1df8c5b146a2014677918f041a091483c802510d5027602381b303620fdc1f787c90b521e3c04e821911e6027c5b040a780be022c1fa82d501430efc009409d8f1e027204fc73b0c85026602383f707de1c8c144878917964e641138ebf1fc5022e02381b303620fd41fb83ef25a20bb41c8808b17964e6423388f281170fd46b9869307de0bb41c890f5008e06cc0d883f705b2087404593a70685022e787879325d501f60d9805f01d6011c0d883f507ee0fbc10f866108a2022c65f82d504c60a2485b8099013a01f4940893312ba1d040118d211762310c6038c5b100a28d417d81110126442c36d8977233e248435688c503f901f61f783f7036206cc023821f00be03ac045809d07ea32fc04c90b705120b54330893312ba01f43a080231a4232c4621865b0646316c40282fb0182195457a9050813b16a47258e451e3102667ca8d950e863fca045c047036606c41fa83f707de1e4c3c7865b06823c3c7d5807d926625743a080231a42340c6588c43041201ee17d92e880bf011c0d883f507ee0fbc7988ed50d1a0f443c9865a808f0fd400982c503660b2c02f82c907ee0fd401f804700f60fbc96f82cd06322b9c4cf80770b4246da023c50b0d92108c25584b5008e481203dc05f058a0b240d983f507ee365401f405f80be0fd403d82c507020b340d883ef05624b0c3eb84fb1b2a24cc4be9355138e0eec83c8a5912ad01ee16283f500be4c2c1df405f87ea004a01fc2e901ca00547aa82ea80773cc41ad848c805f1344150802f098900e63c380450f69009642281d48027004c01180a119a1008e009809116ca008c5fd80990126025c6988baf1a1e178c01280390d160f7c3ec882f1c7d00e63188b3504b6232a012c7111542128c33c402396ca008c0c08a368047004c5b28baf013e34c40c084cf0bc638fc3b44013804600ec76c8025007231fc0098c41007e22ec750403f8046174c02f803f1a5e11a401d8d33007231fc0098c41017e041c5b280b71dba146c361849500f614dc2af8f1d088e4a8c2698d2d080a1ba41848f0d08321a9c019887f0252208468f80df0422085417b8ebd1a1e34d412c878280f700fc697846900be008c2e980b70a3612540128bfb007231fc0098c41017e041c7da80dd02c620746558809245e3adc5d7403f80be009401185d3007634cc01c8c7f0026310405f810708ae14f48b6807b016e00fc696803b1a6600e463f853d08ae004c62080bf020e3a6c8268187092a19249f68d3480f7004c620803918fe22ec7da405f804a00e401d8d3318fe131c697853d096e2fec0098c4100be107445d80b7017e041c8b6803f1a5a05c443e405f807634cc22b84c71a5d00fe237805e804b008c01d803f1a5e009476c405f840611f40948032804b00ec699803918fe174c5b284cf00be06047fa8173175e11bc23b802480bf00ec4b5403f804600ec69989650046174c5b28181007e11a40b9403f804600ec76c4023804600e463f801314ce3102011c03b1a6600e463f8013188202fc08385370a7a34bc06e881d004646ec8bd80c51a61008e01c8c7f0026310405f810701ba2084454803b1a6614f4697853716ca008c2b78797007e334402f8d1f272a0844104846d1a1e3404269807d0d420a3c62f405f8406017c69a821307ee343a02fc129007231fc0098c41017e041ca04846d1a6244b474b80ac807f00e463f8013188202fc8c0819b007634cc01c8c7f0a7a34bc0aa88bb02ae057c26d8cab1a5601ec77c403b80be00ec01f8cd1013a174c01c8c7f00263104083817a80bf00ec01f8cd1013a174c01c8c7f0026310408388bb02ae057c6558d2b11da00140548e9d007e334401c8c7f02ae32ac02f8d311176115422d8d2f04ba34b201fc5e1007700fc698803918fe004c62080bf020e029c01d808b0256405c0bb93e9015b2fec12f8bae8153081c1088d010656347a01dc03918fe004c6208cab00764f6c668403b9956029c01f8d31007600e463f8013188202fc083815502c605945fd8d2b22d650ac1f783ed175e136c0028d1f013e34bc10892fe814f00e463f80a7025602b40aa80a91956058c9d08bfa815302b40aa80a702564fa45d7803918fe004c62080bf020e037440e8889007e34c404f812b04be02a2056c0a7015a05dc49940a997f602a48c38d2f08aa47848b68d2d040611c401940ad807231fc0098c41017e041c06e8817101a029c095827d007e34c465580ad17f602a407e40ad813245e2053c03f1a6200e463f8013188202fc0838cd1014602b445d80a6815b00e463f801318823344051827d017e041c06e80a7103a20640af885f107634ac0d58299054600146808207288e13cc16040a782720372045ccd1007e34c42ec89ba807f00fc655808b19a200e463f80a11099022e23a803f195604ac05b808b015a16246c980a6815b00e463f8b6502c607ba053cd1f08ea02dc0958033007231fc0098c41017e16243cb8fb71d7a47dc1118d34811704ac23a803f1956162404581831a55022e3cb8475016e04ac0198d930406)))) (q (q (q (ReplayFast.packedGroup 6 0x507c03a802307da07d46ee410f8b9614142e8410d93520b9c1e38b6f10ba3d4c056927d21e21d24352836b283e00cc2818add05ea08fc2e440a78216029a083c1071dde0b9c083831d025a0c841108e82820f049c0868e8305ce041c8318368821b1e243e68a10820f0f5c7a98ddf07ae377434d90f51e5e11d4173800b063a0c84096814f04423a1c0f091ed0b0e153c7d140b7824e01d2054c35b21a64fe405482b112d236541a687610eee26f44e086d71e8e09b2054d0d31b2a01ac1a683ff076a0f844e0406b8152008c1f983ed002636541ad896900d61b040fa8e6512fa0e6c05b8221020e079a05bc273129501ae054802306b625a43b083f31b2a00141a6836113821b5c03580af1c6209344a886410f3d02be3e386cf016e2a2c93d80af16ed01ae1f98d9503ce446c05b8011015e384403540a981522712083c3ed07e6001409481f50d8a043c1398e970812196437686ef0cb625748a987ba815302a485b835b07e6004c4b480eb873a25f2054c10d004600141b0839907da0d6c4b483bf027235cc7d580c926164bbc80b895d1bee0a1417f8bf080ff041c1ad896906c206c449983ed036a0fcc011812900262dac09c80eb02b628d403f8aff1b6a512c0b4800f146e0084043407f86b60fcc1f689690272004c1b28023036a06c4094836101d6056c62d8b6b000a2ac42288933069a310c18082ff19ee04bc010810f17622fd44ae88050152369c37282b7180e0cbc721807910c201fa097c1b515620d841ad81b112660fb40118129146e09bc097814d090a481c572911b1b36108c255415b86c224cc708843f016e402409740eb8026018c6ca80eb03ce044209cc01306c20d6c85b8d7301924bbc088cc4305fe33da083c35b036224cc1f683f3004604a40098107216e4c2c9e88acd0c51041e009835b12d20d841b28933069a1d044ae813902b60efc4028a3518b6041c86c823107761d8408893c31305056e009835b12d20d841b28e111b2a03ac973866d028a312c17f8cfb03ce0c8c0a841399d0e445c3778b3b00c504be0b4832f02570a9c6d3895c824313340f6411d972a0bf45d2411b85f633344b4411985de3d8a088c2a725420aa2087c3f317ea4feca0492e4821b0fcc0094107846209dc347802081ff264c4d0898d0a3e266a064cdb71b6a03241c840ef937602d4772403f81de049c73f847908e20b5416c802320263efc57f819900160f9c1f58d7f007d03f687a848481df049c011893320262bfc5e440e5804a100206fc0c71ca245c206ec72308520dc41b780dd1d0e48242f340dd86e23a1c0fc40a1930e0e7c501409f9366280c65d89fe811f39844ec408b8b5e24ca03ec597137501c64cf807713fd019e0d981b50046198c3904061a54a4c4403893930e4200ac0148eae808b42742168720804f0184012801906ca0e0401383b308061c8c0b54027808a009c4ae4061808a002c85d8060808b15b4958801906ca1e241c083c9008a02b41d98fa114223c1a031c3b3014101862b683650f123e8417280df0652196c39c8b3f01dd01162b683c922323ad468e8c6880730234376889c804f009c1b2802504fa1b1475c8107008a1c8c1f48039195a15e49124039973204743c48e45036e00e405781c5013d01160728027020e00943628eb9048a00641b292b10f1215b437f879704fa1004523810d008a10a41688ebb00c628444838ea726ee309461c88950e42024406e81c3128a1e8c4f283470a6608040308011011e24cc31d8cf31615018e3628025008a3aec168842901ca009c0838a4704fa04341b28401076a3ae4122839900321e242b692370dfe1e5ca2c87b924ba179c3ad870d19b6145c743924f15420414384806327620724499897d136e08bc4b482e111e221e443b885910ca0c0c6798f4f1f7a26d2031c6a500ce043a022c365008a49740728027020e0094523827d021a006491b807d00c61a9492780678b260334119406386ca011401380e504fa48dc0128107148e01f46c6865f08020ce43dc925d0bda51641da86c500324ac43c48797121a03e42ab80ff20d2022c0f193b10166019c03188950c4e105400d408b81221d6c12283990dfe071c0e4897d12d20b84478887710ca0c0c679800480fb1ee433486c51d7228fc03e812f0402371c04580fd121901160138107004a291c08686c51d7200641b28789246e15e4022858102422434927810f9b8e08dc7fd8346821b009452386c5246e0e0493c84291d761742083c365006200a4016866b21be0114866858081fb389c665402786ca0094013840281cb15b41b680fd0f12039207ec00b14561ce413e865701de009468e8a4681df0db4005856d0f120b9406f89d504e9039e2c88bd081cb0b9419f40df8f12070206ec5310829033e05f919c81971d0c626403b875600ea062c191199903061f58dba816f2a745b1405f89ba017a044c157011102d62d889ba815b0fec01183fc8153309c13c40a7842a30da03fc09700fd02763a4852481331e24649408b8dda1c6a02fc0ab154d011e1d58ce4804b0b6c16a802507ce0f2c023801900bd01f63c4856d01d603a45089155002a29f451f405f87020282023d2b10f1215b400584a503a500963c492b119260d9401183fd00320b541c083b280470fdc1fa8023004a0fbc2478d6f02d500960be811d1ef2) (ReplayFast.packedGroup 6 0x77e0569103025502163c78e4b0b524b1417680851f31020e6c48b330b0e443450c406d9ada252a015c06d005610ba036c5e1010605f43a8806d0afd076e10f826103be05bc1f38914813f049c73640218042027a031c02100c5028601080a080e3008403841d980420efa0e9c0210f5d07460108628839b008451a41cb804220120e3c0211585071601088f68387008421a41c1804249e20dec02112c106ee0109328836f008491e41b580423f6a0d7c021236d06b60108a028353008455c419d8042277a0cdc02112b1065601089d0832300844e24187804227e20c2c0211365060e010899e830300844ff417b804229420bcc021140d05ce0108ace82e3008456a416f80420eca0b6c021144505ae01089f082cb00843ba41239aa624545d08d83072d01ae1d5868d00d61a6c1d5831319fe048c7d78f79275101ae1d581d90d1a0afc09192e500d62f620b1c32d25ba333205bc123016d056e5978b1702ba2be20a8ce591f72179a0a7d293097e179a09cc0211392165c4e84137804205aa017c02f054904be208801a815f02bc4fe412d8d4a1a642498491275a3fec71085330eb104a63c487cb001620dc4ea907682332efc77c8c6a821b1f046ab8f3f0ffd0426692849b175902ce05980d481e301dc4c740e18dae34e438140d5993a179a057c077133902a695185e680cb0d6c03240a786b60b943c983c92679025e13191b881170edc219807917fd02168f8834480db0f2c921406b88ee294a030c6b313d900b67ce802d121d015e96e868c806b098c10f91ad237201b45398715094e2922018d15305ba2abc7d94029800242c2010c0290042423c4b44021804225746f180350eee00c41cc8b3700c100c67088028803b00742bf40298052263a010c029006a378c01083c9006225241d786cf21b20b1421b81511afa26644c681e9133618dc53b8c04806300d401480211aca0f244bd8de3280225a43b0805713761e2c499806b0d82504416681f70c5e266436e816d132200c4200834d0f3d01ae01480211bc650044b480350ec2015c4dd877713361b5c358806b27ce247c1bb907c80d718bc31b844880434f4436694010f8e0f24035808512960ebc1628231004227043778540810b1b346f1940112d200d402b80850c5e022c72393e503ee11dc28989a3137e25f413889050f1626dc0188932811701ac4e0408580d650444e0406b806a2a2c6f1940112d21d843bb894b00d6021448f88b902de1e72042c0350dae51546f1406b9bc6015c4dd8561136e00d454583c90d9a50044b4838127ce248448f884119ae26f43b788b90d621b5c37f89690ec24f9c49088c5035201ac1a69353137d01ae3ca89690232182c4be83850211015e01a8de300ae0eb40548065879202b202bc05700c34f444be40578ee63c2c6f1896900ae1d8401a8061126606c403289ed12aa16bc2d286b70bde26bc4ed847f014d01963b98f0b1bc600d43bb83811e8e1b5c9f38367088901863b98f0b1bc625a402b8029006a0eec03086cd1336265c629894880c300d46f18f0b12d2015c1dd82e10eee0e043e987d90e860e6434288b900c20f2481381451a7901864b487610cda0f249704057805200d4360940d282218bc6b2897b1e161dcc6a48997129224cc1dd88cc805300a403286c100d6393c4be8de3001625a401a877721a60e6459b895d1c8e145ca0884770bc609c2014c0650d821a1c03593d112fa02140148de3006a0194360800b12d21dbc24a838100c2252c0e685bf0f16257402b8932810b01ac3b789bc805301943608de300d61dbc24a803507024f444be808512ba5044723847727da00a40fb8672810b1ddc37283b91c0e24844d181eb137901964e0806b0ede378c01a87770fba019404b89bb27a225f40428e090776022a042cde300d600d43ee80650ede025c4dd85a127a225f46f1800b12d21dbc01a89bd039626e2035cf0b27a200d43ee806b00ca378c7ca90a512aa26bc4f68985045a17a475889211809015e25b82cd079e0214310850901c22e945f88105035a015c52a8e90814f08b42f487770f82356a035d401006a01ac4dd8de3012e42944e04097937a19041bb909280d73e543e986c11382169c6f18969006a4f444db89bd12960af44be403587a6271a018c031006a0f2c0564035988e00c400985c300460fb40c080350dc204ac10d80d700d6365419180ae806b06041f68c470062004c01180050b8614dc0be81550256029c125817701aa481401a80f119ee31cc5f88ca1026e0a1404b826b106903561278eeb172e43ec06a82f713562e52078c6e121f501ae62d806b1469029e4ad806b12ad00c60d883e5036205ac0189225030217040d883e90b860fcc0be8023035a06bc1d683af074e25a4002812b21f6271c053895d185650148a689c1021a0ad41dc8946814f271c07091070bde03c44e089c31e8e029a078ce050ede195430740a793764f9c49088c5025205bc3814031830214dc078812d035e06b401183e901c2257401881b107e605f40aa800502564dd410b816b075a0ebc4b4914d021a37dc1428be318222f4c0538bf8825b06c40b581b10b8200c467c89bb02fa05541d6914d138241fc094c4eb134503c601880f081c30a9c51680e115c504366908c4305fa33dc87d82a71b7a2572083c10d1352041c05d83c5015a)) (q (ReplayFast.packedGroup 6 0x248442c80210a6e0f2c0b1893300560ac416a802304ca3f1c6fc807303d2056c5e48347029a031c3ea87930b421bf2015c02100c600ec0358075079614dc1d58163010242d40e4868d06ba0d6c0ee81d712fa100c0d986610056404c00983cb126614dc0b1868d06b60b943bf895d07721b9470389211082247c04c879301c20d1c0f488fd00f201840d6816b03021aac04e406192422104030809d13fa27bc4d892db0de62b6c259409d926614dc04e8133196e317429e85d115b632ca04ec9db0c56275a04cc77f0f8a06440a2866d25b6323c6948d4f19722e244f787990a760de2040c3ab0d1a0d741ad81d705ca14dc362942701be33fc0d9821d1d0e080444a83470e92164c2e8407f815a01fc1ff406b80d60f2c01d806300ea0eac6e940758efe25f401d895d07721b94703891d1ace25a47c3819080df01d44be406b937601ac4e1877f12fa00ec4ae83b90dca381c48f88b900c601bc03ac969014a2cda037c1dd1382325c4de406b8efe25f401d895d07721b94703891d00c60644456896900d642d201dc19112fa018c01d83c9058a02a452e89688077018c11882c5004214dc4be83b5077624cc966803b00de1b14377808100ea25a41d593a91466171a03ac07500de00ec4dd806312fa0eec49992cd076a43643b28597073a08c43bf8099135a269c36e8be9219e1ae44c640998eca165c1ce941703d21bbc118877f1dda166c57b89210cf6236c25784c1160a276203ac3b500c601bca0b81e912fa0eec49992cd030a436430c818680df018c4be83bb12664b342f78e13123a1fc40378969032249044e0406f876a3f74031403b80c625f41dd893300de01d41dd8933259a17bc0d883b521b200ec4b482e103220e743b2809913ea0c2c2d289da81331dfc779403b84620b141d5803b1ae101d6031897d077624cc96683b500de17bc0d882c500e202bc3a690d9242e01941cc8b5b039501be3628d4880c70644031809900ea252c07789c1081e1aec36b921700de270a031c19100ea018c04c897d12962a6c4ae835b014e506c4df89330dba120203ac191013a25f44a580750042271c1cf8db11216355c35d877f04f62bdc58d8e49061e08e44d7409d83221c9c4be894b045a01d401087c50d761d944b4810112ba02640e089c10dae392424081351242247c48e8933076a231c6b387f108f6285c09885bb0b26268c04e80a7137d04064be839f0e561c947f689c681db049431240758a6e008401389bb0afe03b41cc81d300e903be573819081db026429b8021004e23044dd897d0322270c4a5875d0d7636c42cb8af7121626e44d18b1b0911026601089c680df0d941e480ad02de3e8458780990af615f433386611aed008607789330a6e25f408980211b3a214c4ae8969076e283c0c8402181c600842e981c08043174c29b811300de1bfc077893312fa040c0d683cd0ac216e40c28071004203b4080816b030e257473a937f21b2029c3a1934282073df408141d38ba604da081c5d3022614dc03786ff01de24cc3e4897d12ba0edc5a6896900160f343c7835b24aa222c2dc810316c22c4456041698756252a089c1131efa2572089cb4b022648dc4d7411392fa03bc4998079096e0edc13e853702260f346034113926637bc77c8fb9079a31aa080c4b704fa300c6f78ef91f722622077c1910b7a1fec05a40ed830210cc36f89bb035a158448440eb906e0702030c6ad00c1038e04589ba81c31e4c00587cb06290296075819080cb1ddc36b86ff0d5a0294032921706e61e5c1cc839d03a625a40ee82e5028a2c044f540658d5a1d74488891f24821f449eb8969073201944ae40a5814a247c9f340a58c6e1ab436b87770eba236445c8617269234fc9a9820908ae038c076898b01c20e74052925a81db1d7445c9353069a236430b81e90c6e1b5c3e083b507760d044998101136e14e41ba860081c71d7445c9353069a236430b81e90c6e1ab43bb86d70f82383460f83b507760dd41a089330a7204044db40a9915a24741ce80a19fae39a46af4055874602b200ac95d0db6005402a80a1035a2a6c4c380d71182110c0d686b107421d9486740a1802a281202aca05126606b454d92c712ea02ec4c3401592ba005402a8d81014101564ba83a1035900561e68e4b01521b6c15a83cd002a279c3588975035a2f744898855118a095487f81490e0e50d402a84e113622e7450f899c81531e3c1e6835b05ca0c7c92a408b879a00b2042c78f0df100b67be8014802f0b2c20040158b62492c00a802d002e168c50d4017805a005472585a90b5a022c2d18ab714822afc2198079256a02a47dc85e3010a005a054c0e3184a02a2071cc0b19be37bc77c8ee2811700b400a85ad0b462a3a016c0151c9616a42d6802d0f1e24cc4ae8a8913ea273403c878108662f142a381e901da2d12016c9330b5a0054544895d0b5a005403c8a61076e04cc6038ef91961005e3458a65143629045478017076e01e40718dc318022ff424b8a7e802f299455b8a1b14822a3c0458abe802b16c449985a900de16b42e9815502a2168c00a8121177e03bc2d483050f1e392c0168a24802b05542d4806f0b4602142f1878f0b5a054472587c9029a008c0b4800515fe2d848638743002e005405e844f03be0fcc1a18ed7260e080c5c88ba90e02257408982b922d9) (ReplayFast.packedGroup 6 0xfac011919f08a2368c0938ce701be115c56f8cde81b7025c06d80c7216a03a206dc0b7012e23b4122804307ce004c011811501b60be4106835310d221ac4118845039e001c828806f226e307206dcc7317e230c40ae809502c102de122804307ce004c1f58023216a0ce46c68c77016e045406d8c3101db0bec82740db85f20d4c4358819108a03b205bccc1198630b456987471f85025e04b83cb05aa0b14122804307ce004c1e6802301b602dc44d8013126625744be802112d207340e58b4d05c216cc0dd814081b7363419c80db022a2ce463b835310d6206442280ed1862456465040ed839e3f0c00391751865036e6168c9f0197036c66040b7979202dc17c8a12816f33046398bf104ce328204bc3e71e61010e1e5893307d6025c5d68023199e055405b80a317f2056465491c70085028e14c916a80870fac6938023199e055405180b7012e2eb41f3801311da010c0668bf9012a175c0d5883b11020f040a98e510b1630ec2ce870b092a0bfc6f88cf0812f0fac0118097019202dc076802307d6032a076c55101d70f0401040e58aa20082065cccf0bae349a064c3cb1265025e1f580230796025c49980b798fa333c161815711da32a204bc3eb07ce004c0118ccf01360f2c05181ab1076290c04b824507822bfc66681d881472d7c08b8c1918ce082c6934097a2ca016c654803711da2fe2042c1271b45020e2d5802080e7087c04b406f98c230b200ec085003a01bc4be401d819205541f883e700460ac41cc83a3074a007401282cd12d2257437283bd1f0a248448e885510b21fc403681ad03361ddc11587e71da60a2c7a781e902d601cc0c283410d7e048437680cd02962f4200ec3a5074603240aa83e700460ac41cc8019137625a400e83bd12ba020c36b81c7032202863b29217219e1df41ea89f6810727f40c089550eee1d841ea86bb2842433a00ec01d13fa06047178954803b51bc36b81c71242231438384e1003a2b02037c0830eee03241dd837302aa0fc41f3802305620e646908cd9041e3e9c462891d1ace02dc05086d700de028c08081211a7604c43cd837f0cfa2c32051c6ff1a4204545b582b115c2017c68186a904121c1c38293170146118c0f988010fdd02861cc82b107ce008c1dd8cd9016e3e9c48e87f116d60554050872b019621d43e881310d52048402fc05f0a91032e0c082cd037902de1dd820f10b208bc6c281591b9d02867d3891d1ace1ddc1cc841725660dec341822d242e060416a82cd02d9020e05081ad01920eec1f883e71a42008c66c81150142039404189bb030202dc17082e306ae33dc130819a816f0e641dd820f118a0554158841b0dae0ec448e81311ace31ac090837b015619f4383870509c218bc56080cb23423f8c14a80fa8107008c1f383f101ca0e6406483bb041e2da466c8d21117a02840aa8083056208b405b80eb02f604a40d440eb833e03aa05bc22d0776083c42a93d305ae3b4c73586d7124a02da075c8c510aa1f041cc835510d6290c0c086d70d6250d48b08b8500b902de05b926b02e5028605080c9077602a4075816912e903ae06483bb01520dcc01d8968814303241dd839914c6247405040c98206021406482d9059a0b5401283f100460ac41cc8f83137625a4499895d0dca0df43ef8921123e247442a88b90fe201b40d6819b0ec208ac769816b01ae06542b086b50f4218bc10a83511c2a03b46f381870c7a15fc075410381920b540b789330dc20082076c6bf0ca21ba43c990a319a603b430640c9810a040c49981110192044e2db81c080df0b141d5806f12b903260648181022616ec0e0411393fa1d741cc89cd12aa17bc2c741118206020c49983990dae26ec088802111820e8c4b487df123a1fc45ee819082231b5c2db81910d5a485c2cb89dc820724cc04283990032040c4b4816f12fa0b8416281e482070f9c39c877a810b271c041c083126648dc0418085169635145a3802307ce040408189ba810b0f9c042410381061f241f380230d161a6c34c86f7167a0484a278a19017244cc5044101977e471c09040838b86020c86480208107170c04180ef80320082041c5c30192171401180ef0f1e26ec1ee808281df170c01040eb8cee50c477b40e195fe312206fcccf19ce2ba467440c9874a008205bc9f51c6605c2057c1430245027606481d88133045c0d187db107d02060028ad9024101e67118b1480eb0e7c304406b8222004a02ac36d00a9018e1ec802c80c326ec510819080af3ff45e3404784120e0a010c021136d00ee01089b71eba03aa015c5991341008601089c70efe018c4be802b004e064401d82df05ca25a43b2839d1fda1dc44ae83bb12664b342f7839d0eca2c8c35689c0807700ac031897d00760ed41dd83b9248624cc4ae817d058a291a01dc19100561e241b2877f00c614dc4be87e3015224844b48859075600ec0f48047079651a40be83f9058a120c03040478a6e00ac4be8191015225a403183ab007607a41ae81d70efe0084499805720ee0f244ae820111fa01e485a83ab00161e241b280470382268c21e84ac808f0eac1b28ccd00161e243e580e1142a011c05b406185620b14928895c80770b943c4836520522cfc0b18346805700ec03180750756374c03a806307561a341ad90b505ca01ac3bf897d007625741dc86e51c0e))) (q (q (ReplayFast.packedGroup 6 0x338c017c197005d007e476801b0126003413182450086008c00f8ba3193e030c8b28e8d226d007e00f884d1735007e29780019076290c41c882300b6000489b401b8126003413182450046010c78a8c6d172e026c00d81a11076290c02d9167006e31744768bd28037008c6368093001a098c5cb809b162e099412280431e2a0f9c009815500be2f4c01b805b100e290c436883b0356006c0df8c75041200c200dc3e70026010c0118155012600341328b1700be2f241318b97048a31b404d8bd3006e016c403881b006a00cc78a8a43107606ac2e98259079a007c00d8b2500a6122c86d4035817a031c8ba8c1c803f008c0218f1518da024c0068263172e026c122815504ca2c5c02f8bd3006e016c521883b0356201c43683e7003e004a019c02300863c546368093001a098c5cb809b048a05541328b1700be2f4c01b805b148620ec0d5880710da2f241f3801300222c0c00fc01f00631ef42288da306a60d6417d8565183a049c646401f842a0824647861d18e90036049821f0792007c58b803902aa00d401c8043003e00cc63a8209004631b40188b9701362c5c1e48f1501262f4c5e4800d0fee3a7452185d3245e1254020927514de00fc64786ff08ea11a464687450f36193a020cc6d0bb217f201fc0b914de146c38a871109862c0c539838d0a89003601c801f0792024c1f383eb004600fc6459275191e00342328c8c801b00fc645821f013e003466692ee807f2c5c231845b191e321c062939e801b2c5c10f80b924ea0b740068c8f0e22128422f8c86801b2c5c10f82dd001a322c4728a728073010c00f803318ea08240118c6d00622e5c04d83c91e2a0684a18883b107a290c499819717a600dc52a922f09c612546459275191e221422f8c891fde321a01ac0ab05ba021c01c80111e2500ce011801f18da00c45cb809b162e0f240218f1501260f9c1f581bf21f60f2c17b8033034220ec41e8a4310da0d4c10a8c8f24ea0314149861d1916321c56c8499245e2f4a019c0931b9a0fac1e4865b24d643ec17b83c10796008c1f3868d0676007c6368031172e026c0218f15006608541a9838310de174c0c58c8915d2320464640339b9a323c020865115c1007e1e480930086008c0198035003e085401f865b1b9a0cec1e583c1109a032402088ed15c2194465c4041a1f6002c0df8c231792056c149861d053a2dca01fc043006a082410a801f00660f2401880930046342c5d392751a0e00fc5c18bf30a5e00dc41d8a4323fa01741c98d04807f010c01a8209079208546858b490126087c05582dd252a1c3c5254035812601046e482f7006600c401180431e2a0d4c434886d104620f404480350a5e37845a088ed173500d601180431e2a024c0208dc905ee0d4c4388f5500220fac1f38f3900660f24018821f02aa057402382dd010e00fc01a8b4118221c540ba85fc808f008c04880ab01720e0c0398bc8808300cc1e4802300863c54049821f07ce004c0208b331b120b749d180910172033c023815d179217f40378069035601ce6ef833680d33c5441e883f1dbe48ac61186051811011e297883d10da0d4c1e583c10389010635f803580660f24018802300863c541f38013019e00d45a0804106a60e0c436883d03420574037803f233e304419b846524ea308a020c3e700260bdc1e081d8806b0b6c049804311da00d41a982f7255600447ec403590d221b4411883d01122e6c5938de102aa00e2019c3c90062008c0218f150126087c5978033015623b416e8c9f018600d402086bf079600e2020c0ab004637246e68f5505ee330c00881b9197a0d4a01ac20900823734661403380462e8c597809300860f9c1f58b4117de00dc0198ce3006a08541048ce9198606fc87d85f7018a337c98e8cdc806b008c5d18b410066338c5f780370126010c1f38013019e30b401a8ce9008e115422d8cdf19ba102c80740478fee467c52182f723fa4e7c66e40358046338c5d18bef006e2d04049804307d618bc2318edf1bda467c4038ef705ee48bc8fe803f2556125466e8d89084900ce049821f00860f9c00983eb004602e493a82dd19d208540678c2d007e339c77b84651bd90036228846108c6116c0198c8d1846321c093800c80630f240498073012e01a4018804307ce004c0238bd3162e025401a90a30cb631d4104809907060bdc17d92ab17ca307204cc023066200fc60e928305f63ba48284097832e028a023c0930062010c034928300e6008c5e48097006a2e3c426804702c200fc6104047971e213465a80730dfe008c02382f7196e2a9450e8495013100d693a8034812f2be41338b26808f2e3c851884d0cb6328c552804680d302c40348f548063008c0218f1501262cbc63683c900e600c404b8bef2506327c5e480c3226e20ac43880b71b92373417b91a7198502de02191371052024c1f58023008247d477b860524ea337452f8ce2812f008c597809300860f9c00983eb00e600c401f8c2d027a02fc8ce8041842a08246748cc30ca2196a018c0b1043e028c0188041078a1512049c09307ce004c1e08f3103b1024e1e0824500860f9c0098023012e23b405b80db18da330408582f9041a0d4c434886b1046206442281d5039e3f0c2fa8007198644dc0aa8093268a01ba049c8ed00462fbc06f80931ca22e8a06fc2d50086) (ReplayFast.packedGroup 6 0x1c40ce80a5117a05e404581c080e325a44be8021001e24cc5a6895d00e226ec477859727e22782038c96912fa003c045806f926623bc4e34035806a25a44be800f1266022c4e383bb0152064201cc59f004100d601081c1006a00e42da8178807325a4010800f0b6624cc4be841b123a359c1dd8021007204c40528efa80732ef4038403580420704295897d12d20b8400789330eca0e744778bdd169a244c4ae88c5013e16cc03b89a11af626ec35680210b6626d40a482b11aba18bc2758077134225f409880751e36256c1da8afb285e0ffc4fd806f00720c1c01a876b13e5027e2da8020801f003c010409586820a545df4093906e0082031c95d056a066a01fc2310f96018c02e80950126015404f803f1fea4514096873d016d007637f801c80731bfc01c40118dfe0042018c0311381030636a89c0805f00bc4e040bf8dfe03fa05ec0dd138100a601489c0808b01144e04027804e2702033c067138101c637f8070817310244e040b7a7622702058c389138102ae21489c08147507c4e040038006270204fcd751381026e61c89c08133160c4e04097956a270204ace7b1381024e50089c081234fec4e04089848e2702043c6ff254d021637f8b3281031bfc6c4407b8e46270203ccdf5138101ce37f8ae080df1bfc5594069a81a2702031cabd1381018697289c0805700ac4e0405f8dfe40b202ec6ef1381016e37489c080ab1b144e040538d862702028c6bf1381013637f82dc8097143c4e040478a0a2702021c5171381010628a89c0807f1c744e0403d8e42270200ec78f1b3200744ae40398d321a2c6e28de91ba240f4987401da16e018c4e0801d006f36a4002401d803a3e6a01ac7cb099500ce3ee8af280631d5c03c402f800651f2015c0031bfd00a61d18106804b0e7c13d401f878a0152004c0090805006e000800d0b7a00b40e04011976612d407f8990801b0034007c5ab0225003600482250042000c000802326164b4400c82dd1d5602e406a4009800202b2001c001249600940118009003a3aac08980028013000c2d78001059a000c2d580210b4a0034004855d12ba0b540128e1521f2003c361857709621034976847b0d22428c0f4862f134626fc4a589b70dce17ac47d88af11ae1efc0da400f800616940d7400d8bbe002601180030b5600847c187cd00020b3416c85e70b5e1c543888e87009a0d8c07b93d522720662001c00312660b3416d80010046002401087cd001a179c080808d2502136c26f8e16801b008c00082cd000624cc00480210f9a492c16c82b10e2a1c44743810f0102039c7154009809e167c2f3850f035d000e499800124960b3416c82db0046007400483fd19b60484060800d1cee000c2e6400d80121f2c540801d0e221c54000802307fa24cc16a82cd0242030407e8b0300a60924121823500c1002600489bb00462862004c0250afe07042a8800112660b3401185b30231001e01589e08007000c21d85b30dda140c81086970d4635cc35e40039b2e0ff2000c0c902aa000c14c8d4500022aec476833900860f9c0098023000e00245978b49164e2e1c104807b25322c1c5c092dd0bb6169c4dd400987d60f9c049800102aa0cd419e800902c60c7418680f901a10026049800102aa000c55d82991a8a004495582650095001e00791a08007000c1e080e50001000e0218023000600041f3801307d62bfc08d8c2c80070f9c009804307d6000c06c811a80070004003800301c1001e02180010672082457f8c328007000c04a80070086045404983e707d633341a4883d107e21b48bd8359251631143cb8c4b273e0b5480a400795fe0002001c04300020ce45f983e7002608240768aff17850006049821f00860f9c00980231e2a003412282c505a6098c1328259003600040aa800702ba007c02f800916822f241678c23042a000c0df865b019e01bc0638029181611646f6919f0f360bdc9818c108053188c028812e8007085478a8b83019e01bc0018c0b0052304423291088053049c9144003910a466c4038002803f2be447686f08013000400d800702ba008c00682c502aa024c12c826504c60b5412280431e2a0f9c00983cd00be2d045e482cf00122e0c10480cf00de00bc0188c111816082422b853d1bf61ef40144009837e0cec837861d07822dca003c023001a0b1400081550036024c132826305aa09140218f15043e0f9c00983cd165e2e8c02f8b4117922fbc01b805b100e224440d8827268a30b40038ce9005e339c00f80f3001200c466f8457251210e410486110cb6330a018c03109b23702018c0c704ca1f5200fcb2f0a6e3c0c236803d09a62c92000c01b0126003413182d5058a091401180431e2a087c1f38013079a007c5a08001165e2e8c5f78037070e016c25b88071036209c9a280f5185a14dc0038ce9005e3c0c6e092c908222c92017c4790109001e10a8edf1e5a338c04f8ce68003098c12280130a5e20e441d883d10462004521881910da4d14426802f00022bbc5c98b95018e4ee489b82ad0a6e001c25b8031174e06fc199833b006608545dd873d0c3a08f43ac40339e9a2f341a9856305ee4c0c5dc40318a6e08240f88f4d0c2210c4228844d176900be5cd937d17c1007e049800d04ca098c00f8031013638b4577802e8063024c00682630046007c6a38265165e)) (q (ReplayFast.packedGroup 6 0x401083c1002200240008021003a42dc00b800b010a020400380ad001a08944998501274604042f34007801216bc01280110002008485b80150732002c04080850562005c00485a1003a00640bc80070a5213f44fd85e70de60bc478b40198002008400e8933004a004485b8015074625a43b0800b07e20ac400b81c71182257436d85d30fbe0ef4192891f19b2348470688b9069e015a005c0110002008485b800a802f0094008800100420074011800500fe0e6400b40118002008400c800100424c2c1cc80090002008485b81c71ea225a42d0801d002205e4502895b0e7e001c22589f280230004010801d11823d4400d40098002008400e8025118242dc0e3801100120e6401a801b8dae1f7c48e87f101a2064200bc001004242dc0e3801d12ba00540168062801300444b48001004200740048933216e004c0e88017015a43d404e8b310a1a01aa00bc00101d500460048001017d00260008021078a06c400483a300363242004c001004206c41e28155004a42dc03b85d312d2002400b800b07e200440ed80331b1a38540c98de7007200dc64f8ccf019630b201bc1a5183220ec5218036807304745d64037a45e451c5f04033836200440008021078a42dc005819900e60d0200bc001002d009600080ee80130004010801d0011002e01b895c8013006c03f4001800200ec00c800183221ab400490b7001624cc012803312ba00541de8d37276624841cc894b118a4b1c15a8969000a4c5c000876d137d00ce0058025001206449858399014226a44b44025805e0022005c0d700130644356803d001e25f402089c70012277403286e105ca029c4ae8033004a2a644a78399007100260078041138e002c4be803d036e020c499814d117a04cc3ca835b07322c9c0048a15199901060c880c3007b00f40c8403f803200ea00ac01512ad00f605b85b5007a242c6ab89c70b66268c6028019138500f605b883712d200fc00f90b7016d00e60ee897113ad00d6007802f803a271a00fc3a11295005e0108e5b0b5e00841ed85a5003a08ec098801f02ee00440c6807518ca15f42bd8d610596005c15587a70f5a4c3c46f8b7e805b0ad49d9895a8023007c2e985e7238e022c027802b005a063c0c685a50b5e008485b8005250604fc09d81310006003403a80770022024c1c583f1074640e42bb8ddf1e3a2794033802f0842327401a8c7b009900d615781fb03d226fc4db89c70c32268a017cb8d1b92021c5d48e0b07523c44982402d9266007c2f3804f004200ac002802d0b42051c72f8001020100b600f85e7009e00840158005005a1d2c49991c7000204049408291071e0252016ce1d003e179c027802b000a24cc8e38001020201240d380d3069500ae00f808b056204c401090b7005a063c0c685a50b5e252c0158075056a257470090390166491a015c2b10056179c904803c805b0ac400f802d007a179c6d08020805b008449990b7003e179c15891c7176e252c15a895d04760f0c82b805f1906315c0af896c803f04c42e9802f016a16942d785ab005a01d428585110106007c15885e3006a364c5db4035805e16bc0168077010616ac0c485a50ba602d40c78155003e0ac494985df0bc604c485b92fd12965144095807505760ad4288850b12ba08ec6a692a3152e2edc6df8327020a3bf41cc809f24163c0c2768e9d1822115c605402d805a00be0468933003e0ac494985e3216e00bc5db894b056a25741e1812b065e2efa017c04b00720262016c041008600ba00fc4e10ba604c401680b50b4a16bc2d58083003e42dc01a80939182071c19289e1136a274c23f86d91c6e439200fc02d000a020c0c485d3016a177c006801f07e21ee45cf8d8e805b00b42ef80a8805b023427080c5005a031c2cf8093118242dc0e38325138d031e016808d12664a4c2f184e101322efc06690071e56031c1cc8d6a818f25a485b894b138e42dc0e383250eee06b40508014818b00040024099809606ba049c04b008902360078093029900be558802e80cf2fe40848bad02fe348a01cc039008b16942cf85a100ce011404c83c302a203140464099800616942cf85a10802033c05e80c9029d019e04c80030b4a167c2d080670782031c20040d1949a1f42067c1230041032664e8e94818f24cc08c8e770241019e02285a101e10116022803902460fa46aa40458bc6481c0018067008a227a062c0271939030e4dc859701c503061cb83e9072902fe05d8020816f20dc00740a980323e8400740a5800601fa050c6d70d5a028204fc9cf032a3b144e9407580ee02fc4c8406f875601ba01dc03b001d01c6370800e80df0e94007403f80260e94036403580060012007c00f126625f44b482e1006a009c01f806f00ea1d941ce809f13ba01c44f0409f92fa25a403a839d00de003c49988bd138d01d6037800f007e053401a802712fa25a41708933037606b40bc800307761ddc62a895d07922c7403a89bb00fe03040b7407582f21ddc49981bb05c2067462a895d0ba616543c585cd03062b1c0cd406f806a17e201fc0210b6a25f44b4800f006a01bc010859f0006009c0d6897d004224cc2d985b502f21e2c3ca819b00ea25741e4803e80eb05e44998185053e248443989bb05c2050476881311e02060a038c3bb05e500d601a8137007225a44be800f1266) (q (ReplayFast.packedGroup 5 0x1ec00686bb00220e6400480691386485c36e801313b216644cc4003800e00840008003001624cc00a895d00ba0f0c5b38401017a0cbc002802b18d5005600080090016001c0108011074625a400189330dca0ef400a8401017a00340b389c2802b001c07540118002001c00480210fba0f04052400f800e008485b800b000e003c01080bb003e25a2007c009001624cc00889bb001a1aec2c580070042000401f8695001e02ec4b48a4d01a24b1c00a90cf1226244402880530d061b7442a88b9139627dc4f589990d6a2bb412b8ed30c8e0d4402c8ef4801f00340008003001624cc0038021001202ec584800e8027002c49980070042002400983a312d24b1c3aa4011800200340058933000e00840048045002601a41d1800f92ba4b1c4b4400b800e008485b800b1376003c4a68011074225a455481388023001c010803f216e003c4a686bb139e1d74000800300121a5457b89a51c064ecc4ae400f800e00841e28001000600240078e131cc23bb436986e512ba380c5b381ff1359003e0038021123a1fc40078d8112d1003e0038021216e01b2005c00b001b001c7648020801700040038021078a00243ee80a5073200fc0d88f830d761694068890b1aae002c4e48eed0621002e00080090fba001c01083c5014a0e640d88f830d7600fc068890b1aae293434a8e3d001616bc4d2400b9aae001c01080090a4e1a04709810d02621b9416f811e800f001c03e800b12fa001c2c580090b4e16ac499814d02660eec006895d0e6e268c117813308fe0a343e7891a801b00244be83bb02663502005d0b7000e002406b89330b16000403e8599004e252c2d3800d12ba4b1c4b482e50015003635d800900023d440348969038626341d08638800f001c06b8071000f00240008933001a26ec2cf80ab13ba0044007897d0b4e0eec4d38fa70dc60b9409a894f00de001c0ee89d90ec6275a008c00d1376167c00080ab216e253c00489dd0eee24cc4d483c112d235b4489890b11b6355c7c48e3d12ba269c1ea804701622762006c001001a26a485b8969002201444a58015926600240008d6d258e242c4ae8d5700620f540474011801a000401385d3038205942f9400d8002009c00489330ba6000c3ee800f12fa20dc1dd89dd1f4e1734490891d1082298c2cd894f132642d40ee8089039250e44eb400b80520e8c0018f830136030495f8f2b07da3332004c0010bf2271a003c05b0006015403790b700c2024405c8079001e028c3308096800300040108009000e05544db8e49123a1fc485b8191129635b405d8968800f001c499800100420f1405781c0801300040178020800f) (ReplayFast.packedGroup 1 0x322000400781c08003002400080110732000c03d800d0d7600144ae93b31385001600780010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30086 : (runProg 6 (evenMask 217) (s30086,get4 s30086 0) p30086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h42 h46 h64 h78 h91 h96 h106 h111 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4009 u14 14) u42 42) u78 78) u106 106)
  have u66 := (R (R (R (R Z4010 u14 14) u42 42) u78 78) u106 106)
  have u3 := (R (R (R (R Z4011 u14 14) u42 42) u78 78) u106 106)
  have u67 := (R (R (R (R Z4012 u14 14) u42 42) u78 78) u106 106)
  have good : Claims4 f s30086 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u67 67),(R (R Z4900 u14 14) u78 78),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R u96 Z1657 96) u128 128),Z7003,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2600⟩,⟨⟨Z315,Z3620,Z315,Z315⟩,⟨Z1134,Z5687,Z1134,Z1134⟩,⟨Z1893,Z7260,Z1893,Z1893⟩,(R u53 Z2728 53)⟩,⟨⟨(R u91 Z538 91),Z3859,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1307,Z6146,Z1307,Z1307⟩,⟨Z2061,(R (R Z7596 u64 64) u128 128),Z2061,Z2061⟩,Z2878⟩,⟨⟨(R u111 Z740 111),(R (R Z4820 u14 14) u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1472,(R (R Z6672 u64 64) u128 128),Z1472,Z1472⟩,(R Z2290 u106 106),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3420,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),Z5048,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1744,(R (R Z7067 u64 64) u128 128),Z1744,Z1744⟩,Z2657⟩,⟨⟨(R u4 Z351 4),Z3689,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1169,(R (R Z5764 u42 42) u106 106),Z1169,Z1169⟩,⟨Z1951,(R (R Z7319 u64 64) u128 128),Z1951,Z1951⟩,(R u117 Z2749 117)⟩,⟨⟨(R u68 Z581 68),Z3884,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1339,Z6274,Z1339,Z1339⟩,⟨Z2081,(R (R Z7704 u64 64) u128 128),Z2081,Z2081⟩,(R Z2910 u128 128)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4848 u14 14) u78 78),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1518,Z6788,Z1518,Z1518⟩,(R u111 Z2429 111),(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3475,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),Z5288,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1803,(R (R Z7136 u64 64) u128 128),Z1803,Z1803⟩,Z2677⟩,⟨⟨(R u1 Z392 1),Z3738,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u32 32),Z5838,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2003 u47 47),(R (R Z7410 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u117 Z2781 117)⟩,⟨⟨Z640,(R (R Z4749 u14 14) u78 78),Z640,Z640⟩,⟨(R u91 Z1388 91),Z6410,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2210 u47 47),(R (R Z7817 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4864 u14 14) u42 42) u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6886,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R u111 Z2445 111),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3550,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1113,(R (R Z5547 u42 42) u106 106),Z1113,Z1113⟩,⟨(R u4 Z1836 4),Z7191,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2703⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),Z3801,(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨(R u57 Z1242 57),Z5978,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,Z7477,Z2030,Z2030⟩,(R u53 Z2819 53)⟩,⟨⟨Z713,(R (R Z4782 u14 14) u78 78),Z713,Z713⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6546,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,Z2248,(R u57 Z2950 57)⟩,⟨⟨(R Z913 u66 66),(R (R Z4882 u14 14) u78 78),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u91 Z1598 91),(R (R Z6931 u64 64) u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u111 Z2487 111),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z4907,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u1 Z1666 1),(R (R Z7015 u64 64) u128 128),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2607⟩,⟨⟨(R Z329 u67 67),Z3637,(R Z329 u67 67),(R Z329 u67 67)⟩,⟨Z1151,(R (R Z5713 u42 42) u106 106),Z1151,Z1151⟩,⟨(R u117 Z1907 117),(R (R Z7277 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u4 Z551 4),Z3868,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1317,Z6170,Z1317,Z1317⟩,⟨Z2066,(R (R Z7626 u64 64) u128 128),Z2066,Z2066⟩,(R Z2884 u64 64)⟩,⟨⟨(R u111 Z744 111),(R (R Z4824 u14 14) u78 78),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1479,(R (R Z6709 u64 64) u128 128),Z1479,Z1479⟩,(R Z2294 u106 106),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3427,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),(R (R Z5105 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1762 u66 66) u106 106),Z7077,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,Z2662⟩,⟨⟨(R u68 Z365 68),Z3696,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1177,(R (R Z5772 u42 42) u106 106),Z1177,Z1177⟩,⟨Z1966,(R (R Z7352 u64 64) u128 128),Z1966,Z1966⟩,Z2753⟩,⟨⟨(R u68 Z589 68),(R (R Z4734 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1370 91),Z6326,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2099 57),(R (R Z7732 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z783 u32 32),(R (R Z4852 u14 14) u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1535,Z6823,Z1535,Z1535⟩,(R u111 Z2433 111),Z3092⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3493,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1079,Z5339,Z1079,Z1079⟩,⟨(R Z1814 u67 67),(R (R Z7166 u64 64) u128 128),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2681⟩,⟨⟨(R u65 Z421 65),Z3762,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1213 96),Z5845,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2009,Z7434,Z2009,Z2009⟩,(R u117 Z2785 117)⟩,⟨⟨(R Z646 u78 78),(R (R Z4756 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1392 91),(R (R Z6448 u64 64) u128 128),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 Z2216 111),Z7835,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u121 Z2937 121)⟩,⟨⟨Z864,(R (R Z4868 u14 14) u78 78),Z864,Z864⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6905,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R u111 Z2449 111),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z3581,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1118,Z5586,Z1118,Z1118⟩,⟨(R u68 Z1851 68),Z7197,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2709⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z3823,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R u121 Z1270 121),Z6006,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2035,(R (R Z7488 u64 64) u128 128),Z2035,Z2035⟩,(R u117 Z2833 117)⟩,⟨⟨Z722,(R (R (R (R Z4789 u14 14) u42 42) u78 78) u106 106),Z722,Z722⟩,⟨(R u96 Z1431 96),(R (R Z6597 u64 64) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R Z2264 u42 42),(R u121 Z2973 121)⟩,⟨⟨Z917,(R (R Z4888 u14 14) u78 78),Z917,Z917⟩,⟨(R u96 Z1635 96),Z6938,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u57 (R u53 Z2512 53) 57),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3385,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4938,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1698 65),(R (R Z7030 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2613⟩,⟨⟨Z334,Z3645,Z334,Z334⟩,⟨Z1158,Z5732,Z1158,Z1158⟩,⟨(R u117 Z1914 117),Z7295,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u4 Z560 4),Z3876,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1327,Z6210,Z1327,Z1327⟩,⟨Z2071,(R (R Z7659 u64 64) u128 128),Z2071,Z2071⟩,Z2895⟩,⟨⟨Z748,(R (R Z4840 u14 14) u78 78),Z748,Z748⟩,⟨Z1496,Z6725,Z1496,Z1496⟩,(R u111 Z2336 111),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3443,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1053 117),(R (R Z5153 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1773,(R (R Z7094 u64 64) u128 128),Z1773,Z1773⟩,Z2667⟩,⟨⟨(R u68 Z372 68),Z3725,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1182,(R (R Z5784 u42 42) u106 106),Z1182,Z1182⟩,⟨(R Z1974 u110 110),(R (R Z7369 u64 64) u128 128),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u53 Z2757 53)⟩,⟨⟨Z599,(R (R Z4740 u14 14) u78 78),Z599,Z599⟩,⟨(R u91 Z1377 91),Z6350,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u121 Z2126 121),(R (R Z7758 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u96 Z794 96),(R (R Z4856 u14 14) u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1544,(R (R Z6855 u64 64) u128 128),Z1544,Z1544⟩,(R u111 Z2437 111),(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3527,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1093,Z5401,Z1093,Z1093⟩,⟨Z1818,Z7177,Z1818,Z1818⟩,Z2693⟩,⟨⟨(R u65 Z428 65),Z3778,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1221,Z5860,Z1221,Z1221⟩,⟨Z2013,(R (R Z7452 u64 64) u128 128),Z2013,Z2013⟩,(R u117 Z2789 117)⟩,⟨⟨(R Z650 u78 78),(R (R Z4762 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1410,(R (R Z6490 u64 64) u128 128),Z1410,Z1410⟩,(R u111 Z2222 111),(R u121 Z2941 121)⟩,⟨⟨(R Z887 u2 2),(R (R Z4874 u14 14) u78 78),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u96 Z1588 96),Z6911,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u111 Z2453 111),(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z3586,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1123,(R (R Z5664 u42 42) u106 106),Z1123,Z1123⟩,⟨(R u68 Z1859 68),Z7205,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2715⟩,⟨⟨(R Z515 u3 3),Z3829,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6034,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2044,(R (R Z7521 u64 64) u128 128),Z2044,Z2044⟩,(R u117 Z2843 117)⟩,⟨⟨Z732,(R (R Z4794 u14 14) u78 78),Z732,Z732⟩,⟨(R u96 Z1439 96),Z6630,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2273,(R u121 Z2979 121)⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R (R Z4892 u14 14) u78 78),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R u96 Z1643 96),(R (R Z6958 u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3413,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R (R Z5017 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1734 u2 2) u42 42),Z7042,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,Z2639⟩,⟨⟨(R u4 Z341 4),Z3675,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1163,(R (R Z5757 u42 42) u106 106),Z1163,Z1163⟩,⟨Z1937,Z7301,Z1937,Z1937⟩,(R u117 Z2744 117)⟩,⟨⟨(R u4 Z566 4),Z3880,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1335,Z6238,Z1335,Z1335⟩,⟨Z2077,(R (R Z7681 u64 64) u128 128),Z2077,Z2077⟩,(R Z2906 u128 128)⟩,⟨⟨Z752,(R (R Z4844 u14 14) u78 78),Z752,Z752⟩,⟨Z1500,Z6773,Z1500,Z1500⟩,(R u46 Z2356 46),Z3068⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3469,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1062 117),(R (R Z5248 u42 42) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1789 u3 3),Z7123,(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2672⟩,⟨⟨(R u68 Z379 68),Z3732,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1192,Z5821,Z1192,Z1192⟩,⟨Z1984,(R (R Z7397 u64 64) u128 128),Z1984,Z1984⟩,(R u53 Z2761 53)⟩,⟨⟨(R Z621 u14 14),(R (R Z4744 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1384 91),Z6378,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2191,(R (R Z7786 u64 64) u128 128),Z2191,Z2191⟩,(R u57 Z2929 57)⟩,⟨⟨Z811,(R (R (R (R Z4860 u14 14) u42 42) u78 78) u106 106),Z811,Z811⟩,⟨Z1568,(R (R Z6877 u64 64) u128 128),Z1568,Z1568⟩,(R u111 Z2441 111),(R Z3103 u128 128)⟩⟩,⟨⟨⟨Z244,Z3540,Z244,Z244⟩,⟨Z1103,(R (R Z5532 u42 42) u106 106),Z1103,Z1103⟩,⟨(R u4 Z1828 4),Z7183,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2698⟩,⟨⟨Z440,Z3787,Z440,Z440⟩,⟨(R u96 Z1226 96),Z5958,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u111 Z2020 111),(R (R Z7460 u64 64) u128 128),(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u53 Z2809 53)⟩,⟨⟨Z707,(R (R Z4766 u14 14) u78 78),Z707,Z707⟩,⟨(R (R Z1419 u27 27) u32 32),Z6514,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R u111 Z2234 111),(R u121 Z2945 121)⟩,⟨⟨Z901,(R (R Z4878 u14 14) u78 78),Z901,Z901⟩,⟨(R u91 Z1592 91),Z6921,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u46 Z2469 46),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨⟨Z301,Z3594,Z301,Z301⟩,⟨Z1127,(R (R Z5668 u42 42) u106 106),Z1127,Z1127⟩,⟨(R u68 Z1864 68),(R (R Z7237 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2721 53)⟩,⟨⟨(R u91 Z529 91),Z3837,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1299,(R (R Z6100 u64 64) u128 128),Z1299,Z1299⟩,⟨Z2056,(R (R Z7556 u64 64) u128 128),Z2056,Z2056⟩,(R u117 Z2847 117)⟩,⟨⟨Z736,(R (R Z4798 u14 14) u78 78),Z736,Z736⟩,⟨Z1453,Z6654,Z1453,Z1453⟩,Z2278,(R u57 Z3001 57)⟩,⟨⟨(R u91 Z954 91),(R (R Z4896 u14 14) u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u96 Z1653 96),(R (R Z6991 u64 64) u128 128),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2581,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3372,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R (R Z4901 u14 14) u78 78),Z970,Z970⟩,⟨(R (R u96 Z1658 96) u128 128),Z7004,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2601⟩,⟨⟨Z322,Z3632,Z322,Z322⟩,⟨Z1135,Z5692,Z1135,Z1135⟩,⟨(R u117 Z1900 117),Z7263,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2729 53)⟩,⟨⟨(R Z541 u67 67),Z3860,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1310,Z6162,Z1310,Z1310⟩,⟨Z2062,(R (R Z7604 u64 64) u128 128),Z2062,Z2062⟩,(R Z2880 u64 64)⟩,⟨⟨(R u111 Z741 111),(R (R Z4821 u14 14) u78 78),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1473,Z6682,Z1473,Z1473⟩,(R Z2291 u106 106),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3422,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),Z5071,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1750,Z7068,Z1750,Z1750⟩,Z2658⟩,⟨⟨(R u4 Z352 4),Z3690,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1172,(R (R Z5766 u42 42) u106 106),Z1172,Z1172⟩,⟨Z1954,(R (R Z7331 u64 64) u128 128),Z1954,Z1954⟩,(R u117 Z2750 117)⟩,⟨⟨(R u68 Z583 68),Z3885,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1340,Z6286,Z1340,Z1340⟩,⟨Z2082,(R (R Z7717 u64 64) u128 128),Z2082,Z2082⟩,(R Z2911 u128 128)⟩,⟨⟨(R Z780 u14 14),(R (R (R (R Z4849 u14 14) u42 42) u78 78) u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u96 Z1527 96),(R (R Z6792 u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u111 Z2430 111),Z3086⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3488,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1070,Z5296,Z1070,Z1070⟩,⟨Z1805,(R (R Z7144 u64 64) u128 128),Z1805,Z1805⟩,Z2678⟩,⟨⟨(R u1 Z398 1),Z3741,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1208 u32 32),Z5839,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2005 111),(R (R Z7422 u64 64) u128 128),(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u117 Z2782 117)⟩,⟨⟨Z641,(R (R Z4750 u14 14) u78 78),Z641,Z641⟩,⟨(R u91 Z1389 91),Z6414,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2212 u47 47),(R (R Z7822 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4865 u14 14) u42 42) u78 78) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1581 96),(R (R Z6900 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u111 Z2446 111),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨Z257,Z3563,Z257,Z257⟩,⟨Z1114,(R (R Z5549 u42 42) u106 106),Z1114,Z1114⟩,⟨(R u4 Z1837 4),Z7193,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2704⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z3803,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R u57 Z1253 57),Z5990,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2031,(R (R Z7478 u64 64) u128 128),Z2031,Z2031⟩,(R u53 Z2820 53)⟩,⟨⟨Z716,(R (R Z4785 u14 14) u78 78),Z716,Z716⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6562,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,Z2250,(R u57 Z2951 57)⟩,⟨⟨(R Z914 u66 66),(R (R Z4884 u14 14) u78 78),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1599,Z6934,Z1599,Z1599⟩,(R u111 Z2489 111),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R (R Z4911 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1689 65),(R (R Z7021 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2608⟩,⟨⟨(R Z330 u67 67),Z3641,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1153,(R (R Z5715 u42 42) u106 106),Z1153,Z1153⟩,⟨(R u117 Z1909 117),(R (R Z7282 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u4 Z554 4),Z3873,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1319,Z6178,Z1319,Z1319⟩,⟨Z2067,(R (R Z7632 u64 64) u128 128),Z2067,Z2067⟩,(R Z2885 u64 64)⟩,⟨⟨Z745,(R (R Z4825 u14 14) u78 78),Z745,Z745⟩,⟨Z1481,(R (R Z6710 u64 64) u128 128),Z1481,Z1481⟩,Z2295,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3428,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1027 53),Z5109,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1763 u66 66) u106 106),Z7080,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,Z2663⟩,⟨⟨(R u68 Z366 68),Z3719,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1179,(R (R Z5777 u42 42) u106 106),Z1179,Z1179⟩,⟨(R Z1971 u110 110),(R (R Z7361 u64 64) u128 128),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u53 Z2754 53)⟩,⟨⟨(R u68 Z590 68),(R (R Z4735 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1372 91),Z6342,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2121 121),(R (R Z7740 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4853 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1537 96),(R (R Z6828 u64 64) u128 128),(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u111 Z2434 111),Z3093⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3498,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1087,(R (R Z5375 u42 42) u106 106),Z1087,Z1087⟩,⟨(R Z1815 u67 67),(R (R Z7172 u64 64) u128 128),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2683⟩,⟨⟨(R u65 Z422 65),Z3763,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1216 96),Z5854,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2010,Z7439,Z2010,Z2010⟩,(R u117 Z2786 117)⟩,⟨⟨(R Z647 u78 78),(R (R (R (R Z4758 u14 14) u42 42) u78 78) u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u91 Z1393 91),Z6470,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2219,(R (R Z7836 u64 64) u128 128),Z2219,Z2219⟩,(R u121 Z2938 121)⟩,⟨⟨Z879,(R (R Z4871 u14 14) u78 78),Z879,Z879⟩,⟨(R u96 (R u91 Z1585 91) 96),Z6906,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,(R u111 Z2450 111),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z3582,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1119,Z5657,Z1119,Z1119⟩,⟨(R u68 Z1853 68),Z7200,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2710⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z3826,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨(R u121 Z1271 121),Z6010,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2038,(R (R Z7500 u64 64) u128 128),Z2038,Z2038⟩,(R u117 Z2834 117)⟩,⟨⟨(R Z728 u47 47),(R (R Z4791 u14 14) u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u96 Z1432 96),(R (R Z6600 u64 64) u128 128),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R Z2266 u42 42),(R u121 Z2974 121)⟩,⟨⟨Z924,(R (R Z4889 u14 14) u78 78),Z924,Z924⟩,⟨(R u96 Z1637 96),Z6940,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u57 (R u53 Z2518 53) 57),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3386,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R (R Z4942 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1703 65),(R (R Z7036 u64 64) u128 128),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2623⟩,⟨⟨(R u4 Z335 4),Z3647,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1160,Z5733,Z1160,Z1160⟩,⟨(R u117 Z1917 117),Z7296,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2741 117)⟩,⟨⟨(R u4 Z561 4),Z3877,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1328,Z6214,Z1328,Z1328⟩,⟨Z2072,(R (R Z7666 u64 64) u128 128),Z2072,Z2072⟩,Z2898⟩,⟨⟨(R u111 Z749 111),(R (R Z4841 u14 14) u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1497,(R (R Z6730 u64 64) u128 128),Z1497,Z1497⟩,(R Z2346 u110 110),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3445,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u117 Z1056 117),Z5176,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1782,(R (R Z7106 u64 64) u128 128),Z1782,Z1782⟩,Z2668⟩,⟨⟨(R u68 Z373 68),Z3726,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1183,(R (R Z5786 u42 42) u106 106),Z1183,Z1183⟩,⟨(R Z1975 u110 110),(R (R Z7382 u64 64) u128 128),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u53 Z2758 53)⟩,⟨⟨Z615,(R (R (R (R Z4741 u14 14) u42 42) u78 78) u106 106),Z615,Z615⟩,⟨(R u91 Z1378 91),Z6358,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2128 121),(R (R Z7762 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u96 Z803 96),(R (R Z4857 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1551 u78 78),(R (R Z6862 u64 64) u128 128),(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R u111 Z2438 111),(R Z3100 u128 128)⟩⟩,⟨⟨⟨Z225,Z3530,Z225,Z225⟩,⟨Z1098,Z5406,Z1098,Z1098⟩,⟨(R u4 Z1822 4),Z7179,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2694⟩,⟨⟨(R u65 Z430 65),Z3780,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1222 96),Z5866,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u111 Z2014 111),Z7455,(R u111 Z2014 111),(R u111 Z2014 111)⟩,Z2806⟩,⟨⟨Z651,(R (R Z4763 u14 14) u78 78),Z651,Z651⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z6491 u64 64) u128 128),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2224,(R u121 Z2942 121)⟩,⟨⟨(R Z888 u2 2),(R (R Z4875 u14 14) u78 78),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u96 Z1589 96),(R (R Z6916 u64 64) u128 128),(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2454,(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨⟨Z281,Z3589,Z281,Z281⟩,⟨Z1124,(R (R Z5665 u42 42) u106 106),Z1124,Z1124⟩,⟨(R u68 Z1860 68),(R (R Z7214 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2716⟩,⟨⟨(R (R Z517 u3 3) u27 27),Z3830,(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨(R u121 Z1279 121),Z6078,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2047,Z7522,Z2047,Z2047⟩,(R u117 Z2844 117)⟩,⟨⟨Z733,(R (R Z4795 u14 14) u78 78),Z733,Z733⟩,⟨Z1447,Z6646,Z1447,Z1447⟩,Z2274,(R u121 Z2981 121)⟩,⟨⟨(R (R Z942 u3 3) u27 27),(R (R Z4893 u14 14) u78 78),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R u96 Z1644 96),(R (R Z6970 u64 64) u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3415,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u68 Z1004 68),Z5032,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1735 u2 2),Z7044,(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2645⟩,⟨⟨(R u4 Z345 4),Z3683,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1165,(R (R Z5759 u42 42) u106 106),Z1165,Z1165⟩,⟨(R u46 Z1939 46),Z7302,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u68 Z574 68),Z3881,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1336,Z6242,Z1336,Z1336⟩,⟨Z2078,(R (R Z7687 u64 64) u128 128),Z2078,Z2078⟩,(R Z2907 u128 128)⟩,⟨⟨Z758,(R (R Z4845 u14 14) u78 78),Z758,Z758⟩,⟨Z1505,(R (R Z6778 u64 64) u128 128),Z1505,Z1505⟩,(R u46 Z2362 46),Z3072⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3470,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1064 117),(R (R Z5258 u42 42) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1796,(R (R Z7127 u64 64) u128 128),Z1796,Z1796⟩,Z2673⟩,⟨⟨Z384,Z3733,Z384,Z384⟩,⟨Z1195,Z5823,Z1195,Z1195⟩,⟨(R Z1998 u47 47),Z7400,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u53 Z2762 53)⟩,⟨⟨Z637,(R (R Z4745 u14 14) u78 78),Z637,Z637⟩,⟨(R u91 Z1385 91),Z6394,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2193,(R (R Z7790 u64 64) u128 128),Z2193,Z2193⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4861 u14 14) u42 42) u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1569,(R (R Z6883 u64 64) u128 128),Z1569,Z1569⟩,(R u111 Z2442 111),(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3545,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1105,(R (R Z5542 u42 42) u106 106),Z1105,Z1105⟩,⟨(R u4 Z1831 4),Z7186,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2699⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z3789,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u96 Z1228 96),Z5962,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u111 Z2021 111),Z7463,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u53 Z2810 53)⟩,⟨⟨Z708,(R (R Z4767 u14 14) u78 78),Z708,Z708⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6526,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,Z2239,Z2946⟩,⟨⟨Z903,(R (R Z4879 u14 14) u78 78),Z903,Z903⟩,⟨Z1593,Z6923,Z1593,Z1593⟩,Z2472,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R Z302 u3 3),Z3596,(R Z302 u3 3),(R Z302 u3 3)⟩,⟨Z1128,(R (R Z5670 u42 42) u106 106),Z1128,Z1128⟩,⟨Z1871,Z7238,Z1871,Z1871⟩,(R u53 Z2724 53)⟩,⟨⟨(R u91 Z531 91),Z3839,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1300,Z6114,Z1300,Z1300⟩,⟨Z2057,(R (R Z7566 u64 64) u128 128),Z2057,Z2057⟩,(R u117 Z2848 117)⟩,⟨⟨Z737,(R (R Z4814 u14 14) u78 78),Z737,Z737⟩,⟨Z1469,Z6666,Z1469,Z1469⟩,Z2285,(R u57 Z3002 57)⟩,⟨⟨Z956,(R (R Z4897 u14 14) u78 78),Z956,Z956⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z7000 u64 64) u128 128),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2582,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3373,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R Z4902 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1659,Z7007,Z1659,Z1659⟩,Z2602⟩,⟨⟨Z327,Z3633,Z327,Z327⟩,⟨Z1137,Z5696,Z1137,Z1137⟩,⟨(R u117 Z1903 117),(R (R Z7264 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2732 53)⟩,⟨⟨Z546,Z3861,Z546,Z546⟩,⟨Z1313,(R (R Z6166 u64 64) u128 128),Z1313,Z1313⟩,⟨Z2064,(R (R Z7611 u64 64) u128 128),Z2064,Z2064⟩,(R Z2881 u64 64)⟩,⟨⟨Z742,(R (R Z4822 u14 14) u78 78),Z742,Z742⟩,⟨Z1474,(R (R Z6686 u64 64) u128 128),Z1474,Z1474⟩,(R Z2292 u106 106),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3424,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u68 Z1013 68),Z5082,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1760 u66 66) u106 106),Z7071,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,Z2660⟩,⟨⟨(R u4 Z353 4),Z3691,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1175,(R (R Z5768 u42 42) u106 106),Z1175,Z1175⟩,⟨Z1962,Z7334,Z1962,Z1962⟩,(R u117 Z2751 117)⟩,⟨⟨(R u68 Z586 68),Z3886,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1368 91),(R (R Z6290 u64 64) u128 128),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2083,(R (R Z7722 u64 64) u128 128),Z2083,Z2083⟩,(R u57 Z2914 57)⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R Z4850 u14 14) u78 78),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u96 Z1528 96),(R (R Z6805 u64 64) u128 128),(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u111 Z2431 111),Z3087⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3489,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1076,Z5303,Z1076,Z1076⟩,⟨Z1808,(R (R Z7151 u64 64) u128 128),Z1808,Z1808⟩,Z2679⟩,⟨⟨(R u65 Z415 65),Z3743,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1210 96),Z5841,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2007,Z7428,Z2007,Z2007⟩,(R u117 Z2783 117)⟩,⟨⟨Z644,(R (R Z4752 u14 14) u78 78),Z644,Z644⟩,⟨(R u91 Z1390 91),Z6426,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2214 u47 47),(R (R Z7826 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4866 u14 14) u42 42) u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1582 96),Z6901,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u111 Z2447 111),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨Z264,Z3566,Z264,Z264⟩,⟨Z1115,Z5562,Z1115,Z1115⟩,⟨(R u4 Z1838 4),Z7194,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2705⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z3805,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5994,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2032,Z7481,Z2032,Z2032⟩,(R u53 Z2821 53)⟩,⟨⟨Z717,(R (R Z4787 u14 14) u78 78),Z717,Z717⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z6568 u64 64) u128 128),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,Z2259,(R u57 Z2953 57)⟩,⟨⟨(R Z915 u66 66),(R (R Z4885 u14 14) u78 78),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u96 Z1633 96),Z6935,(R u96 Z1633 96),(R u96 Z1633 96)⟩,Z2498,(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3382,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u4 Z984 4),Z4919,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1692 65),Z7022,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2609⟩,⟨⟨(R Z332 u67 67),Z3642,(R Z332 u67 67),(R Z332 u67 67)⟩,⟨Z1155,Z5727,Z1155,Z1155⟩,⟨(R u117 Z1911 117),(R (R Z7286 u64 64) u128 128),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u4 Z555 4),Z3874,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1322,Z6182,Z1322,Z1322⟩,⟨Z2068,(R (R Z7642 u64 64) u128 128),Z2068,Z2068⟩,Z2891⟩,⟨⟨(R u111 Z746 111),(R (R Z4838 u14 14) u78 78),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1487,Z6716,Z1487,Z1487⟩,(R Z2321 u47 47),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3430,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1032 53),Z5114,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1764 u66 66) u106 106),(R (R Z7081 u64 64) u128 128),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,Z2665⟩,⟨⟨(R u68 Z367 68),Z3721,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1180,(R (R Z5779 u42 42) u106 106),Z1180,Z1180⟩,⟨(R Z1972 u110 110),Z7365,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u53 Z2755 53)⟩,⟨⟨(R u68 Z592 68),(R (R Z4737 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1373 91),(R (R Z6346 u64 64) u128 128),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2123 121),(R (R Z7747 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u96 Z790 96),(R (R Z4854 u14 14) u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1539 96),(R (R Z6838 u64 64) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u111 Z2435 111),Z3094⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3500,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1088,(R (R Z5379 u42 42) u106 106),Z1088,Z1088⟩,⟨(R Z1816 u67 67),Z7173,(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z2684⟩,⟨⟨(R u65 Z424 65),Z3775,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1217 96),Z5855,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u111 Z2011 111),Z7442,(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u117 Z2787 117)⟩,⟨⟨(R Z648 u78 78),(R (R Z4759 u14 14) u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1394,Z6486,Z1394,Z1394⟩,⟨(R u111 Z2220 111),(R (R Z7842 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u121 Z2939 121)⟩,⟨⟨Z882,(R (R Z4872 u14 14) u78 78),Z882,Z882⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6908,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,(R u111 Z2451 111),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R Z277 u66 66),Z3583,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1120,Z5660,Z1120,Z1120⟩,⟨(R u68 Z1854 68),(R (R Z7201 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2713⟩,⟨⟨Z493,Z3827,Z493,Z493⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6022,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2040,(R (R Z7511 u64 64) u128 128),Z2040,Z2040⟩,(R u117 Z2835 117)⟩,⟨⟨(R Z729 u47 47),(R (R Z4792 u14 14) u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u96 Z1433 96),(R (R Z6626 u64 64) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2267,(R u121 Z2976 121)⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R (R Z4890 u14 14) u78 78),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R u96 Z1638 96),Z6941,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z4977,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1706,Z7037,Z1706,Z1706⟩,Z2634⟩,⟨⟨(R u4 Z339 4),Z3651,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1161,Z5737,Z1161,Z1161⟩,⟨Z1924,Z7298,Z1924,Z1924⟩,(R u117 Z2742 117)⟩,⟨⟨(R u4 Z563 4),Z3878,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1329,Z6226,Z1329,Z1329⟩,⟨Z2073,(R (R Z7672 u64 64) u128 128),Z2073,Z2073⟩,Z2901⟩,⟨⟨(R u111 Z750 111),(R (R Z4842 u14 14) u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1498,(R (R Z6747 u64 64) u128 128),Z1498,Z1498⟩,(R u46 Z2350 46),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨⟨Z175,Z3446,Z175,Z175⟩,⟨(R u117 Z1058 117),Z5192,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1787 u3 3),(R (R Z7117 u64 64) u128 128),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2670⟩,⟨⟨(R u68 Z377 68),Z3727,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1186,(R (R Z5788 u42 42) u106 106),Z1186,Z1186⟩,⟨(R Z1976 u110 110),(R (R Z7387 u64 64) u128 128),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u53 Z2759 53)⟩,⟨⟨Z619,(R (R Z4742 u14 14) u78 78),Z619,Z619⟩,⟨(R u91 Z1379 91),Z6362,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2131 u106 106),(R (R Z7768 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u96 Z804 96),(R (R Z4858 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1553,(R (R Z6868 u64 64) u128 128),Z1553,Z1553⟩,(R u111 Z2439 111),(R Z3101 u128 128)⟩⟩,⟨⟨⟨Z228,Z3531,Z228,Z228⟩,⟨Z1100,Z5417,Z1100,Z1100⟩,⟨(R u4 Z1825 4),Z7180,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2695⟩,⟨⟨(R u65 Z431 65),Z3784,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1223 96),Z5871,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2016,Z7456,Z2016,Z2016⟩,(R u53 Z2807 53)⟩,⟨⟨Z705,(R (R Z4764 u14 14) u78 78),Z705,Z705⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z6492 u64 64) u128 128),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,(R u111 Z2228 111),(R u121 Z2943 121)⟩,⟨⟨(R Z890 u2 2),(R (R Z4876 u14 14) u78 78),(R Z890 u2 2),(R Z890 u2 2)⟩,⟨(R u91 Z1590 91),Z6917,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u46 Z2465 46),(R Z3206 u128 128)⟩⟩,⟨⟨⟨Z289,Z3591,Z289,Z289⟩,⟨Z1125,(R (R Z5666 u42 42) u106 106),Z1125,Z1125⟩,⟨(R u68 Z1862 68),(R (R Z7226 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2717⟩,⟨⟨(R (R Z518 u3 3) u27 27),Z3833,(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R u121 Z1280 121),Z6094,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,(R (R Z7530 u64 64) u128 128),Z2052,Z2052⟩,(R u117 Z2845 117)⟩,⟨⟨Z734,(R (R Z4796 u14 14) u78 78),Z734,Z734⟩,⟨Z1448,(R (R Z6650 u64 64) u128 128),Z1448,Z1448⟩,Z2275,(R Z2998 u106 106)⟩,⟨⟨(R u91 Z948 91),(R (R Z4894 u14 14) u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u96 Z1646 96),Z6976,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2560,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3417,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),Z5042,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1736 u2 2) u42 42),(R (R Z7052 u64 64) u128 128),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,Z2646⟩,⟨⟨(R u4 Z346 4),Z3684,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1166,(R (R Z5761 u42 42) u106 106),Z1166,Z1166⟩,⟨(R u46 Z1942 46),Z7305,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u68 Z577 68),Z3882,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1337,Z6260,Z1337,Z1337⟩,⟨Z2079,Z7688,Z2079,Z2079⟩,Z2908⟩,⟨⟨Z765,(R (R Z4846 u14 14) u78 78),Z765,Z765⟩,⟨Z1507,Z6781,Z1507,Z1507⟩,(R u46 (R (R Z2370 u14 14) u42 42) 46),(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3471,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u117 Z1065 117),(R (R Z5273 u42 42) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1797,Z7128,Z1797,Z1797⟩,Z2674⟩,⟨⟨Z387,Z3735,Z387,Z387⟩,⟨Z1198,Z5826,Z1198,Z1198⟩,⟨(R Z2001 u47 47),Z7401,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u53 Z2763 53)⟩,⟨⟨Z638,(R (R Z4746 u14 14) u78 78),Z638,Z638⟩,⟨(R u91 Z1386 91),(R (R Z6398 u64 64) u128 128),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2198,(R (R Z7796 u64 64) u128 128),Z2198,Z2198⟩,(R u121 Z2931 121)⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4862 u14 14) u42 42) u78 78) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1573,Z6884,Z1573,Z1573⟩,(R u111 Z2443 111),Z3105⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3547,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1107,(R (R Z5543 u42 42) u106 106),Z1107,Z1107⟩,⟨(R u4 Z1833 4),(R (R Z7187 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2700⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),Z3791,(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨Z1231,Z5966,Z1231,Z1231⟩,⟨(R u111 Z2023 111),(R (R Z7467 u64 64) u128 128),(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u53 Z2817 53)⟩,⟨⟨Z710,(R (R (R (R Z4774 u14 14) u42 42) u78 78) u106 106),Z710,Z710⟩,⟨(R u91 Z1422 91),(R (R Z6530 u64 64) u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2242,(R u57 Z2947 57)⟩,⟨⟨Z908,(R (R Z4880 u14 14) u78 78),Z908,Z908⟩,⟨Z1594,Z6924,Z1594,Z1594⟩,(R (R Z2479 u47 47) u64 64),Z3211⟩⟩,⟨⟨⟨(R Z303 u3 3),Z3611,(R Z303 u3 3),(R Z303 u3 3)⟩,⟨Z1129,(R (R Z5671 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u53 Z1874 53),(R (R Z7247 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2725 53)⟩,⟨⟨Z532,Z3854,Z532,Z532⟩,⟨Z1302,Z6126,Z1302,Z1302⟩,⟨Z2058,(R (R Z7577 u64 64) u128 128),Z2058,Z2058⟩,Z2857⟩,⟨⟨(R u111 Z738 111),(R (R (R (R Z4816 u14 14) u42 42) u78 78) u106 106),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1470,(R (R Z6669 u64 64) u128 128),Z1470,Z1470⟩,Z2287,(R u57 Z3010 57)⟩,⟨⟨(R u91 Z958 91),(R (R Z4898 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R u96 Z1655 96) u128 128),Z7001,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2585,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R Z4903 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u1 Z1663 1),(R (R Z7008 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2605⟩,⟨⟨(R Z328 u67 67),Z3635,(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1146,(R (R Z5712 u42 42) u106 106),Z1146,Z1146⟩,⟨(R u117 Z1905 117),(R (R Z7271 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u4 Z548 4),Z3866,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1316,(R (R Z6168 u64 64) u128 128),Z1316,Z1316⟩,⟨Z2065,(R (R Z7622 u64 64) u128 128),Z2065,Z2065⟩,(R Z2883 u64 64)⟩,⟨⟨Z743,(R (R Z4823 u14 14) u78 78),Z743,Z743⟩,⟨Z1476,(R (R Z6688 u64 64) u128 128),Z1476,Z1476⟩,Z2293,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3425,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),Z5087,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1761 u66 66),Z7072,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2661⟩,⟨⟨(R u68 Z361 68),Z3692,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1176,(R (R Z5770 u42 42) u106 106),Z1176,Z1176⟩,⟨Z1963,(R (R Z7342 u64 64) u128 128),Z1963,Z1963⟩,(R u117 Z2752 117)⟩,⟨⟨(R u68 Z587 68),(R (R Z4733 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1369 91),(R (R Z6292 u64 64) u128 128),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2095 57),(R (R Z7726 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4851 u14 14) u78 78),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u96 Z1530 96),(R (R Z6817 u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u111 Z2432 111),Z3088⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3491,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1077,Z5334,Z1077,Z1077⟩,⟨(R Z1813 u67 67),(R (R Z7162 u64 64) u128 128),(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2680⟩,⟨⟨(R u65 Z418 65),Z3756,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1212,Z5843,Z1212,Z1212⟩,⟨(R u111 Z2008 111),(R (R Z7433 u64 64) u128 128),(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u117 Z2784 117)⟩,⟨⟨Z645,(R (R Z4754 u14 14) u78 78),Z645,Z645⟩,⟨(R u91 Z1391 91),Z6442,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2215 u47 47),(R (R Z7832 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z2936 121)⟩,⟨⟨Z859,(R (R (R (R Z4867 u14 14) u42 42) u78 78) u106 106),Z859,Z859⟩,⟨(R u96 Z1583 96),Z6902,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u111 Z2448 111),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨Z270,Z3568,Z270,Z270⟩,⟨Z1116,Z5570,Z1116,Z1116⟩,⟨(R u68 Z1848 68),Z7196,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2707⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z3806,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u121 Z1268 121),Z6002,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2033,(R (R Z7482 u64 64) u128 128),Z2033,Z2033⟩,(R u53 Z2822 53)⟩,⟨⟨Z719,(R (R Z4788 u14 14) u78 78),Z719,Z719⟩,⟨(R u91 Z1430 91),Z6578,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2261,(R u57 Z2955 57)⟩,⟨⟨(R Z916 u66 66),(R (R Z4886 u14 14) u78 78),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u96 Z1634 96),Z6937,(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R (R Z2506 u110 110) u128 128),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3384,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R (R Z4927 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1694 65),(R (R Z7026 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2611⟩,⟨⟨(R Z333 u67 67),Z3644,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1156,Z5728,Z1156,Z1156⟩,⟨(R u117 Z1913 117),(R (R Z7292 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u4 Z557 4),Z3875,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1326,Z6206,Z1326,Z1326⟩,⟨Z2070,(R (R Z7651 u64 64) u128 128),Z2070,Z2070⟩,Z2892⟩,⟨⟨(R u111 Z747 111),(R (R (R (R Z4839 u14 14) u42 42) u78 78) u106 106),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1495,Z6719,Z1495,Z1495⟩,(R u111 Z2334 111),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3441,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),(R (R Z5128 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1765,Z7086,Z1765,Z1765⟩,Z2666⟩,⟨⟨(R u68 Z371 68),Z3722,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1181,(R (R Z5781 u42 42) u106 106),Z1181,Z1181⟩,⟨Z1973,Z7368,Z1973,Z1973⟩,(R u53 Z2756 53)⟩,⟨⟨Z595,(R (R Z4739 u14 14) u78 78),Z595,Z595⟩,⟨(R u91 Z1375 91),(R (R Z6348 u64 64) u128 128),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2125 121),(R (R Z7753 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u96 Z792 96),(R (R Z4855 u14 14) u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 Z1541 96),(R (R Z6847 u64 64) u128 128),(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R u111 Z2436 111),Z3098⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3505,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1090,(R (R Z5380 u42 42) u106 106),Z1090,Z1090⟩,⟨(R Z1817 u67 67),Z7176,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2691⟩,⟨⟨(R u65 Z427 65),Z3776,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1219 96),Z5858,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u111 Z2012 111),(R (R Z7443 u64 64) u128 128),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u117 Z2788 117)⟩,⟨⟨(R Z649 u78 78),(R (R Z4760 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1409,(R (R Z6489 u64 64) u128 128),Z1409,Z1409⟩,⟨(R u111 Z2221 111),(R (R Z7848 u64 64) u128 128),(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z885 u2 2),(R (R Z4873 u14 14) u78 78),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u96 Z1587 96),Z6909,(R u96 Z1587 96),(R u96 Z1587 96)⟩,(R u111 Z2452 111),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z3585,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1121,Z5662,Z1121,Z1121⟩,⟨(R u68 Z1857 68),Z7204,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2714⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z3828,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z6028 u64 64) u128 128),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2041,Z7513,Z2041,Z2041⟩,(R u117 Z2836 117)⟩,⟨⟨(R Z730 u47 47),(R (R Z4793 u14 14) u78 78),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u96 Z1438 96),(R (R Z6628 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R Z2268 u42 42),(R u121 Z2977 121)⟩,⟨⟨(R Z940 u3 3),(R (R Z4891 u14 14) u78 78),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u96 Z1640 96),(R (R Z6945 u64 64) u128 128),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z5016 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1712,Z7038,Z1712,Z1712⟩,Z2635⟩,⟨⟨(R u4 Z340 4),Z3661,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1162,Z5746,Z1162,Z1162⟩,⟨(R u46 Z1935 46),Z7299,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u4 Z564 4),Z3879,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1330,(R (R Z6232 u64 64) u128 128),Z1330,Z1330⟩,⟨Z2076,(R (R Z7677 u64 64) u128 128),Z2076,Z2076⟩,Z2904⟩,⟨⟨(R u111 Z751 111),(R (R Z4843 u14 14) u78 78),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1499,(R (R Z6763 u64 64) u128 128),Z1499,Z1499⟩,(R u46 Z2351 46),Z3052⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3465,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),(R (R Z5225 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1788 u3 3),Z7119,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2671⟩,⟨⟨(R u68 Z378 68),Z3729,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1189,Z5792,Z1189,Z1189⟩,⟨Z1977,(R (R Z7391 u64 64) u128 128),Z1977,Z1977⟩,(R u53 Z2760 53)⟩,⟨⟨(R Z620 u14 14),(R (R Z4743 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1381 91),Z6366,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2189,Z7782,Z2189,Z2189⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z806 u78 78),(R (R (R (R Z4859 u14 14) u42 42) u78 78) u106 106),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1567,(R (R Z6873 u64 64) u128 128),Z1567,Z1567⟩,(R u111 Z2440 111),Z3102⟩⟩,⟨⟨⟨Z238,Z3538,Z238,Z238⟩,⟨Z1101,(R (R Z5522 u42 42) u106 106),Z1101,Z1101⟩,⟨(R u4 Z1827 4),Z7182,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2697⟩,⟨⟨Z436,Z3786,Z436,Z436⟩,⟨Z1224,Z5954,Z1224,Z1224⟩,⟨(R u111 Z2018 111),Z7459,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u53 Z2808 53)⟩,⟨⟨Z706,(R (R Z4765 u14 14) u78 78),Z706,Z706⟩,⟨(R Z1418 u27 27),Z6494,(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R u111 Z2233 111),(R u121 Z2944 121)⟩,⟨⟨Z895,(R (R Z4877 u14 14) u78 78),Z895,Z895⟩,⟨(R u91 Z1591 91),Z6920,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u46 Z2467 46),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨⟨Z295,Z3593,Z295,Z295⟩,⟨Z1126,(R (R Z5667 u42 42) u106 106),Z1126,Z1126⟩,⟨(R u68 Z1863 68),Z7229,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2718⟩,⟨⟨(R u91 Z525 91),Z3835,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1288,(R (R Z6098 u64 64) u128 128),Z1288,Z1288⟩,⟨Z2055,(R (R Z7538 u64 64) u128 128),Z2055,Z2055⟩,(R u117 Z2846 117)⟩,⟨⟨(R u111 Z735 111),(R (R Z4797 u14 14) u78 78),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1450,(R (R Z6652 u64 64) u128 128),Z1450,Z1450⟩,Z2276,(R u57 Z3000 57)⟩,⟨⟨(R u91 Z952 91),(R (R Z4895 u14 14) u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u96 Z1649 96),(R (R Z6981 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2576,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3418,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),Z5044,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1738 u2 2) u42 42),Z7053,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,Z2649⟩,⟨⟨(R u4 Z347 4),Z3686,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1167,(R (R Z5762 u42 42) u106 106),Z1167,Z1167⟩,⟨Z1947,(R (R Z7306 u64 64) u128 128),Z1947,Z1947⟩,(R u117 Z2748 117)⟩,⟨⟨(R u68 Z580 68),Z3883,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1338,Z6270,Z1338,Z1338⟩,⟨Z2080,(R (R Z7696 u64 64) u128 128),Z2080,Z2080⟩,(R Z2909 u128 128)⟩,⟨⟨Z767,(R (R Z4847 u14 14) u78 78),Z767,Z767⟩,⟨Z1509,Z6787,Z1509,Z1509⟩,(R u111 Z2428 111),(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3472,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),(R (R Z5275 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1799,Z7132,Z1799,Z1799⟩,Z2675⟩,⟨⟨(R u1 Z389 1),Z3737,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),Z5828,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2002 u47 47),Z7409,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u117 Z2780 117)⟩,⟨⟨Z639,(R (R Z4747 u14 14) u78 78),Z639,Z639⟩,⟨(R u91 Z1387 91),(R (R Z6400 u64 64) u128 128),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2199,(R (R Z7807 u64 64) u128 128),Z2199,Z2199⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4863 u14 14) u42 42) u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1574 u27 27) u32 32),Z6885,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u111 Z2444 111),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z3548,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1110,(R (R Z5544 u42 42) u106 106),Z1110,Z1110⟩,⟨(R u4 Z1834 4),Z7190,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2701⟩,⟨⟨(R (R Z464 u2 2) u42 42),Z3799,(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨Z1235,Z5974,Z1235,Z1235⟩,⟨Z2026,(R (R Z7473 u64 64) u128 128),Z2026,Z2026⟩,(R u53 Z2818 53)⟩,⟨⟨Z711,(R (R Z4781 u14 14) u78 78),Z711,Z711⟩,⟨(R u91 Z1424 91),(R (R Z6532 u64 64) u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2247,(R u57 Z2948 57)⟩,⟨⟨(R Z911 u66 66),(R (R Z4881 u14 14) u78 78),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u91 Z1596 91),Z6926,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u111 Z2485 111),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨(R Z304 u3 3),Z3613,(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1132,Z5683,Z1132,Z1132⟩,⟨(R u53 Z1885 53),(R (R Z7256 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2726 53)⟩,⟨⟨(R u91 Z535 91),Z3858,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1305,Z6130,Z1305,Z1305⟩,⟨Z2059,(R (R Z7587 u64 64) u128 128),Z2059,Z2059⟩,Z2859⟩,⟨⟨Z739,(R (R Z4818 u14 14) u78 78),Z739,Z739⟩,⟨Z1471,(R (R Z6670 u64 64) u128 128),Z1471,Z1471⟩,(R Z2289 u106 106),(R u57 Z3011 57)⟩,⟨⟨(R u91 Z961 91),(R (R Z4899 u14 14) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R u96 Z1656 96) u128 128),Z7002,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2599,Z3357⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30086 ok30086)
