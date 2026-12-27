import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s38796 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293453) (lf 891797398681600022) (lf 155653)) (node (lf 3154485291) (lf 126450682544156) (lf 8191345279398627213400) (lf 3154485291)) (node (lf 14027399367) (lf 12482986042) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777095) (lf 1022418281489170468) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476787339) (lf 3162439) (lf 846764701211131936) (lf 11476787339)) (node (lf 97318524477583) (lf 1135024762163740700) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 8412643151291691417676) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 1044959920737026108) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 3408249) (lf 7010555469509138186272) (lf 12013756563)) (node (lf 12685058213) (lf 1144026463994478622) (lf 12685058213) (lf 12685058213)) (node (lf 48934106587207) (lf 1117019159478976602) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445818464107210014896) (lf 846761401736724492) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2617548835) (lf 963865986829303854) (lf 8191237171017337569328) (lf 2617548835)) (node (lf 103916332548268) (lf 837765194242801710) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364451407) (lf 1022418280549646358) (lf 69825364451407) (lf 69825364451407)) (node (lf 1153058410180968664) (lf 828747003361427470) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1335443) (lf 3211553) (lf 8117288050842128351254) (lf 1335443)) (node (lf 26941055131685) (lf 1035923578652311580) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 9372026955618059157562) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 1130506871703568422) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918828891648401546) (lf 3244369) (lf 846773497304154160) (lf 918828891648401546)) (node (lf 26941189365777) (lf 1117024657037197340) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843434513) (lf 8855464088253328293964) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676941) (lf 140754334285892) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410071) (lf 3441023) (lf 8117414157129253093408) (lf 3825410071)) (node (lf 66524279119913) (lf 138546787336222) (lf 66524279119913) (lf 66524279119913)) (node (lf 999917878962176150) (lf 9372081032898448162936) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2056437) (lf 8560009903114404757516) (lf 2056437) (lf 2056437))) (node (node (lf 99517145063587) (lf 16107233392) (lf 8191246182614638837816) (lf 99517145063587)) (node (lf 139650796044462) (lf 9371864819434403758126) (lf 139650796044462) (lf 139650796044462)) (node (lf 14967054545) (lf 124805576867876) (lf 14967054545) (lf 14967054545)) (node (lf 14020088513050675216444) (lf 7969714093854136991758) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 139271) (lf 3457325) (lf 8117396137233185439766) (lf 139271)) (node (lf 95119232770189) (lf 13690830876) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 136353267253326) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063176) (lf 1044959919931719728) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 927837190414786694) (lf 3539291) (lf 990895282450038844) (lf 927837190414786694)) (node (lf 1080961229026328744) (lf 95663551791134) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14027432137) (lf 9371909873022863589454) (lf 14027432137) (lf 14027432137)) (node (lf 16175194343) (lf 1022438076188426328) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403070090) (lf 117656804573212) (lf 8117504229121800667168) (lf 10403070090)) (node (lf 94905178124558541550665770) (lf 783720899202629676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384921) (lf 1022435872064864268) (lf 14564384921) (lf 14564384921)) (node (lf 8389566517) (lf 8117414146134136815628) (lf 8389566517) (lf 8389566517))) (node (node (lf 10847144907794660253702) (lf 1135019264605519879) (lf 1153049060572987452) (lf 10847144907794660253702)) (node (lf 13758963909) (lf 8486529190285791756334) (lf 13758963909) (lf 13758963909)) (node (lf 1153043565163249872) (lf 124809066528856) (lf 1153043565163249872) (lf 1153043565163249872)) (node (lf 141304358887647) (lf 1153022669206519822) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1384583) (lf 3359035) (lf 8117459187627968741398) (lf 1384583)) (node (lf 8707709974640019669132) (lf 1117004865827602460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 131956697071716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133264657432618) (lf 855787289937690684) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940559) (lf 3391851) (lf 999913476821074000) (lf 14026940559)) (node (lf 1466531) (lf 13690830878) (lf 1466531) (lf 1466531)) (node (lf 14832836819) (lf 1080981565830021206) (lf 14832836819) (lf 14832836819)) (node (lf 13577312605488510795824) (lf 5903597691702104670220) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 52229017165839) (lf 125353386082334) (lf 8191210142822503530532) (lf 52229017165839)) (node (lf 9224227823600260169882) (lf 139649520484396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696389844770185290) (lf 1022420479036063758) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 8523800663) (lf 693636815516778510) (lf 8523800663) (lf 8523800663))) (node (node (lf 7046766629) (lf 1035953267681312868) (lf 8191345268403510935620) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 113261777895476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280644) (lf 1022421579755667488) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249050865) (lf 1153030365788028942) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155659) (lf 3244303) (lf 999883789738688534) (lf 155659)) (node (lf 3154468875) (lf 139646432690204) (lf 1153049062854688862) (lf 3154468875)) (node (lf 14564270277) (lf 136351925076026) (lf 14564270277) (lf 14564270277)) (node (lf 1071984270166999238) (lf 1022425978070679588) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 936836693758705696) (lf 7453250302387237781643)) (node (lf 131403519221903) (lf 131948912263196) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 9298086866831360507980) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584194605) (lf 140750105829436) (lf 7584194605) (lf 7584194605))) (node (node (lf 1482905) (lf 3187075) (lf 8191147090228696973344) (lf 1482905)) (node (lf 12819308711) (lf 1117005965339246622) (lf 12819308711) (lf 12819308711)) (node (lf 52232641372183) (lf 9150621013826612281444) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818463007429755056) (lf 990876589812842508) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11476983971) (lf 12483354682) (lf 1153035865627951152) (lf 11476983971)) (node (lf 138551150149804) (lf 9371783754641110941742) (lf 138551150149804) (lf 138551150149804)) (node (lf 52232641437727) (lf 1022425977131155478) (lf 52232641437727) (lf 52232641437727)) (node (lf 1153058409375531192) (lf 891797398144729102) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 106501) (lf 3178789) (lf 7010501420816051503126) (lf 106501)) (node (lf 26941055082509) (lf 12080021532) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 13690945612) (lf 13893197963) (lf 13893197963)) (node (lf 136904835916005) (lf 1022435873809694758) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 25840603766799) (lf 3473751) (lf 999895884635029552) (lf 25840603766799)) (node (lf 11215841098488869093392) (lf 1144050653250650140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396576851988690042896) (lf 9150621000632472748108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906480301) (lf 1022439174492110918) (lf 15906480301) (lf 15906480301))) (node (node (lf 5973155865) (lf 113258757996549) (lf 7674701306558673305632) (lf 5973155865)) (node (lf 1405189058262794264) (lf 1117018059967332382) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1777753) (lf 124804905664524) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 8191093036038052151308) (lf 2056419) (lf 2056419))) (node (node (lf 99517413531813) (lf 16912539772) (lf 8191327247407931654200) (lf 99517413531813)) (node (lf 13624729795) (lf 9298086850338686091310) (lf 13624729795) (lf 13624729795)) (node (lf 14966988961) (lf 124806919045176) (lf 14966988961) (lf 14966988961)) (node (lf 141304224653501) (lf 1153009475066789902) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 139269) (lf 3211569) (lf 7969840199041750106134) (lf 139269)) (node (lf 130304007577765) (lf 15301640220) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301381) (lf 125358687682646) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579047833768) (lf 1022420481854636088) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2214731791) (lf 3391845) (lf 936853186433122366) (lf 2214731791)) (node (lf 1080961228892078224) (lf 1144009971319816222) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16174948553) (lf 1117005965339344974) (lf 16174948553) (lf 16174948553)) (node (lf 17114718439) (lf 1044959922616074328) (lf 17114718439) (lf 17114718439))) (node (node (lf 102264984453258) (lf 126452897726492) (lf 8560262115688654241824) (lf 102264984453258)) (node (lf 11585104751532957909034) (lf 9371729710346070769708) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136903762043033) (lf 140752723214348) (lf 136903762043033) (lf 136903762043033)) (node (lf 2040053) (lf 8117423153333391573004) (lf 2040053) (lf 2040053))) (node (node (lf 15503532199) (lf 117656804606038) (lf 8191327250706466537534) (lf 15503532199)) (node (lf 56630687883331) (lf 9371972905825460846638) (lf 56630687883331) (lf 56630687883331)) (node (lf 1153043564894748832) (lf 122056126259294) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 1153061709118554334) (lf 8117414147233648443406) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1646737) (lf 3506491) (lf 1153035863883120662) (lf 1646737)) (node (lf 26941189349391) (lf 113255738097692) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523106831) (lf 131956831289446) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941707) (lf 1022425979681292348) (lf 1941707) (lf 1941707))) (node (node (lf 11879587985) (lf 3285391) (lf 1044953871141371992) (lf 11879587985)) (node (lf 1482805) (lf 15301640222) (lf 1482805) (lf 1482805)) (node (lf 1728709) (lf 8486529212276024311894) (lf 1728709) (lf 1728709)) (node (lf 132507191877809) (lf 7674485122781442850828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52231030431767) (lf 139646432690181) (lf 8560081975002093977638) (lf 52231030431767)) (node (lf 68723570860085) (lf 7896134299634698403884) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605901) (lf 1022431474152505358) (lf 68725718605901) (lf 68725718605901)) (node (lf 66527500640313) (lf 6789077437138304417806) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11342766245) (lf 1117018059967332359) (lf 8560226107782356140102) (lf 11342766245)) (node (lf 1646665) (lf 131953475846196) (lf 1646665) (lf 1646665)) (node (lf 130307766132901) (lf 1022431475360464928) (lf 130307766132901) (lf 130307766132901)) (node (lf 3416479) (lf 1153040261392826382) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 3227927) (lf 6493974572352735019030) (lf 548883)) (node (lf 11611234443) (lf 1035922479140667420) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 8412634134196832010298) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243941) (lf 1022439172210409508) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000833945388945089052676) (lf 3490125) (lf 1044923084815794208) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 1035953265466703900) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 9298122895628379537484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501005) (lf 140754334236734) (lf 8389501005) (lf 8389501005))) (node (node (lf 84023517438318590189256710) (lf 3416479) (lf 7305739403486046912544) (lf 84023517438318590189256710)) (node (lf 12013854871) (lf 1026938369496236062) (lf 12013854871) (lf 12013854871)) (node (lf 122610110881991) (lf 9298276031209849946212) (lf 122610110881991) (lf 122610110881991)) (node (lf 958515) (lf 6051252709085342334988) (lf 958515) (lf 958515))) (node (node (lf 29140078338083) (lf 14362402902) (lf 1153043562209460272) (lf 29140078338083)) (node (lf 69823216705567) (lf 11677679662) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114587351) (lf 1130524462816133142) (lf 17114587351) (lf 17114587351)) (node (lf 1007707) (lf 1044919785475604494) (lf 1007707) (lf 1007707)))) (node (node (node (lf 122887) (lf 3326245) (lf 7010555464011580047382) (lf 122887)) (node (lf 90673421238059478307651620) (lf 918836583665713180) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140421) (lf 136353133035596) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835915945) (lf 140754334040102) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81605370723237347941498886) (lf 3277145) (lf 972878684917268536) (lf 81605370723237347941498886)) (node (lf 97318524526761) (lf 963864884028997662) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448525) (lf 9372062994310682837068) (lf 14027448525) (lf 14027448525)) (node (lf 7584211023) (lf 140754334302278) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877015) (lf 95666571690012) (lf 1153025968949411872) (lf 14563877015)) (node (lf 16711622837) (lf 1144040757645852702) (lf 16711622837) (lf 16711622837)) (node (lf 1549287205854838808) (lf 1022408384273760268) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1859763) (lf 7674638245168773726220) (lf 1859763) (lf 1859763))) (node (node (lf 1026915284316102818) (lf 927853682484691020) (lf 1153030368875036732) (lf 1026915284316102818)) (node (lf 55530505150531) (lf 9150548926545760272430) (lf 55530505150531) (lf 55530505150531)) (node (lf 14832836769) (lf 138001327013948) (lf 14832836769) (lf 14832836769)) (node (lf 9445872513900345000124) (lf 7010555459613533536270) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 335889) (lf 3424565) (lf 7674701301061115166742) (lf 335889)) (node (lf 103915460010125) (lf 16912449564) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 139652339056726) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007725) (lf 1022431476971077688) (lf 1007725) (lf 1007725))) (node (node (lf 3288473613) (lf 3539301) (lf 140750240301118) (lf 3288473613)) (node (lf 3557187603) (lf 1116991671687872542) (lf 3557187603) (lf 3557187603)) (node (lf 6107619411) (lf 8855464089352839921742) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 1044959922884509788) (lf 17114718383) (lf 17114718383))) (node (node (lf 51131384569869) (lf 95666571690014) (lf 8560289137286418513952) (lf 51131384569869)) (node (lf 103916399648923) (lf 102266124582956) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885001) (lf 137999045214222) (lf 16711885001) (lf 16711885001)) (node (lf 16980549813) (lf 8117504218126684389388) (lf 16980549813) (lf 16980549813))) (node (node (lf 8486285992611741450374) (lf 1117010364392734806) (lf 1153043563148984382) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 9371981913024715604014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811075) (lf 17181728922) (lf 811075) (lf 811075)) (node (lf 1148555359906676926) (lf 7305766415188206534670) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 900812294652559494) (lf 3350935) (lf 1153042460952985622) (lf 900812294652559494)) (node (lf 61027123601455) (lf 1117005965339246620) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929465358) (lf 136355548954736) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958091) (lf 972880880249536572) (lf 1958091) (lf 1958091))) (node (node (lf 1204243) (lf 3457393) (lf 140752253567068) (lf 1204243)) (node (lf 11363716799950966136868) (lf 16912449566) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443449541) (lf 9298194958719975735382) (lf 16443449541) (lf 16443449541)) (node (lf 141303419347153) (lf 6936651388628737638412) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10551960982613777367054) (lf 963864884028997637) (lf 1153025969352065062) (lf 10551960982613777367054)) (node (lf 33538661785629) (lf 9372062976718496792620) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810637) (lf 1044959917650018318) (lf 1810637) (lf 1810637)) (node (lf 141303956283625) (lf 7674521152677973508110) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11879653541) (lf 95660598870044) (lf 8560262136579375169606) (lf 11879653541)) (node (lf 7047028807) (lf 8486430114392524308532) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041039229092) (lf 1130524463487221792) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211529) (lf 1153043559927758862) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 7231844335302459260950) (lf 1335431)) (node (lf 12550758563) (lf 11677319196) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 8855364999165921312826) (lf 6107537483) (lf 6107537483)) (node (lf 66527500754985) (lf 1022413883576811558) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552835723) (lf 3457359) (lf 999889287565262884) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 1144039658134208540) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 1117004865827717196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517101) (lf 1022438074846249028) (lf 16980517101) (lf 16980517101))) (node (node (lf 14429642899) (lf 3539325) (lf 8191183119025716002848) (lf 14429642899)) (node (lf 101167016493206) (lf 1144031961552699422) (lf 101167016493206) (lf 101167016493206)) (node (lf 122609976631447) (lf 9298276032309361573990) (lf 122609976631447) (lf 122609976631447)) (node (lf 811091) (lf 7674566187574735667212) (lf 811091) (lf 811091))) (node (node (lf 88253503491431971867082756) (lf 15435874311) (lf 8117450199120411656248) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 136351119769646) (lf 12819325103) (lf 12819325103)) (node (lf 14967087321) (lf 140752723296278) (lf 14967087321) (lf 14967087321)) (node (lf 2056379) (lf 6936696425724523053070) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1171591) (lf 3260711) (lf 6936804516513626652694) (lf 1171591)) (node (lf 97318390292645) (lf 1080966172666970140) (lf 97318390292645) (lf 97318390292645)) (node (lf 59929625468941) (lf 13825163342) (lf 59929625468941) (lf 59929625468941)) (node (lf 136904835899593) (lf 1022431476434206768) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113811198697611) (lf 3391835) (lf 855787293628678204) (lf 113811198697611)) (node (lf 132503030849681) (lf 1144008871808172062) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595529) (lf 8486466157483194499150) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449927727) (lf 1022439175163199568) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416458905) (lf 112159246352412) (lf 8117459193125526880288) (lf 12416458905)) (node (lf 136901614280857) (lf 1144050653250650142) (lf 136901614280857) (lf 136901614280857)) (node (lf 1549304248486395928) (lf 1022420478901846028) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 8389599349) (lf 8117396131735627300876) (lf 8389599349) (lf 8389599349))) (node (node (lf 1368103) (lf 1035940073541779532) (lf 8191345264005464424508) (lf 1368103)) (node (lf 11953940559313576148996) (lf 1080959575597465646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17248755921) (lf 138001863884868) (lf 17248755921) (lf 17248755921)) (node (lf 14093884496544902529086) (lf 6936804512115580141582) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598057) (lf 3227961) (lf 8560145016600784257046) (lf 598057)) (node (lf 6936768500368374268044) (lf 112156226453532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 16643981402) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909355) (lf 1130525564609478712) (lf 909355) (lf 909355))) (node (node (lf 5436219409) (lf 3457383) (lf 990900780008177734) (lf 5436219409)) (node (lf 12550840499) (lf 963872580610506782) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 9371981930616901648462) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 140754334498910) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18144022421519) (lf 1105950) (lf 1153018272636338212) (lf 18144022421519)) (node (lf 9224227824150620029098) (lf 125355869110316) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52233044189259) (lf 1022408384407977998) (lf 52233044189259) (lf 52233044189259)) (node (lf 8523817079) (lf 8560280119092047478796) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825541159) (lf 125353386082394) (lf 8191291225207982391364) (lf 3825541159)) (node (lf 127007486173379) (lf 9372062977818008420398) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859779) (lf 1022413883174158368) (lf 1859779) (lf 1859779)) (node (lf 17249067257) (lf 8560145012202737745934) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 10403029131) (lf 3227973) (lf 738678310154043424) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 1026938369496236060) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945543) (lf 139654620758136) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056395) (lf 999902478013808700) (lf 2056395) (lf 2056395))) (node (node (lf 1728659) (lf 3424627) (lf 8560027928508030550048) (lf 1728659)) (node (lf 12148170917) (lf 112156226453534) (lf 12148170917) (lf 12148170917)) (node (lf 2007261) (lf 9372081014206750490710) (lf 2007261) (lf 2007261)) (node (lf 141303419314353) (lf 720660612170121228) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10625473221738958618640) (lf 1144008871808172039) (lf 8191201142220318539824) (lf 10625473221738958618640)) (node (lf 103916399665325) (lf 9297969756748374245422) (lf 103916399665325) (lf 103916399665325)) (node (lf 1826911) (lf 137999045279766) (lf 1826911) (lf 1826911)) (node (lf 141303956185305) (lf 8559964868217642598414) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15637815465) (lf 113254932398108) (lf 8560262142076933308496) (lf 15637815465)) (node (lf 5973352521) (lf 9372080995515052818484) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 140752723378208) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326217) (lf 828747003898298390) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548869) (lf 3326221) (lf 936833394955386902) (lf 548869)) (node (lf 3959791659) (lf 131948911771676) (lf 1153043564893814872) (lf 3959791659)) (node (lf 14564270279) (lf 125356808634426) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777063) (lf 846766896543399972) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624270987) (lf 3227975) (lf 855771900465889312) (lf 13624270987)) (node (lf 131403519221927) (lf 1144031961552699420) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439695047) (lf 8486430127586663841868) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194661) (lf 1130531062436134972) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 3424633) (lf 7674638256163890004000) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 963883575726948382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 1135043453861691482) (lf 52232775721031) (lf 52232775721031)) (node (lf 8892402629997261095088) (lf 855768600991481868) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2886000675) (lf 95666572050478) (lf 1153029268558086192) (lf 2886000675)) (node (lf 1135011022429913260) (lf 8412553062806469427246) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 52232909873183) (lf 846759199962005526) (lf 52232909873183) (lf 52232909873183)) (node (lf 1153058410180968632) (lf 846761401870942222) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1597587) (lf 3244321) (lf 8191075027137100775446) (lf 1597587)) (node (lf 26941055131661) (lf 1080959575597105180) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 9298276008120105762874) (lf 13758980291) (lf 13758980291)) (node (lf 108807751456828358694338600) (lf 1022424878693253158) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112161729912970) (lf 3260753) (lf 855780696558911536) (lf 112161729912970)) (node (lf 62125695688749) (lf 1135039055815114780) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418185) (lf 9150611993433217990732) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906676909) (lf 1022431477910601798) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893719) (lf 3473791) (lf 8191201133424225517600) (lf 5972893719)) (node (lf 66524279119897) (lf 139646433181726) (lf 66524279119897) (lf 66524279119897)) (node (lf 972895731106496662) (lf 138001326563388) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2007267) (lf 1153009474932572172) (lf 2007267) (lf 2007267))) (node (node (lf 99517413499043) (lf 16643981317) (lf 8117504242315940200504) (lf 99517413499043)) (node (lf 4765294659) (lf 927837186790375470) (lf 4765294659) (lf 4765294659)) (node (lf 17248805081) (lf 124805711085606) (lf 17248805081) (lf 17248805081)) (node (lf 14020088513050138345532) (lf 8117288046444081840142) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 204807) (lf 3522861) (lf 8191183113528157863958) (lf 204807)) (node (lf 103915460059277) (lf 13825064988) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 138552290541646) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 140752723509296) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 927837190347636870) (lf 3318163) (lf 999902481704796220) (lf 927837190347636870)) (node (lf 8855234388183685070992) (lf 1026916379263352862) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 1026933971449757774) (lf 16174948557) (lf 16174948557)) (node (lf 17114734831) (lf 1130524467245318232) (lf 17114734831) (lf 17114734831))) (node (node (lf 12483518610) (lf 125351036682247) (lf 8560226086891635212320) (lf 12483518610)) (node (lf 11585104751533025091634) (lf 8855220876281263800364) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885015) (lf 1022438071088152588) (lf 16711885015) (lf 16711885015)) (node (lf 7852564533) (lf 8191201122429109239820) (lf 7852564533) (lf 7852564533))) (node (node (lf 10847144907794593103878) (lf 963883579015348302) (lf 1153030369009254462) (lf 10847144907794593103878)) (node (lf 15369609413) (lf 8855464071760653877294) (lf 15369609413) (lf 15369609413)) (node (lf 999920078052524192) (lf 138003206062168) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 141304358887615) (lf 7010609502809062080526) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1646727) (lf 3391803) (lf 8191246163922941165590) (lf 1646727)) (node (lf 8707709976289488437388) (lf 1135019264605519900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 136354743648356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 882808887701962812) (lf 1958125) (lf 1958125))) (node (node (lf 10805715085) (lf 3457387) (lf 140751448260688) (lf 10805715085)) (node (lf 1466515) (lf 13825064990) (lf 1466515) (lf 1466515)) (node (lf 14564352197) (lf 1117010363385856086) (lf 14564352197) (lf 14564352197)) (node (lf 141303419363561) (lf 6493893502061884063756) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 52231030448159) (lf 126452897726494) (lf 1153043561404153892) (lf 52231030448159)) (node (lf 1548349) (lf 8855355984270085161004) (lf 1548349) (lf 1548349)) (node (lf 12765696388745191374922) (lf 1022421578547707918) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 7986798679) (lf 5903633721598635327502) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825606697) (lf 1080989262411497479) (lf 1153042464039993412) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 117659824472116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 1022424878290599968) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249018097) (lf 8117504219226196017166) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 286731) (lf 3293455) (lf 1044919786012475414) (lf 286731)) (node (lf 11745468587) (lf 783720896249823260) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 138550948364346) (lf 15638012101) (lf 15638012101)) (node (lf 1071984270166999206) (lf 1022431475628900388) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1155085) (lf 3375437) (lf 972865490777735200) (lf 1155085)) (node (lf 96218744414351) (lf 136347495645212) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439662223) (lf 9371873843126332932172) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501029) (lf 140754334220348) (lf 8389501029) (lf 8389501029))) (node (node (lf 12080840850) (lf 3219847) (lf 1153018272367902752) (lf 12080840850)) (node (lf 12819308695) (lf 1135020364117164062) (lf 12819308695) (lf 12819308695)) (node (lf 103367511432038389123694614) (lf 9298194966416557129828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974965) (lf 999883789067599884) (lf 974965) (lf 974965))) (node (node (lf 12013854883) (lf 13690830853) (lf 1153040263674527792) (lf 12013854883)) (node (lf 1564735) (lf 112161863598126) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 1022431474689376278) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056315) (lf 936833394418515982) (lf 2056315) (lf 2056315)))) (node (node (node (lf 303109) (lf 3195173) (lf 8191093041535610290198) (lf 303109)) (node (lf 33538393350157) (lf 918833285130780700) (lf 33538393350157) (lf 33538393350157)) (node (lf 927853687049044106) (lf 125358016593996) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905372803303) (lf 1022438072832983078) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 43433863667727) (lf 3178841) (lf 140749300777008) (lf 43433863667727)) (node (lf 11216124826914795126824) (lf 1144052852273938460) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12396716465226540220432) (lf 9298194953222417596492) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1957999) (lf 1130525565549002822) (lf 1957999) (lf 1957999))) (node (node (lf 1253527) (lf 125353386082309) (lf 8117423164328507850784) (lf 1253527)) (node (lf 11511308765289616048152) (lf 1080990361923141662) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882121) (lf 137999045197836) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056403) (lf 1153011673955860492) (lf 2056403) (lf 2056403))) (node (node (lf 125905692598437) (lf 17046683653) (lf 1153043562746331192) (lf 125905692598437)) (node (lf 14161600707) (lf 9371873826633658515502) (lf 14161600707) (lf 14161600707)) (node (lf 17248805025) (lf 138001058578488) (lf 17248805025) (lf 17248805025)) (node (lf 141304224522429) (lf 1153011674090078222) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 335877) (lf 3244337) (lf 8117414151631694954518) (lf 335877)) (node (lf 103915728511117) (lf 15435874332) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 131955757547606) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052578913616040) (lf 1022421581366280248) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3288473615) (lf 3424613) (lf 990896381961666622) (lf 3288473615)) (node (lf 1466419) (lf 12080021534) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 1135020364117262414) (lf 16174948497) (lf 16174948497)) (node (lf 16040911055) (lf 140752723837016) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537319477261) (lf 131948911755271) (lf 8191345248612301635616) (lf 33537319477261)) (node (lf 105016045559987) (lf 98967589650476) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777865) (lf 140754333827084) (lf 1777865) (lf 1777865)) (node (lf 16712114357) (lf 8191210129628363997196) (lf 16712114357) (lf 16712114357))) (node (node (lf 11745419427) (lf 1026938371845161046) (lf 1153040264614051902) (lf 11745419427)) (node (lf 56630687948871) (lf 8855473078959908634670) (lf 56630687948871) (lf 56630687948871)) (node (lf 1153042465383121056) (lf 124809469182046) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 1153061709118554302) (lf 8191201123528620867598) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1384601) (lf 3522875) (lf 8117540252421261557782) (lf 1384601)) (node (lf 34637904994343) (lf 1026933971449659420) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784527) (lf 136354877866086) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941675) (lf 1130512370738184252) (lf 1941675) (lf 1941675))) (node (node (lf 14027071633) (lf 3375473) (lf 140751985131608) (lf 14027071633)) (node (lf 31339638579237) (lf 15435874334) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832836805) (lf 9371972927815693402198) (lf 14832836805) (lf 14832836805)) (node (lf 141303419347177) (lf 8117206980551277395980) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 52231030431759) (lf 139647037456414) (lf 1153018272770555942) (lf 52231030431759)) (node (lf 33539064438813) (lf 9298122878036193493036) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398229021) (lf 1022435872199081998) (lf 51133398229021) (lf 51133398229021)) (node (lf 13872496543863466164312) (lf 6936651389728249266190) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11879653543) (lf 1080990363466727526) (lf 1153035867104346182) (lf 11879653543)) (node (lf 4899528773) (lf 136351522422836) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644005) (lf 1130517866417356832) (lf 134705812644005) (lf 134705812644005)) (node (lf 3514795) (lf 8191345238716696985614) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 6789122477532624715798) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 1080958476085461020) (lf 11745452195) (lf 11745452195)) (node (lf 8560262142083443769540) (lf 8855355991966666555450) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500755045) (lf 1130525563267301412) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 3359055) (lf 140748227035168) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 1080989262411497500) (lf 131404458745999) (lf 131404458745999)) (node (lf 8191291231262545068174) (lf 9371909871923351961676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389500973) (lf 1022425980218163268) (lf 8389500973) (lf 8389500973))) (node (node (lf 10256777027746147745798) (lf 3441021) (lf 7674674284960909033504) (lf 10256777027746147745798)) (node (lf 12819161239) (lf 1080981565829988382) (lf 12819161239) (lf 12819161239)) (node (lf 122610110881943) (lf 9372063007504822370404) (lf 122610110881943) (lf 122610110881943)) (node (lf 974947) (lf 6493974566855176880140) (lf 974947) (lf 974947))) (node (node (lf 55528357437477) (lf 737285) (lf 1153024871048380472) (lf 55528357437477)) (node (lf 69823216607263) (lf 125356003328046) (lf 69823216607263) (lf 69823216607263)) (node (lf 17114587343) (lf 1022439171270885398) (lf 17114587343) (lf 17114587343)) (node (lf 1007675) (lf 140747824283662) (lf 1007675) (lf 1007675)))) (node (node (node (lf 188423) (lf 3162407) (lf 8117360108436166410262) (lf 188423)) (node (lf 90673421238059478307651596) (lf 927843783054671900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 138552156323916) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 1022418282294476848) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81605370723245044590043142) (lf 3293529) (lf 990893083426783288) (lf 81605370723245044590043142)) (node (lf 97318524526737) (lf 94564040146974) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178595533) (lf 9372081008709192351820) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584210991) (lf 1022435876628267088) (lf 7584210991) (lf 7584210991))) (node (node (lf 1319065) (lf 229381) (lf 7674728328156437577760) (lf 1319065)) (node (lf 16711622825) (lf 1135039055815114782) (lf 16711622825) (lf 16711622825)) (node (lf 1549304248486510616) (lf 1022413881831981068) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1728691) (lf 8117360102938608271372) (lf 1728691) (lf 1728691))) (node (node (lf 1026919682362613922) (lf 963882479503720524) (lf 8117504244514963456060) (lf 1026919682362613922)) (node (lf 55530505183301) (lf 9298122879135705120814) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248788689) (lf 124807321698366) (lf 17248788689) (lf 17248788689)) (node (lf 9335178535360133824700) (lf 7674638246268285353998) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 598033) (lf 3522869) (lf 7969849206241004863510) (lf 598033)) (node (lf 130304812884133) (lf 17046683676) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 15301640282) (lf 121509793800333) (lf 121509793800333)) (node (lf 893003) (lf 1022435875017654328) (lf 893003) (lf 893003))) (node (node (lf 5435957261) (lf 3359079) (lf 990899680496549956) (lf 5435957261)) (node (lf 3959840803) (lf 1144013269854748702) (lf 3959840803) (lf 3959840803)) (node (lf 6107586627) (lf 9150611994532729618510) (lf 6107586627) (lf 6107586627)) (node (lf 16040714415) (lf 140752723869788) (lf 16040714415) (lf 16040714415))) (node (node (lf 10478164998020239958028) (lf 102263641554974) (lf 1153043561135718432) (lf 10478164998020239958028)) (node (lf 103916399583387) (lf 112161729380396) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711884953) (lf 1022405085873045518) (lf 16711884953) (lf 16711884953)) (node (lf 2007269) (lf 8191291194421656813580) (lf 2007269) (lf 2007269))) (node (node (lf 1384489) (lf 1135024762163740677) (lf 1153049060707205182) (lf 1384489)) (node (lf 118211393167559) (lf 9298239972726016966702) (lf 118211393167559) (lf 118211393167559)) (node (lf 811043) (lf 17181925530) (lf 811043) (lf 811043)) (node (lf 141304359002361) (lf 7674701296663068655630) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1138699) (lf 3547567) (lf 8560289131788860375062) (lf 1138699)) (node (lf 34637770711055) (lf 1135020364117164060) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 138554572243056) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958059) (lf 1022435875286089788) (lf 1958059) (lf 1958059))) (node (node (lf 1237139) (lf 3482023) (lf 1044957169676255326) (lf 1237139)) (node (lf 101716973740197) (lf 17046683678) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777861) (lf 9298239994716249522262) (lf 1777861) (lf 1777861)) (node (lf 141303419347121) (lf 7010438364923710062604) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1318945) (lf 1026915279751708679) (lf 8117396151526836600880) (lf 1318945)) (node (lf 68723570810925) (lf 9372080991117006307372) (lf 68723570810925) (lf 68723570810925)) (node (lf 2072797) (lf 140752723230734) (lf 2072797) (lf 2072797)) (node (lf 141303956283577) (lf 7969669057857863204878) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12416524453) (lf 102258473943068) (lf 8191345269503022563398) (lf 12416524453)) (node (lf 5436416069) (lf 9298122882434240004148) (lf 5436416069) (lf 5436416069)) (node (lf 9003056068993060733092) (lf 1022439171941974048) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227913) (lf 1153049057485979662) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 7305631311597431685142) (lf 1204363)) (node (lf 12550758539) (lf 927837185984806940) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 8855401027962940342330) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642341) (lf 1022418281623388198) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552868493) (lf 3490127) (lf 990883187822133286) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 1080990361923141660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 1135019264605634636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177933) (lf 1022439174357893188) (lf 16175177933) (lf 16175177933))) (node (node (lf 963853893275631750) (lf 3359103) (lf 7010609512704666730528) (lf 963853893275631750)) (node (lf 104465954029718) (lf 125351037190174) (lf 104465954029718) (lf 104465954029718)) (node (lf 118211661586583) (lf 9372063008604333998182) (lf 118211661586583) (lf 118211661586583)) (node (lf 811059) (lf 7969714092754625363980) (lf 811059) (lf 811059))) (node (node (lf 88255274378863047984037892) (lf 15436144742) (lf 8191237175415384080440) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 138550143057966) (lf 17114325179) (lf 17114325179)) (node (lf 14967087313) (lf 140754333909014) (lf 14967087313) (lf 14967087313)) (node (lf 2072701) (lf 7010483402019495477262) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1237127) (lf 3309863) (lf 7010591492808599076886) (lf 1237127)) (node (lf 103915728511147) (lf 1116994970222805020) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947140) (lf 125358150811726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899561) (lf 1022435874480783408) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 783705509597364358) (lf 3440987) (lf 882808891392950332) (lf 783705509597364358)) (node (lf 132503030833321) (lf 837765192095219742) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948559) (lf 8855401038958056620110) (lf 16174948559) (lf 16174948559)) (node (lf 8523735119) (lf 1044959922079203408) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563942553) (lf 113254932381701) (lf 8560181050895361425440) (lf 14563942553)) (node (lf 1116994424494424216) (lf 1144052852273938462) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777879) (lf 1022424876948422668) (lf 1777879) (lf 1777879)) (node (lf 8121131109) (lf 8191183108030599725068) (lf 8121131109) (lf 8121131109))) (node (node (lf 10846892702916925472774) (lf 1080976068271767559) (lf 8560280145480326545468) (lf 10846892702916925472774)) (node (lf 11953940561512800755716) (lf 1116988373153300526) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 14564335777) (lf 124807858569286) (lf 14564335777) (lf 14564335777)) (node (lf 14093884496544902398014) (lf 7010591488410552565774) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 79791760605869320014184452) (lf 3277113) (lf 1153025968278323222) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 1026932871938015260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 16912449626) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811083) (lf 1044959920468590648) (lf 811083) (lf 811083))) (node (node (lf 9731956877) (lf 3211625) (lf 999907979262935110) (lf 9731956877)) (node (lf 12148170915) (lf 1080966172666970142) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 9298239990318203011150) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 140753059471464) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 34636831121431) (lf 113258757996574) (lf 8191201135623248773156) (lf 34636831121431)) (node (lf 9224227824150620029082) (lf 131952938975276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909905995) (lf 1022413881966198798) (lf 52232909905995) (lf 52232909905995)) (node (lf 8121147495) (lf 1153042460281896972) (lf 8121147495) (lf 8121147495))) (node (node (lf 7046766631) (lf 126452897726554) (lf 8560226106682844512324) (lf 7046766631)) (node (lf 127008023044291) (lf 9372080992216517935150) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 1022418281220735008) (lf 1859747) (lf 1859747)) (node (lf 17249067249) (lf 1153025967741452302) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 11476770955) (lf 3260741) (lf 747685509408800800) (lf 11476770955)) (node (lf 105015240155307) (lf 1035945568885194780) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967751) (lf 139654889193596) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056363) (lf 1022439173821022268) (lf 2056363) (lf 2056363))) (node (node (lf 10403111059) (lf 3473779) (lf 7969741125347505913888) (lf 10403111059)) (node (lf 12685090997) (lf 1080976068271767582) (lf 12685090997) (lf 12685090997)) (node (lf 2007237) (lf 1035953265466703962) (lf 2007237) (lf 2007237)) (node (lf 132506789224625) (lf 747682209934393356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1297054836638023696) (lf 11677319173) (lf 1153024870511509552) (lf 1297054836638023696)) (node (lf 139100906021045) (lf 9371756733043346669614) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909938767) (lf 1022405086409916438) (lf 52232909938767) (lf 52232909938767)) (node (lf 141303956185273) (lf 1153003977508569102) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15637881001) (lf 117653515780124) (lf 8191345275000580702288) (lf 15637881001)) (node (lf 7047094345) (lf 112162668904506) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798918) (lf 140754333990944) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178765) (lf 846761402407813142) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90119) (lf 3162383) (lf 972862191974416406) (lf 90119)) (node (lf 3020251147) (lf 136347495153692) (lf 8560289170271767347292) (lf 3020251147)) (node (lf 15638012103) (lf 126456320278586) (lf 15638012103) (lf 15638012103)) (node (lf 128108608413863) (lf 1022420480512458788) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476885643) (lf 3260743) (lf 882793498230161440) (lf 11476885643)) (node (lf 105015240155279) (lf 125351037190172) (lf 105015240155279) (lf 105015240155279)) (node (lf 113813078204559) (lf 8855365009061525962828) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389533805) (lf 140750105632828) (lf 8389533805) (lf 8389533805))) (node (node (lf 1253523) (lf 3449251) (lf 7969786161343779700768) (lf 1253523)) (node (lf 12819308723) (lf 113255738097694) (lf 12819308723) (lf 12819308723)) (node (lf 52232775720983) (lf 1144050653250650202) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818464107209818288) (lf 936833394284298252) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11208532131) (lf 12080701492) (lf 1153030368069730352) (lf 11208532131)) (node (lf 138551150198964) (lf 8855274920576303972398) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451359) (lf 1022420479572934678) (lf 69825364451359) (lf 69825364451359)) (node (lf 1153058410180837560) (lf 855768601125699598) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 1597603) (lf 3277089) (lf 8560009908611962896406) (lf 1597603)) (node (lf 33538124898341) (lf 1135002771930857500) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 113263388508236) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 1022425978204897318) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 112161729937549) (lf 3342673) (lf 972874286870757424) (lf 112161729937549)) (node (lf 62125695672361) (lf 1144046255204073500) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418129) (lf 9298185946023162839116) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484301) (lf 1022435875957178438) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825475609) (lf 3506559) (lf 8560136014899087638560) (lf 3825475609)) (node (lf 1405154423310975000) (lf 1035953265466703902) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 999917878962077846) (lf 1022395190134030348) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2007251) (lf 6936714439023520940044) (lf 2007251) (lf 2007251))) (node (node (lf 125905692565667) (lf 16643981319) (lf 8191291218610912624696) (lf 125905692565667)) (node (lf 13356277955) (lf 8486430111093989425198) (lf 13356277955) (lf 13356277955)) (node (lf 14967054497) (lf 137999850618918) (lf 14967054497) (lf 14967054497)) (node (lf 114852565098911132447113276) (lf 8191075022739054264334) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 335879) (lf 3359023) (lf 7010609507207108591638) (lf 335879)) (node (lf 103915728511141) (lf 14362001436) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 139651802185806) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 140754334122032) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1187857) (lf 3514795) (lf 1044938477978583100) (lf 1187857)) (node (lf 1080961229026328720) (lf 1080959575597105182) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027432081) (lf 1035941170838716494) (lf 14027432081) (lf 14027432081)) (node (lf 16175194319) (lf 1022439175700070488) (lf 16175194319) (lf 16175194319))) (node (node (lf 12483518602) (lf 125353386082332) (lf 8117540257918819696672) (lf 12483518602)) (node (lf 11585104751533025091626) (lf 9150368781461153497132) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564384921) (lf 1022439170599796748) (lf 14564384921) (lf 14564384921)) (node (lf 16980582645) (lf 8560136003903971360780) (lf 16980582645) (lf 16980582645))) (node (node (lf 11342766243) (lf 113258758094926) (lf 8191291221909447508030) (lf 11342766243)) (node (lf 1026932878649893058) (lf 9150611976940543574062) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1153043565163249824) (lf 124809334964316) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 141304358756543) (lf 7674692289463813898254) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1253521) (lf 3440955) (lf 8117504223624242528278) (lf 1253521)) (node (lf 1433647) (lf 1144026463994478620) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 138553766936676) (lf 1695823) (lf 1695823)) (node (lf 1941731) (lf 1022424880169648188) (lf 1941731) (lf 1941731))) (node (node (lf 11879456909) (lf 3506539) (lf 990910675612827736) (lf 11879456909)) (node (lf 12550824099) (lf 14362001438) (lf 12550824099) (lf 12550824099)) (node (lf 1777875) (lf 1135024762163773526) (lf 1777875) (lf 1777875)) (node (lf 141303419363537) (lf 6936615359831718608908) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 34636696838159) (lf 136348502523934) (lf 6789194543922755797030) (lf 34636696838159)) (node (lf 33539064504365) (lf 9150503889449974857772) (lf 33539064504365) (lf 33539064504365)) (node (lf 12765696389844703002698) (lf 1022424877082640398) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2039929) (lf 6124994650483552600078) (lf 2039929) (lf 2039929))) (node (node (lf 7046832169) (lf 1080989263955099748) (lf 7969930297422576746566) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 12080332852) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076771388835266596) (lf 1022425977802244128) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 1157564759124410608) (lf 1153035863346249742) (lf 1157564759124410608) (lf 1157564759124410608))))) (node (node (node (node (lf 548875) (lf 3326223) (lf 140747824349206) (lf 548875)) (node (lf 11611234467) (lf 11543085084) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 139650460008506) (lf 14564335817) (lf 14564335817)) (node (lf 1071983720075411622) (lf 1022435873675477028) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 42334217805837) (lf 3391821) (lf 990879889287249952) (lf 42334217805837)) (node (lf 105015105904783) (lf 138546787336220) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 8486466156383682871372) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315693645) (lf 1022435875420307518) (lf 7315693645) (lf 7315693645))) (node (node (lf 1237015) (lf 3375485) (lf 6936804522011184791584) (lf 1237015)) (node (lf 12416508055) (lf 1144027563506122782) (lf 12416508055) (lf 12416508055)) (node (lf 119311441748167) (lf 9371981942711529554020) (lf 119311441748167) (lf 119311441748167)) (node (lf 958563) (lf 1044919785341386764) (lf 958563) (lf 958563))) (node (node (lf 8338730055520019054755) (lf 13690830855) (lf 8191345257408394657840) (lf 8338730055520019054755)) (node (lf 34638576082975) (lf 113261375242286) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825364353055) (lf 1022435872735952918) (lf 69825364353055) (lf 69825364353055)) (node (lf 1024123) (lf 990876589947060238) (lf 1024123) (lf 1024123)))) (node (node (node (lf 565253) (lf 3227941) (lf 8117315072439892623382) (lf 565253)) (node (lf 33538124849165) (lf 1144013269854748700) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 126457528238156) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 1044959919260631078) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81604190059559036492267526) (lf 3211609) (lf 855785094605422648) (lf 81604190059559036492267526)) (node (lf 11216124826914795094032) (lf 783720896249823262) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716465226540187664) (lf 9372026965513663807564) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584211047) (lf 1044959921408114758) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780631) (lf 126452897726469) (lf 8191210140623480274976) (lf 10805780631)) (node (lf 12416622761) (lf 1117019159478976542) (lf 12416622761) (lf 12416622761)) (node (lf 66526426882073) (lf 1022405085738827788) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056371) (lf 6789194529629104635916) (lf 2056371) (lf 2056371))) (node (node (lf 125906229502117) (lf 17046683655) (lf 7674728343549600366652) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 963865983809404974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832836817) (lf 103364428587068) (lf 14832836817) (lf 14832836817)) (node (lf 9445872513900345131228) (lf 7969741115451901263886) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 598021) (lf 3260721) (lf 8191201127926667378710) (lf 598021)) (node (lf 130304812916909) (lf 16107044892) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724033677) (lf 136353804124246) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 1022424879901212728) (lf 909421) (lf 909421))) (node (node (lf 5435957263) (lf 3457381) (lf 999903581216423998) (lf 5435957263)) (node (lf 3959857203) (lf 98962086723614) (lf 3959857203) (lf 3959857203)) (node (lf 8855378520966094717072) (lf 1144027563506221134) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040911023) (lf 140754334449752) (lf 16040911023) (lf 16040911023))) (node (node (lf 51129505521677) (lf 136347495137287) (lf 8560280130087163756576) (lf 51129505521677)) (node (lf 105016045559979) (lf 7896017206044386557996) (lf 105016045559979) (lf 105016045559979)) (node (lf 2040025) (lf 1022399588314824718) (lf 2040025) (lf 2040025)) (node (lf 16980549861) (lf 8191237151226128269324) (lf 16980549861) (lf 16980549861))) (node (node (lf 15503515811) (lf 1035945571099918422) (lf 1153042463637340222) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 9150620984139798331438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827491) (lf 138003608715358) (lf 827491) (lf 827491)) (node (lf 1153061709118423230) (lf 1153024868229808142) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1646745) (lf 3162431) (lf 8191327228716233981974) (lf 1646745)) (node (lf 26941189316623) (lf 1035941170838618140) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 138553901154406) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958115) (lf 936852083230507068) (lf 1958115) (lf 1958115))) (node (node (lf 14027202705) (lf 3408241) (lf 999920073890840668) (lf 14027202705)) (node (lf 33538661834789) (lf 16107044894) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443482329) (lf 8855473100950141190230) (lf 16443482329) (lf 16443482329)) (node (lf 132507057856721) (lf 693636815382560780) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960982613844549654) (lf 11543830572) (lf 8560118003799113007142) (lf 10551960982613844549654)) (node (lf 68723570860077) (lf 1135001672419590188) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605853) (lf 1022438071222370318) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872496543863466164280) (lf 7010438366023221690382) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416524455) (lf 1117019159478976517) (lf 8117540278809540624454) (lf 12416524455)) (node (lf 5436416071) (lf 138550545711156) (lf 5436416071) (lf 5436416071)) (node (lf 128108474179749) (lf 1022435873407041568) (lf 128108474179749) (lf 128108474179749)) (node (lf 3383707) (lf 1153042460416114702) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3293463) (lf 6936696430122569564182) (lf 1138823)) (node (lf 12550791339) (lf 1116987273641295900) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 9150503897146556252218) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 1044959919126413348) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017453136398098436) (lf 3408207) (lf 972867689800990756) (lf 81000834017453136398098436)) (node (lf 8781505959783715651750) (lf 1117018059967332380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 1026932871938129996) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315497005) (lf 1022431477776384068) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256777031044749778950) (lf 3473789) (lf 7969822190140798730272) (lf 10256777031044749778950)) (node (lf 104465954128038) (lf 1117010363385823262) (lf 104465954128038) (lf 104465954128038)) (node (lf 119311441649815) (lf 9372081021903331885156) (lf 119311441649815) (lf 119311441649815)) (node (lf 974931) (lf 7010483400919983849484) (lf 974931) (lf 974931))) (node (node (lf 55528894308389) (lf 737287) (lf 8191210153817619808312) (lf 55528894308389)) (node (lf 1432179320012783646) (lf 126455514972206) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 140202699579599) (lf 1130525562327777302) (lf 140202699579599) (lf 140202699579599)) (node (lf 2072827) (lf 6493974567954688507918) (lf 2072827) (lf 2072827)))) (node (node (node (lf 319495) (lf 3211559) (lf 8191147084731138834454) (lf 319495)) (node (lf 90673421238057828838834188) (lf 102260621656092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140365) (lf 139651667968076) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789388489) (lf 846773493613166640) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96216999387275) (lf 3342681) (lf 999900282681540664) (lf 96216999387275)) (node (lf 132503030849709) (lf 1080958476085461022) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858316945) (lf 963883575995449422) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523735143) (lf 1022438075651555408) (lf 8523735143) (lf 8523735143))) (node (node (lf 1515673) (lf 229383) (lf 7969876233336327274528) (lf 1515673)) (node (lf 16711622809) (lf 1144046255204073502) (lf 16711622809) (lf 16711622809)) (node (lf 12691900403601495359512) (lf 1022418279878557708) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1126034062429536434) (lf 8191147079233580695564) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1026919682631049378) (lf 1026932871938015239) (lf 1153035866433257532) (lf 1026919682631049378)) (node (lf 11953832472922519257092) (lf 9371909855430677545006) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14832771233) (lf 138001461231678) (lf 14832771233) (lf 14832771233)) (node (lf 2089087) (lf 8191147080333092323342) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335897) (lf 3178809) (lf 8117423158830949711894) (lf 335897)) (node (lf 130303739076749) (lf 927853678659469340) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 15435874394) (lf 130305886822541) (lf 130305886822541)) (node (lf 892971) (lf 1022438074040942648) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 3408231) (lf 999906879751307332) (lf 3288604689)) (node (lf 3959840787) (lf 12482723870) (lf 3959840787) (lf 3959840787)) (node (lf 6107586579) (lf 9371972923417646891086) (lf 6107586579) (lf 6107586579)) (node (lf 1974385) (lf 1044959923018727518) (lf 1974385) (lf 1974385))) (node (node (lf 1279072875734867980) (lf 245765) (lf 8191147092427720228900) (lf 1279072875734867980)) (node (lf 105015911276699) (lf 117659287601196) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885001) (lf 1130491476929937422) (lf 16711885001) (lf 16711885001)) (node (lf 16443547829) (lf 1153035863212032012) (lf 16443547829) (lf 16443547829))) (node (node (lf 2751782949) (lf 1135024762902249558) (lf 7674737355146901635140) (lf 2751782949)) (node (lf 127007486189767) (lf 9372026949020989390894) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876195) (lf 1022407286104293408) (lf 1876195) (lf 1876195)) (node (lf 17249067261) (lf 8117423154432903200782) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1006739467) (lf 3178821) (lf 1153043560464629782) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1144027563506122780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300615) (lf 139654083887216) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859787) (lf 990895278759051324) (lf 1859787) (lf 1859787))) (node (node (lf 1269907) (lf 3506545) (lf 140752387784798) (lf 1269907)) (node (lf 12416622771) (lf 927853678659469342) (lf 12416622771) (lf 12416622771)) (node (lf 2007257) (lf 9298276023513268551766) (lf 2007257) (lf 2007257)) (node (lf 132507057660081) (lf 8117243009348296425484) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18144022470681) (lf 1035922479140667399) (lf 8560118009296671146032) (lf 18144022470681)) (node (lf 68723570810909) (lf 98967723868206) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353229) (lf 140754333843470) (lf 16980353229) (lf 16980353229)) (node (lf 136905641238745) (lf 8117243010447808053262) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15637749925) (lf 245788) (lf 1153043563685855302) (lf 15637749925)) (node (lf 5973286981) (lf 1116991671688183860) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 1130525562998865952) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260681) (lf 720660612841209878) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335435) (lf 3490079) (lf 7674566193072293806102) (lf 1335435)) (node (lf 6862972516324592599178) (lf 95663551791132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107521091) (lf 1080966172667232314) (lf 6107521091) (lf 6107521091)) (node (lf 62129454227497) (lf 846767996055027750) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 94567664820362) (lf 3178833) (lf 999890387076890662) (lf 94567664820362)) (node (lf 1450033) (lf 1117019159478976540) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1144026463994593356) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 1044959921273897028) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 3383707) (lf 7674692299359418548256) (lf 1253401)) (node (lf 104465551376534) (lf 131948912263198) (lf 104465551376534) (lf 104465551376534)) (node (lf 122609976533143) (lf 9372081023002843512934) (lf 122609976533143) (lf 122609976533143)) (node (lf 679987) (lf 8117288045344570212364) (lf 679987) (lf 679987))) (node (node (lf 88255274414891845003001860) (lf 16107044869) (lf 7969885253729721565240) (lf 88255274414891845003001860)) (node (lf 140200551866543) (lf 139649654702126) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248805085) (lf 124805308432416) (lf 17248805085) (lf 17248805085)) (node (lf 14020088513050675347548) (lf 7305631307199385174030) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1368199) (lf 3375405) (lf 7305739397988488773654) (lf 1368199)) (node (lf 97318390292621) (lf 1135009369000722460) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 126457662455886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803273) (lf 1022438073504071728) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927820697673220230) (lf 3473755) (lf 936852086921494588) (lf 927820697673220230)) (node (lf 132503030833297) (lf 11677319198) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448465) (lf 9150548944137946316878) (lf 14027448465) (lf 14027448465)) (node (lf 8523735087) (lf 140752723771472) (lf 8523735087) (lf 8523735087))) (node (node (lf 14564139161) (lf 113258757996572) (lf 1153030366995988512) (lf 14564139161)) (node (lf 1531963) (lf 6862972516317008347180) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1022425976460066828) (lf 14564384969) (lf 14564384969)) (node (lf 8121131061) (lf 7231970430594467725324) (lf 8121131061) (lf 8121131061))) (node (node (lf 88859811084653856798556166) (lf 1117004866834595916) (lf 1153042463503122492) (lf 88859811084653856798556166)) (node (lf 13758931139) (lf 1135002771931217966) (lf 13758931139) (lf 13758931139)) (node (lf 17248755873) (lf 124808529657936) (lf 17248755873) (lf 17248755873)) (node (lf 14093884496544365527102) (lf 8117396132835138928654) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1187975) (lf 3309881) (lf 8117450180428713984022) (lf 1187975)) (node (lf 8707655931444491223180) (lf 1035940071326973980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 17046683738) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811051) (lf 140752723574840) (lf 811051) (lf 811051))) (node (node (lf 10805715087) (lf 3309929) (lf 140750777172038) (lf 10805715087)) (node (lf 12148170899) (lf 1135009369000722462) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 9372062995410194464846) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992432) (lf 140754334580840) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 52229017165847) (lf 117656804573214) (lf 1153024869706203172) (lf 52229017165847)) (node (lf 9224227824150619963546) (lf 136350985551916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357961290) (lf 1022418280012775438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147479) (lf 1153043559793541132) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288670245) (lf 138547525812314) (lf 1153035866970128452) (lf 3288670245)) (node (lf 127008023109831) (lf 102266661453876) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 846764697520144416) (lf 1876069) (lf 1876069)) (node (lf 141304224751857) (lf 1153029266276384782) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13624254603) (lf 3293509) (lf 792721505682587680) (lf 13624254603)) (node (lf 97318524510351) (lf 1080981565829988380) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 7896134317226884448332) (lf 114912858267791) (lf 114912858267791)) (node (lf 1663147) (lf 1130525564877914172) (lf 1663147) (lf 1663147))) (node (node (lf 12013723795) (lf 3252619) (lf 6789194540624220913696) (lf 12013723795)) (node (lf 12416622757) (lf 1117004865827602462) (lf 12416622757) (lf 12416622757)) (node (lf 1098999269854691524) (lf 1135032458745249882) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 141303419117745) (lf 792718206208180236) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1297054836503805968) (lf 11677319175) (lf 8191210149419573297200) (lf 1297054836503805968)) (node (lf 139100906021037) (lf 102266258800686) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451415) (lf 1022407285433204758) (lf 69825364451415) (lf 69825364451415)) (node (lf 141303956054201) (lf 720660612304338958) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8560118009301034123428) (lf 6040043548) (lf 1153042464845299792) (lf 8560118009301034123428)) (node (lf 7047159881) (lf 113262180548666) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798886) (lf 1022408385884373028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195149) (lf 855768601662570518) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548871) (lf 3211535) (lf 990876590483931158) (lf 548871)) (node (lf 3959808043) (lf 138546786844700) (lf 1153049062720471132) (lf 3959808043)) (node (lf 14027399365) (lf 131953878499386) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 1022424878559035428) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624369291) (lf 3293511) (lf 891800697484918816) (lf 13624369291)) (node (lf 131404458762415) (lf 126450683035676) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609439694991) (lf 9150512914241415659596) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584194637) (lf 140752723607612) (lf 7584194637) (lf 7584194637))) (node (node (lf 1482899) (lf 3473785) (lf 8117360113933724549152) (lf 1482899)) (node (lf 12416606359) (lf 1080977167783411742) (lf 12416606359) (lf 12416606359)) (node (lf 48934106488855) (lf 1144052852273938522) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464106941382832) (lf 972862191303327756) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12013838499) (lf 98965106933812) (lf 8117504237917893689392) (lf 12013838499)) (node (lf 138551150198956) (lf 9297996778346138517550) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364418639) (lf 1022424877619511318) (lf 69825364418639) (lf 69825364418639)) (node (lf 1121530463204868280) (lf 882790198889971726) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 873787397950750854) (lf 3326241) (lf 1153009475603660822) (lf 873787397950750854)) (node (lf 33538393350181) (lf 1144009971319816220) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198019) (lf 117661435084876) (lf 13893198019) (lf 13893198019)) (node (lf 132506789404901) (lf 1022431475763118118) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1171471) (lf 3424599) (lf 990888685380272176) (lf 1171471)) (node (lf 62125695672337) (lf 1135043453861691420) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716465226540220488) (lf 8855473095452583051340) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16980484269) (lf 1022438074980466758) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972959257) (lf 3539327) (lf 1153024869437767712) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 1080989262411497502) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 999917328870719638) (lf 1022399588180606988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007219) (lf 7231862344203410636812) (lf 2007219) (lf 2007219))) (node (node (lf 125906229436579) (lf 16912449541) (lf 8117540271112959230008) (lf 125906229436579)) (node (lf 13624713411) (lf 8855364992568851546158) (lf 13624713411) (lf 13624713411)) (node (lf 17248805073) (lf 124806382174256) (lf 17248805073) (lf 17248805073)) (node (lf 141304224719037) (lf 8560009904213916385294) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 598023) (lf 3457327) (lf 7674692293861860409366) (lf 598023)) (node (lf 97318390243469) (lf 737308) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 14362034262) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150634525732254580904) (lf 846777891659677752) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1140973581) (lf 3375461) (lf 140750106083388) (lf 1140973581)) (node (lf 1080961229026295952) (lf 1135002771930857502) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178579089) (lf 1080977167783510094) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194287) (lf 1130525566756962392) (lf 16175194287) (lf 16175194287))) (node (node (lf 102264984453258) (lf 126450682527751) (lf 8191327234213792120864) (lf 102264984453258)) (node (lf 11585104750433446281258) (lf 9297942734051098345516) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 136903762043081) (lf 1044959917515800588) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114405) (lf 1153024868095590412) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745435815) (lf 1135020364855738446) (lf 1153035866567475262) (lf 11745435815)) (node (lf 1630279) (lf 9298185929530488422446) (lf 1630279) (lf 1630279)) (node (lf 1153043565163184288) (lf 138003474497628) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 140203773386943) (lf 7969840194643703595022) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1384593) (lf 3473723) (lf 8191291199919214952470) (lf 1384593)) (node (lf 26941189349415) (lf 963883575726948380) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232238784583) (lf 139653278580836) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056429) (lf 891816086956720188) (lf 2056429) (lf 2056429))) (node (node (lf 14026940557) (lf 3539307) (lf 999917874867585112) (lf 14026940557)) (node (lf 12550824083) (lf 737310) (lf 12550824083) (lf 12550824083)) (node (lf 1810643) (lf 1144031961552732246) (lf 1810643) (lf 1810643)) (node (lf 141303419363505) (lf 7010402336126691033100) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 52228882882575) (lf 138547525812254) (lf 8191147093527231856678) (lf 52228882882575)) (node (lf 33539064504349) (lf 9371864818334892130348) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 1022425976594284558) (lf 1810525) (lf 1810525)) (node (lf 66528440164409) (lf 6493929531958414721038) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 7046897705) (lf 1117018059967332357) (lf 8117504250012521594950) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 125356405981236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132933) (lf 1130512368859136032) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162371) (lf 8191327224318187470862) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 6051252714582900473878) (lf 286739)) (node (lf 12550774955) (lf 918828887084204060) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 7600977394952135344186) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 1022438072698765348) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 3457357) (lf 999887088542007328) (lf 80999653353768227677749252)) (node (lf 105015105872015) (lf 139646433181724) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491791) (lf 8855401037858544992332) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315693613) (lf 1044959920871243838) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256524826167014998022) (lf 3391869) (lf 7010591498306157215776) (lf 10256524826167014998022)) (node (lf 12819259543) (lf 117653784674334) (lf 12819259543) (lf 12819259543)) (node (lf 119311441748119) (lf 9298240002412830916708) (lf 119311441748119) (lf 119311441748119)) (node (lf 958547) (lf 140747824267276) (lf 958547) (lf 958547))) (node (node (lf 1351717) (lf 13691314252) (lf 1153042462697816112) (lf 1351717)) (node (lf 69823216705583) (lf 117659421818926) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967038159) (lf 1022438071759241238) (lf 14967038159) (lf 14967038159)) (node (lf 1040507) (lf 999883789201817614) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3309861) (lf 8191102048734865047574) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 12482723868) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921869) (lf 131955086458956) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915977) (lf 140752723427366) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370651179753903570950) (lf 3227993) (lf 936849887898239032) (lf 81605370651179753903570950)) (node (lf 11216124826914660876304) (lf 11543085086) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12396716465226405969936) (lf 9298276018015710412876) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523751535) (lf 140752723689542) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393367) (lf 131950455947269) (lf 8560145022098342395936) (lf 12416393367)) (node (lf 12416622745) (lf 1135033558256893982) (lf 12416622745) (lf 12416622745)) (node (lf 1549304248486510664) (lf 1022407284762116108) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1859795) (lf 6936768482219049484300) (lf 1859795) (lf 1859795))) (node (node (lf 810742502202319010) (lf 17046757502) (lf 1153029269363392572) (lf 810742502202319010)) (node (lf 1613893) (lf 8486466139891008454702) (lf 1613893) (lf 1613893)) (node (lf 17248788697) (lf 124807187480636) (lf 17248788697) (lf 17248788697)) (node (lf 9445872513900345131196) (lf 1153012773601722382) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 204817) (lf 3309873) (lf 1153024868766679062) (lf 204817)) (node (lf 130304007577741) (lf 16643981340) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 138552827412566) (lf 121510062301325) (lf 121510062301325)) (node (lf 893027) (lf 1022425979412856888) (lf 893027) (lf 893027))) (node (node (lf 2214731789) (lf 3506533) (lf 1044939577490210878) (lf 2214731789)) (node (lf 3557187619) (lf 1080962874132037662) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 8486529207877977800782) (lf 1728595) (lf 1728595)) (node (lf 17114718415) (lf 1022439175968505948) (lf 17114718415) (lf 17114718415))) (node (node (lf 51131384602653) (lf 94567060045854) (lf 1153042461624074272) (lf 51131384602653)) (node (lf 105016045559963) (lf 9371756731943835041836) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777817) (lf 124804905680910) (lf 1777817) (lf 1777817)) (node (lf 2072821) (lf 1153029266142167052) (lf 2072821) (lf 2072821))) (node (node (lf 15503581351) (lf 1080981567373705302) (lf 8560289153779092930622) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 9298194936729743179822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843875) (lf 127558583795816) (lf 843875) (lf 843875)) (node (lf 9445881521099197104318) (lf 7231979438893234110478) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1646761) (lf 3309887) (lf 8191345243114743496726) (lf 1646761)) (node (lf 34637904994319) (lf 1080977167783411740) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 139653412798566) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056431) (lf 1022431477239513148) (lf 2056431) (lf 2056431))) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 1044956070164627548) (lf 7674638256168252850316)) (node (lf 11363716799950764785700) (lf 16643981342) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1810649) (lf 9150621006130030886998) (lf 1810649) (lf 1810649)) (node (lf 132507057856689) (lf 5903633720499123699724) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960982613844549646) (lf 918828887084204039) (lf 1153024869840420902) (lf 10551960982613844549646)) (node (lf 68723570860061) (lf 8855464070661142249516) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718491165) (lf 1022439170734014478) (lf 68725718491165) (lf 68725718491165)) (node (lf 13872496543863466033208) (lf 7305586271203111387150) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15637749927) (lf 1135033558995271782) (lf 8191327255104513048646) (lf 15637749927)) (node (lf 5973286983) (lf 139650057355316) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229124) (lf 1022438072430329888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178761) (lf 8560289127390813863950) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 7010483406417541988374) (lf 1204359)) (node (lf 11745452171) (lf 1135001672419213340) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 9371864826031473524794) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243881) (lf 140752723410980) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 95117487743115) (lf 3440975) (lf 990882088310505508) (lf 95117487743115)) (node (lf 8781442908838841073806) (lf 1135032458745249820) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297806) (lf 1080976068271882316) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177957) (lf 1022435875822960708) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429659287) (lf 3506557) (lf 8117396142730743578656) (lf 14429659287)) (node (lf 104465954128022) (lf 1135024762163740702) (lf 104465954128022) (lf 104465954128022)) (node (lf 122609976631495) (lf 9298240003512342544486) (lf 122609976631495) (lf 122609976631495)) (node (lf 974899) (lf 7305631306099873546252) (lf 974899) (lf 974899))) (node (node (lf 55528894341157) (lf 1106010) (lf 1153025970560024632) (lf 55528894341157)) (node (lf 1432213954964602910) (lf 131953073193006) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 139652943757518) (lf 1044959918186889238) (lf 139652943757518) (lf 139652943757518)) (node (lf 2089211) (lf 6789122473134578204686) (lf 2089211) (lf 2089211)))) (node (node (node (lf 581639) (lf 3227943) (lf 1153018271696814102) (lf 581639)) (node (lf 90673421238059478307602444) (lf 1026922976333217820) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458639373) (lf 117661569302606) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388457) (lf 1022425978875985968) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113811198713999) (lf 3359067) (lf 140749837647928) (lf 113811198713999)) (node (lf 132503030849705) (lf 1116987273641295902) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027448521) (lf 8412679181188222074958) (lf 14027448521) (lf 14027448521)) (node (lf 7449927759) (lf 1130524466708447312) (lf 7449927759) (lf 7449927759))) (node (node (lf 1777817) (lf 1105948) (lf 8117450185926272122912) (lf 1777817)) (node (lf 136901614280873) (lf 1135043453861691422) (lf 136901614280873) (lf 136901614280873)) (node (lf 12691900403601495359512) (lf 846753702403866636) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2007157) (lf 1153018271025725452) (lf 2007157) (lf 2007157))) (node (node (lf 1026919682631073957) (lf 1026932874287022156) (lf 1153040264479834172) (lf 1026919682631073957)) (node (lf 97926681079912863791333380) (lf 1026916379263713326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248788641) (lf 124807724351556) (lf 17248788641) (lf 17248788641)) (node (lf 14093884496544902529118) (lf 1153018271159943182) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 598041) (lf 3211577) (lf 8191210135125922136086) (lf 598041)) (node (lf 130304812884109) (lf 963882476215304220) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 16107044954) (lf 130306960629901) (lf 130306960629901)) (node (lf 909387) (lf 1022439173552586808) (lf 909387) (lf 909387))) (node (node (lf 5436088337) (lf 3424615) (lf 140750642954308) (lf 5436088337)) (node (lf 1482931) (lf 918836583665713182) (lf 1482931) (lf 1482931)) (node (lf 1761491) (lf 8855473096552094679118) (lf 1761491) (lf 1761491)) (node (lf 62129856716849) (lf 140752723886174) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10478164998020239958028) (lf 245767) (lf 8560081973902582349860) (lf 10478164998020239958028)) (node (lf 105015911211163) (lf 11543461932) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711884953) (lf 1022407284896333838) (lf 16711884953) (lf 16711884953)) (node (lf 2007221) (lf 8191345237617185357836) (lf 2007221) (lf 2007221))) (node (node (lf 3288670247) (lf 1144031962157006934) (lf 7969930296323065118788) (lf 3288670247)) (node (lf 118211393151171) (lf 9298276001523035996206) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892579) (lf 1022408385615937568) (lf 1892579) (lf 1892579)) (node (lf 141304358969585) (lf 8191210130727875624974) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9597722763) (lf 3195205) (lf 1153049058022850582) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 117653784674332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300559) (lf 138555109113976) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859755) (lf 1022438074309378108) (lf 1859755) (lf 1859755))) (node (node (lf 1466515) (lf 3391859) (lf 140753058873448) (lf 1466515)) (node (lf 12685058227) (lf 963882476215304222) (lf 12685058227) (lf 12685058227)) (node (lf 1810629) (lf 9372062999808240975958) (lf 1810629) (lf 1810629)) (node (lf 141303419314385) (lf 8191029985643268849676) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 18144022470673) (lf 1080958476085460999) (lf 8117414165925346115632) (lf 18144022470673)) (node (lf 68723570745373) (lf 810743596478529582) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353229) (lf 124804905746454) (lf 16980353229) (lf 16980353229)) (node (lf 136905641238713) (lf 8191029986742780477454) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416589993) (lf 112155286552604) (lf 8191327260602071187536) (lf 12416589993)) (node (lf 7047028805) (lf 9372062981116543303732) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 1044959918857977888) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 792718206879268886) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597579) (lf 3178785) (lf 7969714098252183502870) (lf 1597579)) (node (lf 1417261) (lf 1026916379263352860) (lf 1417261) (lf 1417261)) (node (lf 6107521035) (lf 8855464078357723643962) (lf 6107521035) (lf 6107521035)) (node (lf 66527500738601) (lf 1022420480646676518) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112159850864778) (lf 3211601) (lf 828759098794639408) (lf 112159850864778)) (node (lf 26941189365801) (lf 1135033558256893980) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434573) (lf 8486529206778466173004) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484325) (lf 140752723673156) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214797335) (lf 3408255) (lf 7969840204539308245024) (lf 2214797335)) (node (lf 1515577) (lf 136347495645214) (lf 1515577) (lf 1515577)) (node (lf 999917878962176198) (lf 9298276037806919712880) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 111830139851395718072385586) (lf 8191075021639542636556) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88255274414894044227608580) (lf 16107044871) (lf 8117459206319666413624) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 918829987535618094) (lf 17114325167) (lf 17114325167)) (node (lf 14967087265) (lf 137999447965728) (lf 14967087265) (lf 14967087265)) (node (lf 14020088513050675347516) (lf 7674566188674247294990) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1630343) (lf 3440941) (lf 7969822184643240591382) (lf 1630343)) (node (lf 103915460059301) (lf 1144016568389681180) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 131955220676686) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 1022439173015715888) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7600842263877932630150) (lf 3490139) (lf 972880883940524092) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 963865983540641822) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595473) (lf 9298122896727891165262) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449731119) (lf 140754334384208) (lf 7449731119) (lf 7449731119))) (node (node (lf 102264984453258) (lf 117653515763717) (lf 7969930276531855818784) (lf 102264984453258)) (node (lf 34638710399027) (lf 95669054717996) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885015) (lf 1022431474018287628) (lf 16711885015) (lf 16711885015)) (node (lf 8389566565) (lf 7674692288364302270476) (lf 8389566565) (lf 8389566565))) (node (node (lf 10847144904496058220550) (lf 1135019264605519877) (lf 1153043563014766652) (lf 10847144904496058220550)) (node (lf 15369543875) (lf 1144009971320176686) (lf 15369543875) (lf 15369543875)) (node (lf 17248690337) (lf 138002669191248) (lf 17248690337) (lf 17248690337)) (node (lf 115457101795695841518534718) (lf 8191183109130111352846) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1253511) (lf 3326265) (lf 8191237156723686408214) (lf 1253511)) (node (lf 8707709976289488486540) (lf 1080976068271767580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 126459138850916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 614443) (lf 140754334187576) (lf 614443) (lf 614443))) (node (node (lf 11879456911) (lf 3359083) (lf 990906277566316624) (lf 11879456911)) (node (lf 1532083) (lf 1144016568389681182) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 9372081009808703979598) (lf 14430134419) (lf 14430134419)) (node (lf 111225344864161882050265136) (lf 693632417335984140) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 34636831121423) (lf 9060433950) (lf 7969849213937586257956) (lf 34636831121423)) (node (lf 9224218816401005428890) (lf 138550008840236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696389844770185298) (lf 846754801915494414) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8523800679) (lf 1153049057351761932) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825541157) (lf 139647037456474) (lf 8560262135479863541828) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 112162266251316) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139018789) (lf 1022420480244023328) (lf 57731139018789) (lf 57731139018789)) (node (lf 17249050873) (lf 8117459183229922230286) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10403045515) (lf 3342661) (lf 828750302701617184) (lf 10403045515)) (node (lf 105015240155303) (lf 1117010363385823260) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609573945487) (lf 927853679464792140) (lf 122609573945487) (lf 122609573945487)) (node (lf 9224444023323630321834) (lf 1044938474623098940) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161207443) (lf 3375481) (lf 6936768493214165762080) (lf 14161207443)) (node (lf 16443187381) (lf 1135019264605519902) (lf 16443187381) (lf 16443187381)) (node (lf 1761367) (lf 1080990361923141722) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014928) (lf 828747003227209740) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805772432) (lf 11678048302) (lf 1153025970023153712) (lf 10805772432)) (node (lf 139100905971885) (lf 7896044228741662457902) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909938719) (lf 1022408384944848918) (lf 52232909938719) (lf 52232909938719)) (node (lf 136904835801273) (lf 792718206342397966) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1400875) (lf 125351036698652) (lf 1153043564356943952) (lf 1400875)) (node (lf 13490512069) (lf 117660227125306) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563297027211302) (lf 1022413883442593828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244301) (lf 882790199426842646) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p38796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39aa9c0c66f0e4218f437f937f881a1e029bec0eb00e14dee9b88e8b26f61e64601537b98ca0dbc5244339a6e21e6439093791d164ddc3198c650c660ce29bcc7210f0204f43c1433986720da46015371a6e21c842a68784a6ef154c3c249d993b201c29bac57d0b0232da9b9c82b0fe14dc63cc936ea53b016c94e88b0a6df0bec1c2536d8ae2117a9b3d3670fe54dae1fc81270a7212bc9b4c8af26cf23f44505365857a01c23fac05b0fea23a49b1c8b10a7120b647e882ca6c304f403848bf8a7e14820a2c7610afa13442af88bf118a21a449283450cb21efa0a1c1450036050a9afc581197d4d761258386a6b7080c1b68344a6b30ad49abc6c705314d3e1a2934f0ac94d5618e831501f604bc08d535387560e9427e535185ce0b9496f52f38f2e1b44979534f90d621cc46052c98f2e1b243e552ad8f2a4ab2453c905114d237e33086db2592237a470c6b1093e1984470846e9137231444d534d81da01c2928c7930ad649429a5c87310d54d2633386630f91236647988d8a68f0f74304491b923621843dcc78f0f721c5c1a05345a4862432449c91d11254ad62e792b4a6871d7c35a87b6a683073c14b533f81be02f299ec3cb0bf54b5e98492d6a6771c9c172933989fa4cde1de8026a66b07dc19d53338a3a0c72998c4b309294cbe2108458a65b102c038532ba53a016a994c82310b323f442c532783ea1922470c8e112222252992c8b310bb230c42e53238a764c42990c6050c8d4c7e34d86fe916f1abc45b531d8fda1eda98dc6af0f6d4c664718660921f1b0c3e447e98fd2243a957c49f0dc11fb62b687911236247c3f687e9121a22e495786530f454b163c884190d224b1298bc7ed121a1e7a98ac2150cfd4c4e1e18458916f1e4498488b725ad4c4626b8520916f22dc3db87ed0e1624343ce530f923a22da96bc7910ac2157c32b92d68f7b1e3c3de530d87ba483a985c6bb0f791f3e36187cea6131e3448d891f0fda1fa448688b9261148963cc9224a53f016c94f832aa61315842af86530e1e1e72983c0fb02814c1626c84db004d0b160fc82be85830b1403382c0a6071e641cd87d0a60314ec29252ff8d8a19fa97ec429084e009a97dc78f0f3a4aec97cc78f0ebe1ad43dc45ff8b9e17fa97bc5d70d960f7430652f588424b1a979c39d0f954bc61cf87caa5df07bc0f485f0a5db175c2ed81d0a5d71fb446f8660a5d31a74940825b056a07423f5c7eb117d4b9e348856925cb16043c792e30f3a24343f688b7123648ea971c58108361aec3c7870b0e1e1edc920855ca5c3244445c52df884a108c0135241a48222e296ec02302814b6e13f82c6a5b34ae449052d78e2a1eda96ac5d90bb6009a969c7610b0e1eda447c8f3111d4b4636e92cf921e244447652cda42623aa965c4d70a454b2648e88eaa58f1aa493d52c5923e1fa445c891b0fda24342b4879d0e1e1572961c6af25831e3c3dc52bf8baa1d3434f85f0a57b1754351927aa5774aa448d52b9920a235a95bc201054609d290bd2170cc14ad61e585fea567039416352b18cc222f447988e2a55f1e442b6855d0e1e1e82134c6550cbe1b8413484708f6f1e3c3db52ad8ae61d3c3d6488b8aba10fc45b891d11154aae45b92a9923a2432423c8f3108d4a9e06180c10036019408d52a5a526042a951c3292543016c94fc85b253b23a43fa529b85c61cd407f83168c070e941f04283807a180c14181d0a53307a40c281b2a52f092c04e529592162082949c0f9252303dc39a528f85b20d62946c6c7014a027434d807d042e19fa945c2d7062d4a2616b82e302154a1e09a80708c0f175c303867ea50b06140d85283807e0ea421083dea50307ac0f4825aa4fb49f493f83e507c611e41d28458a4ff0ffc2008458a4fb120c906527b8f32083c33f52798d96108433f5269841649a293bc03d03da01c293ac0f5021549ce0f18324a4e303d4937c135021549b628b8734a4d704e40bf52698d9a0a5a933c03f080a01c2932c24b0591498e0818140a4c3175c92fc7970e69497607a82fd0215496e071817e97cf103c3bd86f70c9120ae485882a86730ce43198be6910324244405259898201c292bc78d24aa15841a188b70e221fb448687a4a4ab1e3443088690fda1fac48688bf0abe158438786530f49494e1c680ab02dd49461a3871d0ac5493e107826104b60d7c03c924d81ca027a925c7950d3e1d343d75249881e01c2327c64f0caa1c7c1a088f9120a2192923c54d0b8949163c78391247248bc3df45478a8e147a921c91d10c149063f4891ea4531a5491452238b9a1d0c3479222a47f17542f7523d902223f4404523b8f1e1aec20d87b70e2a157291cc78f07220dac1018344a46f0b7c39a5235835201c2919c1ad246317541e185f4a4571d0434983730f3d48863cc82df06b1218e3c7922b0fda243491088630fd2247c3dd87bd0e1619343cf522186861c44910522f923e48b64888862a4571e3c430891b06861c5c3dd5229811a08d2913c2cd0681489616f821506b1488e0cb85e4a4430d1432a879ea43f102c324521d8f1e22dc45c87ed0fd2243448f879d0c9a1eda90dc8051212227290cc661123e485e48888e0a42b1e441a25213923a246a908c74f0f65483e2eb86cd039e1832906c3a907cd482e35686b1199d190e032806b05911906320806f0c85) (ReplayFast.packedGroup 6 0x1fbe3f7805a90d721ac43989270f7d4f9e2c2839106861c743c783450cbe1c5c32c87bf27a7247c45cc91111721592985c78f26150d063c9834086931e4c1a443438f260d0a1a3c793068d1e763c6879c8f4b1e343d247a38f1a1e8a3dfc78f0f7d15863c885608acb1e442b2455d8f2215722afc7910abd158e3c885628bc717342f145e58b9a17929e8c03f27a14f3601c93cca7571a749d553738f2e4dca99fc039267d4d9e2eb9366a77312cc9dc53af8d364eba19cc79506714d6610593588f9f1e5c3e7490f8f2e243a141c1eb05054a5e0729296a4231e5490852ef8baa4bba301c03f0c054b4e35d92d2a51f1e64947528583d24a125f3c1fb17cd074601e81d087c700fc1f143e7807e0f9a1f0c03f07c10f7e01f83de87cb00fc1f2520d807e48323e6c7970f991f2e3cb87ca8f931e5c3e447d18f2e1f421b0c79906c11ec63ca87b0831b176c0c643ad8bb20eb205fc039017d030e01c80c28c1b175c306411b8076046a060c039018102ee01c80ba817b00e405e45f18baa17c22f9c5d50be5182e2eb860a8c13175c30443598f320d621adc79906b50d763cc835c86bf1e641af522b8f1a48aa2fac5d50be91ece3ca87b28f5f1e543d747ad8f2a1eb29e2c03927a54bb63c693c48bdf1a5c2f74f2b807a4bb23f3c22b044e3caa009c7e700254f961f68552a7c702ec04093e1810619fa9efcc7317360a8c5af53dd87c617641d58734a7b719dc10d82190e6a4f6626e84df004d4f5e33b867501124b529eac023003610aa9e9c0e108ee4f329e8c3a907c14f3e3918780a79b020c05e53cb842a0e6414c53c9807200f414b53c78d1e065c11853c58f221e3c68353478d8a175c3159346a78700fc29253c18bb619dc0d9825ca77f17342e78d0aa6ef1d249bb53ab857a4eaa678c75f0ec233c28b8cfdb04da45c29dac33527694ef619a811706314eee3a4938f8a7e1e129c1c01f08524e0a2aac5cb0aaa4e3a9dcc6c50842125a9dbd379004203ec0e8831ca76b0ccc03853b398da0f2c62753b1802a005c0a053af8d8a12cc38253ad8e9215443c053ab8d8a12fc38248618f1a21829d4d213118d246e3c6891aa74f1cfc345879f8f1a1e7a420c8f310811e863c687a0a44f081c913423b847619fa9d2c1b9053a09d29d1c6c509761c129d0c6c10e014aa6268857d0abd246e3cf92a9123522664798898a62f15f43db4861a62e2182286c50d0e694e7e118883f9196241441f539d8ce61c12422c91d10894e6e0cb8e04a7330754716538ba716016a04ac05b271602529c0c6c7042a0e6414d53738d861f2a9b3c6c10c153b3636284bb0dfd3afe2a187809d6315343c045ef8baa17ba46bc8d7120a225a750c2df062917be3a386330bdd37ee29f851e919b23cc4664d9b8f2e1e6414283a0915f00c405783930161209e35a85fa900b12b40bd88a311d220923f9c8fd0fe6016a390c8a502f221c44134553895a4d9c02d4549957a0e3c56a43398a921c849c083390c7e19bc2a987051b364e4c36a8dfb115e1dfc402813700e1397e02d9373033138c694c83189a97232c4828912900b397c0928ebf01ae039406f82b91a9635d403a80311c6202bc40289091d23207c0bd4e318f2e1e640af83a11d2122be75f8721272637ec06b87651d9a0fe409384ad114223f445785388a931c849c083390c7e19bc2a987051b364e4c31586d50eca119475f8dfb01ae15243c28ecd024e3a841f28eb101be38c2750cebf1d9a0fe4232872b09fe14dc45788fd114212bc7508eb10a46037c76cc12f00e13a8621683e10c06007c7508433249a352a2a4cebf2732152403880df1aea3ac423585111db14e6623283e51d62037c9c7539784fe07429cacd5102b235e428e8dcca7271e2c2ad8784a72322ac407c909101d4e3e2ab8070a70b236445e455b8272156a6cdc66f0cf200e401f8495270a1dfc6cd8eb1271d23de48888f70e3d3ac675f8eb108d235d29c7c72b007600fc29189c31d9a141c7584d9b8076366a4c0c4690a0e270a2a9c3392702132c39085530f0a1bec31f89811c630cd4038498582f2261440849819d9a3914395867b0cde00ec01c803d007e366c6ba8e31052e3ac4291826d0a0e26029c6c98902f94e2e43287f0a713208c0be455389961dfc31f8552a70f142423689c28aa7154c0389385807a00ec3968318a52b216442547fda52a1ff29c1c3e309354dee1c78b9aa6f300ec01e831ca6e3132c382535f8e8623e648288f90e3d3b7626580709d072024735c8fd115d388640f899b921220124c4c8af130b23f4411497f92fe4d7c672497f8afa161c665496d8ebe1ad424b84950af20f1c3df92d90bf5238e44f886592161ff23c5c13b0ab703a40384383807600f418c433986724e04394866f0e421c0437f878326f207dc076838300e249dc01f860b0ab627ba1c1c73f0d1603b4390878326f217341c1455b9dba38c42fc8eb0870719bc39492770c1607dc038803f0f3226244cd855b056a25b41b68e2106620e0a2adc797135e1d7c35a89970f3226243c5897f071e081c198898506d20b341a0886710ca21ac479890510e6238c47c89270cc21c7c2ad87be86734e04394866f0f321c849b8833926f618cc38086ff0f0617c40fb80ed00e249dc01f860b135226244cd8e2106da0da44b681ad130938867418e210bf2)) (q (ReplayFast.packedGroup 6 0x28a2a8bd51706ca0d9c506551796a20dc45175515850a037c15f551386ea2832a88c3c70a15543e34987a2a46f1e6491b550d841e0d720c8c2cf03220bbaa7ac2df29e9542e07180a4aa13037406055078d9619faa82c0790281540e03f8140aa031af43df54ff85be0c5aa7ec1e1265552a6a548c56a9f71ce43d054dd85be0e6ca6e94dea9f30b7c1cd835aa9ef019416354f5873253ce10a83608883106422054f1a722044aa76d32b29d953be3ac87baa9db22c429a54eb8e8a1e02a74c1cf0639539e06984af11c6024aa72c6910f45538e07d811aa4cb49940e8801d028152461009490a9c3050c84154df87361f2aa6ec67306c1536e1039214a95315cca5454d98d4e1ebaa54c5990b3a31cc2b38571149a30bc34884190ac21fac48b943717d25314a548c70a98b1d5ca6254d78eb252c2a6ac7570e69533646087eb26962494a6654d3832e1d0c2f154d18cbe0d22a67c3930f7553361c887bd0f76196438b8348a9970e4ca64490386d2240aa64c6bd0f7924163688904a98f0e349b554c586621e12a61c2d706620c0aa60c20b04bd52fe1058298a97b082c33f4b6f8d161a4c5b754bb8da20e743e854b9878e148aa5bc41b0d7e11caa5ad2410ac152ce97e867ea8231d54a0854b18f3a4aec3dd548986de52229edd3db06bd52be258842128b31b2ca2c549f8e821a4ca4f54ad80ee009aa55c6bd179552a639c879ca86f1d04a1b54a786de49549f354a58d225032a51d21d25ad52860d685f0a93f0dcc3d2549d85b20d6aa4dd3090f754cf635f933ca933183c30554978836106464252338ea648caa4ac1ad0be9524e1ba87410f41524605586bf04ed523e0dc8278a91b19f412f548b883602ac35f8470a91349541a154878c1e17c2a42c4d70a3d520e9558560a3e7141c8f95481877a13f2a3fd295055d51f61a78142a0db41b40ac8fe6a8f7094c33f5479835a51de35185f4a8eb0dec3d9547384060d12a38c6d30cfd51be16c8734a8db1fac49287baa8d71d6439c9454a8d31a2c39f879ca8cf02040615465841e4a3aa31c21928c3086c982545f80f60272a2ec1a304b5516e2b5856082a7205c0a9545987ba1242a2bc6c90f91515690e855d0ca6195c3ce92bb0f6d514e43988a0a8a323342f053ff88324ffaa27c60f078e1822a26c5290ed5512e95d879ea893038414c5447874a0f7aa22c79f268a0d0aa21c6c90c1a1824a20c1ef0c9550fe26b84fc816b085c05a8298a87b0f1427e543ba5260bd40855439a5c21572a1bc3750f4950d61da887100b550ce34f874d0f5950c620184050f0150be39d85e0a85b15c422c542b92221dac47fc8a311fd50a647b891ea84f0c7c181542580fe02ea2a8c7490aa21e12a11c7e91201508624e846ea83f07ec322541d8e76184c3b648b98836134445c88d4a837213c3fb5419842a0d62a0bd40d0ac121ae1c8886b27cd505684385072115504e03f80c2a82306b418151aba3564822a07c5710b95503695587a4a8171d4c91f54098ae20f0c26b853b280f1d4c27e5313896210843508571262550163509312a8071a943d6540180fe02f29ffc203256d4ff6258842109214fee36887c8a7f31a443ce53f78d421d4c1e1923ea7eb1a7c95653f38e724fc6348856927ca4aac3ce53efa68a0d129f6c0e101814fae44c88bca7d31a942bb87aca7cb13442b484190ab94f8e36793c18b261f229dbcfa902b63dea9cbc1f90c894e5620d855ca7071a2c3d2536b840e0d229adc1f90c914d5636787c8a69f037c060533d84022392249c671092546ae8d5876924054cee1d283e2a633004c3f7496d8f1e25b2978c2e726754ba601b93e4812b00a404a52b78f264d3a470c41711c109a635f826891171e44445524f8f32493a954c03927c54a9e2ea93c0a4fb00549c1526585c64eda92ed3951b3d494620c9250a4774de49aa41458f260512913c03d25d1194609992a48c9f1944327491d81ae4daa488c7632679242e01f927c9213160491d49058f2e4bc2481c793244d209e2e7882691fb00f49cb455b83ee156a47dc78f255123ce3c9935a91e31acc95b48e980764a9a473c13524b9234e03c92629193039493243458f260d122f0c5cd0bc117ee2e785fa833700ac0cd419d805606720ccc02b03310ede01683b6876b00b41da43b9805a0ee2049c0290125023e014808e812300a404841138066044a088c033022104560198114821f00cc08740ad806202b2058c031016102be01880ae816700c405941bd806a06f20dfc035037d06ee01a81ba838700d40e143bb805a0eea0cfc02b033d070601a81c0879f00dc1e743d1806e0f421e6c03707991eee3c787ba8bfb173c2fe488d92222232462c9111191228e48e88d290f723a443d483991d220e2426c8e91099221647488a2910723a4442487991fa21e241bc8fd106d204647e881090e723f4441485390e6214a421c87310852066439881891232314448481d918a207240bc8c5102d2396479931891bb23cc47848cb920a240a428c90510a121fe48288ca90e321c443f48b590e222d2452c8711149222643888889187230c46e486f918621ba427c8c3109d20ee461883a905f230c4174877921621da009c909002521b6484886c90672424419471f91f61c7a330c8e70cc11fe6472866080b71fe402d47f78fee016a3f8c7f100b5) (q (ReplayFast.packedGroup 6 0x58a6172821906b1589e2fa81f5247d58963548260ab6b04dc93a51798e7656d28adcf4322b608a48bc56238ee61cd2b10c69b098e587e071845eac3b0374a12561b8dea1ba433f56198e9248dab0bc4d10ac958560f981b6ac270b643cc94d4ac23175ca6ac4d729a952969f285692949583ea2587b68e131d3c3d647078e12198c383560d8d36130c37f49118b9e2442b05c6c329bd5826096811aac0f4aac2b156058f3a4aac9ca54238f3a508c3b556038d9e164c98153c18d9e1f649e056018bf61dac1e385290a3d57fe1e3849d092150ae35885cf0c2a50aaafec6cf0fa157ee451890cabf3245446e86daabef0f7428f53178ec24c5a9c4c7f3271157d6351825eabe71cd494982d924dd57c630d876aabdf1a942bb9210abdb0e6cac755eb8e9257a626b9236a4f3175c93c55e7875e1782af2c92111961daa918c7532461578e3ab8302ab6756cc2f155e183e20afaaefc757246d57764328848abb756cc3b555d98ed623fc2fd55d78eda232c47755d58ae61ecaae9c6992559574631386c10dfd1c7e472871eab9f164ca2b55cd8bc210ec44888ceab9713f426d926f0f09572626c87812b8f102c1e255c58fc24ab2ae1c6290f0d57061e592d30b0e56fe491889908dd56f61cd8386ab3b1e5cab148f5912223d2a4ac60f27ed51863ea92aca65f1cccad0946106bd48ce258932e93071aa4919463b8d0a18ec39f89830f39509e4918921119a232c2f1876d031e509a31dc63b292a0dbc5be54958d0a1e8c4c1c56d172118ee342863b06c61e8c3cf856d0ade1cdc3a08b77176e2e7c1e186a1060217d231dc6852b3a159c2b6856f292a1e7c39b87390e822ddc5db8b9f07861a842fa81a713062eec2a684fd09b6042496f863aa92b15bc2b6837706ea2ddc5c98b8b0eaa0f0c35094951681567634287a30f3a524c1bb87370e162dd459f86850d5e083c947838b2582248c46e959d0c1e1b7414e8b932b7706b4351825aab3b56740d68b92ab3b56745c948c5918a23b2255c4ab124156e630d85e32b6f56cc3b655b58c361782ad9c8c512015146a2889068c771a8422c8461247e039c31d863900e156c6131825f0346084401355af86624a2aad6c74106d21e7a966d2cd0f6d528635194a0ab574b3436d55078c7e01c23bac7750e694a0e1f183df2506541a07ec0ff01fa1cd2ad4c07701b6027404f9549017655fe21086d32afd0046008800908d202bc1e688891019569e095810b0eae4a2439a55a5803a03740e580baab4703740bf44638cc619c422e445b8c1a191222bc4630cd2116a223c457088e19fa390c0d70e4212a2ad0c2e504320d7aacfc5f90379567635185f0ab3720cc0dd82650175566601480d30fdd565e2f3844b07895656335867d08bd4e3602c805500a24e3429855938d2e191a24cc3a30769124e2498498ab2300dc0199062ab1f1b243e8558d876a21c440154f780d653daac5c10f2b13003c0dd5587920a0b02ac2c2c703ee07e43c45583880a0f92ac0c6630ce2117aabfc6a9297955f636c9208aaf717b412e55798efe1922968c68525a155de1f887f2aaeb1b340e7860aaae719a433e825aaae31a9c3a887b288a3110c228867eaadf00f409581c700e155b60ef802b00660484995556b809e01443b48326aad3138c2788734aacf11f405f410182021cd2ab2c6cb0c15558e16b8734aac3061c0d9555f85f2042aaaec5eb0365556e2f6864aaab30c1c39a555786221cd2aaac4790a3a0f7aaa9c079013d55460428140aa9f01d4057809110ca201aaa6c2e3004d552e03a80b0aa9301dc06d80bcaa8f1cc418c47b98f26551c472886712461ee2aa3c7130e3655169609543a45e0d02a9dc1f103654b46968879caa734bf4a835525a656016c4098889022600441e6542d87f2035c2a9536d80ee0272255c8cb0ed90f6636284b308420f6424b869b092212ac38181fb26da036c93381392a4a50b2a94c57d28d5549622985c2aa3f352c2f044ab8d8a12cc21083d9092e1a6ca92953287b3549434d84b30d8a0f64381953309661b1421084950d360f64a8f830926cd0f66210869b09661b14a9484952a3e12cc21086c52a52125437c952507b218142555537819603248815535826a0bec19d552f81ae03347ca44ab896610843628495007e1f1434d84ab07421e64182867f04360864a9c9305251b13ec39a44ab896610843628495007e0a5c10b82130cf6009c17184ab09b61cd2255c4b30d3610843628297041619ec2ce845f0eae54bc94644a7894e014c2555529807207ec3e2952509661a6c21086c52a6d5496210869b09661b142eb85d52a4a1dec0fd8647080a54ec248552589661a6c36287030bae1084a9a95252a5155061fc8ebaaa7f06040df55258bae108424580df2a4954d621084950922037c14280bb00ee54d2a9ecea51c5217e4764553b8ef607ec323840b2a73167422c5537aa6e1e641d0859d016e11642059286aa6f19fc040828d0176036ca9ac59d08bd54ce06f82851b364aa2312c7f711861892a98c285017554be033806501ca0cec3bd8702aa5b4f64290552b8ebe4be496c8826aa53547c24b4277840e09daa92c2852a4a4cec22e952780ee02ea99dc3ff267554960fb803f07a601c40979310aa475074a90c8cb1241547e2ce858f121554760c08198aa37091c0d8551986d6) (ReplayFast.packedGroup 6 0xffc245944685ff0bfc3b9833aa49303b492456b3805a0fd499556b19b5e052c694524d84b6493413056af8a0e365a940d28111fa0c5ab56c07f25a95aaeb44963ead53077c19356a7819235a2b52c6d91bd15a5e1989686995318446545695ad2a3a741f98ebaa7335a5c9cc8e14801f003c0cc56a38df21902a93c0db2a4d5a7e0a58d471a76350469283fd03ce5a7a724ce49029634d2b50c76900621fd2b4fc02d0ed200c4064929ead3b19dcb20825e90b74cac3b4885b06555a6e2ea85db2a755a662bb83c4ad2f07840ed8dfc9c0f00b40158e06ad2b0fec1fb8e949cbf060472f569394ba184c52d568b81be0a141635689802a017404f5685acf6373ab40c2fd2d0d2a4e3538a930e465752b32c03500623562b29c077017d5946aa4829699d333a472081d71c5933a60f281db1c3114462018510952719d433b86a706fe2a4c674813d2d161eac3be85b919da548c19d80612ca204f4b404ce98d4e33a4956552380ce019419d4ce995260dfc39785d70bb21f7c6748ced07c60f842c78cefac621482676c06d00de0cea674c37f152659943d587df0fc21f5439796850af233a4b18852299d35a24b298cef1bee37946768dd70bf233a428396311af533beb29831f0baa175cb4996950a0e33bc53f8a7b14f22a0c3ad9523268533beb4496532d26141ca9a92712cb207b46778ce90bf238aab4ad2711b755a4e93896311aed5a161bf8a932cca1eac3ef87e12d12594c1be872f0a3e5a4c0a18d9d1b76372c2818dc51b7633be1f78037024e5a1c0a68d292cb23684b42802b03c2035494e4ced83da54d2674c5d50bae33a4677861b19d958ce06a963298bf185462f5693acf63b54756850314895a4608f96311b195a362df85b50f5959be096817e95272a4cb32c37f0d4e58dcb2bc13302fd57160918505272304449c885309fd3140c7f44a938d4e5714b2b8ddb06fe2a4c72e56638c2231aa549c5d50bae1eac3ef8e550c82396cb31966515262a4630a861b1521598e0a68d352d1e36a2b2bd68d06fe1a9cb2b8df90f561f7c3f096630ed237b42dc84f32cdd595e1bf968d0d4e5a2c3d587df0fc259ecb2b9662ad0b092cb478da6acaf04940f396850ed20944125968f2cae3702b47d27500be5902b2bc6750bae17642d185b9026e152c29d92752d02595c1f18da11b9636f40628dbb0056119c36c92e8acf759ecb32568dad1a3b6cb468df706fe1a9c3d587e12cb25a3cb4889372c82373ab48d6311b2e19dc10f825d2d22351ab18c12b2c615a460678dcf24ea03d402f94f725aa0994039807f011e35c43fd8159133602b2b47c5d50bb64a640d9806b2c62551ab46c5d50bae5a2c3ef87e10c815a2e35392acad1317542eb81fb0c8e01b419d56878baa176cb23568582e65954b42814d1a821da469a56859caa1da47604e4d9ca239342198d34ad071cbc39184fcad0313cc08584592cff006c04f567d8bbe378ab3dc5d7152618545255679806e00cc6c456778036042ab3ac72f0bae1764291852108f20f82b39cedb1d961da472e56718822191a549c5d50bae2a6c3098a92acdf37a46f786750baa175c22c8de3086230ac3098c2cacdb17542ed81f5036559ae15e8704acd3019c07380ed254d14462eb85d90a220f8a224c4492ccf101c1e243838e620e0ab32c5d50bae2a8654a8aa10c222a72b31c5d70baa19046358a4f18c631c43089658acc3016c43883baacbf17542eb8a010c2227fab2ec91f245a0d0ab2dc5d50bae018c0308644acb337dcb218dcf00be49d2b2bd2751b4d5956b2a95b51b895956b2a95b51a5159560a695b51b39594e9388dc0ac671fccb19541ba8360aa2b28c13d00e207dcb26564fa5320a52b26c1f304b9592e0e88318ac9318f437f537f8e46103c9bf54318e4650c2b23c1f3036559167548ec50a0e364ab21cdcf1da205346a3964181ea58fe03c92d4ac7b17542eb963b80da01ac322563780ce03a407192a6ac6b1d343d955578d5e1d6496054a18eaa5282990c4052641154601985511ef54a7694e8530a64b0ca499285349fd30fe423383cd1fbb514c2544fc18fee21749394fab8cc619ac14c4d75910622c22a8d5571ae635d42a880fd0256042a2a8c0371fc200d47d785510c0a3fccaab8753061a4a647e096371f551546aab80351f5e00dc7f0803b1aea35cc188830d1f82154428a851b27763fa43a992991fba3eacb1a8ff28aa33f0401a8faf006e3f842a887490ea64a647d58fdd1fe658deb1a84f51fd13f760f796368aa300dc7f0933b1f8200d47d78d7527ba01bc20184050aa23fa47ee92992c5e58e6351923e9fbb3fcc7ee8fab0be627a2b1bc4050c8d58d63a9874913d213ec7ee563181e6042aaabc0351f5e00dc7f08d751ae61d5caab8757006a3ebc01b8fe11aea35ccb1a9637025e04c4b188fc11fd218143b48ff2ac6f1d5c01a8faf1aea35cc189830d2536046ab1ac9a52c6a00d47d780371fc235d46b987572c6e1d5c28d82f5277558d601a8faf2c6a00dc7f084051fe6100c7f482e90086011c022876910bf0c9c42f88b50a714c860f7932093d31da42ef89e890f7001c02180470a620ee443d88b0ac6f00ec188830d0f0618149ee5635861a3f0228dc51b0e69555e28d9556ac67208c0bd563180da0f8c1d59556ac5f06140d7562d8e9e4fa2b15c0e50139)))) (q (q (ReplayFast.packedGroup 6 0x4adabdad20f2aea5ece20283deaf6348ac95d94caae971af42c680ab2e961efabd7c2df06bd54ee35496252a76097abd5c01d00420502a0bc4190ad2505aba4c78f0d7a081c1c788e510ce22f41a4871d0ac5575eaeb86dc9e4b02341b88f2492330dcc10082a324564f1c4218918a897512c9604edd89923b72ad6d5ad268a240ab78c2cd2e91541e2e796f090bf04a442f532582524c9231ec63d2a0d54e62eb9538a7b71e649ed496d8b9e25b2978c73325e15dfe3c797aa80070fbc001410381a6040ab75c3eb2dd55afe0ed96bead3b1994b4e55c989c65722a15c763285550b6093942c9173160c45c53dd807e4f72470c68711c1222e20c888aaefb0fe4bbf577187fa5df2b7ec0c72ee15aee08f96ba8383076c0e052919e564a428fbc75923ed5b8606796fc8023033400855a781e6569aae0c6bb2b8152262b6948890d7161443552a78cca4a9a9bec03b26f95b2e06896caadbf0334b7056dd87ee5b7ab48c0cd2db90bfe09a82feab3f049cb48554f818e553aabcc1db2b3d54660fd9578a95315e4a54436586ca5462a89c3732a2550763ad941c9d631f6475857a381ca5e8ab92c1f52e495eb623f93ecaf171014bc5578183ea5e02acbc40f2b2d5d4e1bd9752aabb07d4aae42f383e60bcab82c12b2e09556e0fa955aadc7102cb71551d83aa5472b1bc6652c6d59a63329668a2f31a0c8bc49118d6e2442ae8c6972ba155562009554aa97031caa5551b83e2546aa9bc0cd2a6d54be06c952e96df1a145b748278ebe209a47ec1eb11f923260fb88c8ae6f036cb9b575f8fbe5d7aae9c7e12ba55b4e03b96d28aa300c42a8565381b6594aa3cc75528f1511e1ff94468673199c19c460387fe180abd5c5cf24324be27dfc15902ba3efabd4c39b24410b7616e82daaf4f0ad4a60548b8b06522abd2d2430681551692087be8c9b193432a9544a667483c0e79332a6c307dc9b057a383e2091c164453383e206ba297c1f90c95015e29780570a655e861fc80d90fdd5e7e07380a4af3b1d4c2f9579b8d4a1ecabccc40108f20f92b92c40b2e494a36274928cae6f01dcaa486d30175549628195251aeb35d429855258a06119c1e64003806e141ca92800300025cdabcbc06f00d20b1abcac03302461fcabc9c1db0bbe06040cd57918e8e17c2bc7c6c5058d5e3600680b0a7c3085c14893e0af1718141f0578981c211fca0057878d8a1c0cbc2c669092d5e0e3698494af0317b40d9577f88d612a2bbec1e72ef704a43f957798d3a1c0a003c02d10f21fcc00383b4aeef0394ba2577581be5092bb9c0c700ea11acb70921b09511ff63fe817caee310dcaa7484da8861902412c84d104949260fc9248aedf021c042867eaedb021c215572981ce5ca216dc2db004d5dae36284210d3619fabb4c691083215a421d537d825a4df23ebc7d7121d51be3cc946eaecf0b6c16e92fcaecb09f4bb1c0df25515d8620b843aa59f4b3c370575f8e8a4fa2baec5d90bae1cbc28f975b88020f82673ccc116322c342bd8b2299835d6c660858319cd5d6e2c4857f19995d6627e875724e95d5e2e786ad25d55d563149574ac6b1a7cb1a5753a51e1d44ba8c66b0f655cfeb9f8458ae9f06940c6574bae9605baba6c0dd28015d2e40e8924ae930d9c1a1574781c65d1603c809cae871a6c0fc86fb265a1162ba0c6852b5947de39c960e9fcf3f9c8fb846923dd5cfe354809d08ad5cf607f8734adf7147408d4103adea119cb7d410182060402b9cc0752e715cee32092318d4248c20e0c27303815ce606380908483090433f571b88ce5c6a850c0f521415cde4098112ae6b06040dd573388ca0f7ab98c40300e15cbe23284ff07bd5cb608381b2ae57100423e83deae53113404f572788fe038405e41c18bf20702ac6c4332b1a5c72263c4c70789098e23e80bc84b309643358262ae4b17b43235723880a0f8ab90c0e3013d5c7e071809cae3b034c2198090adf7228444f887310ca5becb8dc3ed07995c660fd8070ae2f01d4b8ac0c7015d5c4e07e811aae230c3c39a570f88060f7ab86c82102f95c2e21883b4ae1301dc06d809eae0f0e8c28483ccae0b03cc08d4305860a1cd2b81c0f52a095c060fa9266adfb219443b96fcadff12a4450889d10f2266c1da800d015d25ae4b58070adfb10dc0a683b52df700340485577806e55dab7cc01700e15bde00a8070adeb0fb423384a8ade710dc04843a7874e0f12b78c8f711aa17fab77c00901215bb6085874925255bae01b83a328690bce17981b2add307ec32356e785f649bab72c2fb24e101ee03d807d0cfd144e28996d6adc717b41e256e188d60584057562f83d258bab6fc3a30bf20f3ab6ec0750866024ab35c69d2cd55b6e2b996d98e9e1ec2b6bc13129c55b564fc89fd0b022822b69c0db01395b46071807088ef11dc240867ead9f1ce43cf55718b2a4d521bfc37f2ae15b3634b8ecc85131214246867e84fb09f4144867ead9708a4049423780d601b43028648845f08bc32a8236ad93101430293d0aab7102caad498982f2262429856c78bd64a62b62c1310a26046ab61c0352d831fdc42e8324ad7f00d41f885f90fee53f641d81be8a3300ac091803307fa53f207fc51901fe046ab5ec48727995aee0ef8324ad73122c1ef56b783a2007405d56b583f607cc2f8400391064cac00183cc8ee7) (q (ReplayFast.packedGroup 6 0x44ae8bc95f1075e14a427e4f499e9205440a78f149e9344ac0a58f48abe31cecaf8590d821201c2c85d2e10ac1642629d858f0b81641e36994beaf6f4f9c91797b699cb162c672590584161b1c15a8294924f4d2c49388690fd613442be87bf0caf195c2b259038cfa0a5ac80c615122163fe26b98fd8a7657dac7dd83b0ac560562b59814b1f3161c62358f78d7616043df58f58d5e5972c79c20b052d054e0a98868b1e31b3430558ef86d62892124c239049219fac76c4c30b8d52be2c794aea9230a8ca4855f5841e57d2c75c3c70a4963a6055858d1fad639e1b882010546609ac72c0ab296d638e326944a8c131b043138608b17b1b04c5e58458c366112c70c6850f39637e0fb9286b1bb008409f544f882e1b6ca27846eb1b75c2412e58d980265e82c5ec69731794bae10392eaab77082cadd55db8c36576c8bc5823882e608ac6bc6150bf563563ac931ab1a723ecc68d241262d633e3579316b19b1a3c3fc582b86d6080c344982ab197175cc64c6411db5631e9428318907f1a0c15194d3107e4f1ab90c0792e41631606a9388b1870e4c960565d8722597496042eb8bc60bac3b658c1814e0a6ac5fd243118d62f63138700a5d71afc20b92eab0cf106cc3358bb8ce6097ac5cc69d04b962de34991f6b16b1aec2c687b6b1671a7412f45ff8d6a17fac58d2252c520742befc3af30194fbe9f787a09f83078c7e05255a4aa536a2f8c1af2fbe17c2c57c38d2b5962b606e80bcaa9b07ac16154db871a536a880c2e12a9940c68db91c10ed2464a7d8d101206205647d858ab922e4fe2c54c6c509661c0ac53c57d28da23eac44c4b33112626ac52c6af0d0a512ac51cfcd02c2449a98ac6c72629628603a80c701255ee636397b889bb148429284dd07c1627e8df8fcd02ce413ac3dd87b06c10d4e1a9867eb13b189c381589b8d3612ccc1658999faa41540ac912ab12f12ccc4ac42108b9624e1be97bab1231b2430454bd8d4e2a4ca5e588f8e9a1a7c2fa588d81ba4aa2c45c18504b96226b698494b10f04bc99a588580f6028ac41d2ab28d162069218340b0ff0ff4a76587d8962170ac3dc20f071160aec158346b0f31b2c30443418cba1c6c1a058778c1e1d2ac3ac6112f9161ce36c91cea24361cc2ce85ab224161ce89185b723711d2e3a583310f0d61c643b889e86bb0d841ae82d907110ede2ef83b6b0df1c943c3586da7165ce2c35c3f529d961a63938786af231a84bc858678d7e2392c32c03d007e1832c31c67d04b920e60dd8839102560663569818b0c301bc0e8546f8b2252ea3aac75528dd238e47184a8b0bf06140e8585d8d5a18543ad85fcb0b738840bc4721823e05743905859914221e41db58578c2a1d6c3b6445585be1152beec39b2fb961561c5958eb0a70e2c3e85851841e5ea2bfac9112fea1b72c21c5cf30855d8624f9760a9871d2ca61584f8ac6197c1a2584d8d62611a0a3c079028d612e0e78318afa755d4be9920eb09301b4035864ab08f127c36d5845a2f2231646286dab0871d8c47c5499908e237413a86dd03725262c20c1b9063e0c52c1fc6c90c1560f63678d1eb0771e4c45d88c111f24d2c32e8348917322e448858398b2657f2c1bd1511f4e059c81258358cd219f41304d1f8842347ac19c6d130630e7c3e8442f885e1b82652c6870d063292c17c4b1305b108422f582b8e362392c14d52324d5609e0468695046560960358065057d608e34a88e4b043407c0b38fa09f333e6480a81672245452e21a84aea2333e8c81081672295413688c904d02c23daa88cc15d02b23f2a7dfcfbf2232404c0b38f969f7f3efc82181611ed13c7e78f8ee102ce3bbac0fc20f05b20de41af546586f25192c0ec41b0ac94abe35892aeb03705847b358198c2a1b7268fc4b1092d343e68f8d0f0c26345aa79c61b1a3111561cd83610ce64c0a222c44508aa19fa1cec39d29e5605ea7b97eeab731a0cadc58158832158ac09c07b013d604610797aeb01f493403c8260b01b1a0c30d9179118a1b72c05c0e501496026331867108b1601e3529232aea35d441af58058d661b72c01cfc92242056482552258732489296ec01f25b960061fc97ff80b6229425457fd80d201b40bf57fb83da0742bfcd2b10ac55fde0739744afeb228c47557f38262046abf8c6432fdf03a40bf51a983f20b228ced1a9207e14248ce57ed80fa0272bf5c6151a195fa6043807908bd5f9e07682c899ef341466e857b19ed5f9614a933f05355f8e00f80bcafc30b94bd583608be319242f8523fac4e192491f57dfafae01bc20581af0be15f7691086730fa123fe3ad86ad0c2a17f447f876cafb71a2411957d98d6e0f2c45c85fea43f17c490f85f4afaf17d4b1381ae8cc3106433088e5269622f49285439a62e13442be9439123d5f5603c80a2af3715d4bcd57d383f6101432557d18d3a1c129d2c6c10e064e949b3545d841a5172be5c8cd11ba178c11386dc83470b5c0d197caaf9f073caba83150c1e0c7c3b657cd8b224feabe5c21303960632be4c68b0e7e178abe3c1cd0319520e20c8569290651a292cc4c524b15f16341861b119a23748bc84310db5526e2c2856929355f0e2c2856d25ad5f06bd595a0af7f186c2559556af7b07ec32557a5921a1964bd257bb841e4882bdcc20b0d3a19fabdbc5850f7a1eec32c86570e2a) (ReplayFast.packedGroup 6 0x1d4c91b4f5da2c646441148f5cb40f4d0c96c85feb40b1844a955a0397220a8c5ab587bb0f60d6ad00c025039a0f82bc2c6632f0967fe3ef92acb3fb440439a552989a254a2cfdc6910e721854afc93f8a3d73f9423691eab3371ce4ccd59f9a3fe47d42348ff0a6631b1401f803908424cc2cb5c6bb32d561963649864a273056489c8469228167de36681cf338e52f2cfac375339167ce3a29236b3e300ec01f8526b3df1aa491959ed85c21cd2cf5c27d255167a620e8564ae970e4cba559e7813e029434e807ab3cb10d4235954eae6300fcb9854738d4e1eca0a9c36b011a054c1b59472b18306e4c605385a70a4ad2999c2df039e53d4a749333062a678e09794e2a8b71064a2d59e1908e09e2cefc36d04060e3cceec6bd1235249e3b08926b3b715a49fc59d98d260ddc3d259d78722218e1b78862a9a3106c9ca93eb08e51efe3a093f0869315f4268892729a20d2448f86590f7d6756268981cb3a710041f159d18ec2162c3df59cf86de219c48a8347868e1c443cf52b58ec64ad2ce6c75f0f7d672e2c18560b357037c16358818f261e7c48a890d310260ea430c861068d550e10399aaa583175c2ea86469237246c96087112a854b06960870b12356726342879eb19b17343c982033199671e306860b07525eca88dc7530baa1e5c335820b042e4c14ace87352fae0efc880504583ea06c27e1cfc3223605648225039a09e05647e64fb99f72056481c55e98e9e57a232bd213261e13442be8657262d4ad635b92b4a90f1ea4a4386dcb1c713442be876128a95e962b78691286d51b6a3685608c9b1934c7197a50f3d667e942860d333e182ace2c7db121d64e63ed9938b387186c3098c689cbf00d472f52538f26494ace0cc05040e2e52cdfc7db26e54c7e361931ea6330ecc1d89318a6d72334be448f386da23cc9a293a6a4a7160c92952eb8b9a4bac4759846a4a7106cc1d8867117a531c38e85649037106c929881b25c248b42b2871d26d557663ae83cb0d6e5762c23c6b1308d66f620283e08d731ae42fd533d8b9a4cf2bd3c69d2f4d4bae3c992eab377198c24856018eb65802cdcc36f14a566de33e8458b36b0d8c9d355d98c265762c61c6bd3185611e30d9846b2db159ccb659b38d8a1242cd8c23501a208c2be2c1df2f9152bebe29438900b049c06b8804a67b1a3c99e4bb397522ecca578bce87af0f5c2485329824a05f49948324858b039416255218eb26354a9095f0b35f532c57759ad8ec229facd5c38d0689620e0a19553041e097ac33c581161160ee1039866a897620c2af5445b076159292bc56d06de495a38bc36f28961c5ca224b2d8c222cb2cd4c6af0f79669e2689604b34b184448859a381da1332cd0c57f27c9610648988cb122a23643ad87370e4e17f4c20876cb33f10140fa864ab20b641434e82b5038e1c04382840f0c8d667634d9314b3371d6c3428615284557ee342985d2bf61e72cccc0dd0175665e35d85810f6d55162be954511f565e620d997889571d6425598d4b32b316430d8c529a2318543088d10b3271534cc8c7490f09663e3678490b31b100c1f1598b875e13f2cc4c0e90591052603f8148b30f163498559858b1e5c12cc1c7530786115cb139258b303130c22b597f8ada050c8785719881e5c62cbec58521e965ee7f8815920e965d62b59974b2f31aeca1c59778d5e50e2cbac695011a222acb9c761263565c62b69394b2df15ec9f8596d8fd251a2cb5c7590f6d63761b195ee917f135c45f558b803a637272fc1d51cbd204640888372b1565a603a80acb2cf092cbbb5965848a58bacb1c03526555e3e06f97632f1e0302cb0c4650aa55146a0e861328a1657e1be993cb2bb106434a808d087e0fcc220595b826649d2cacc0a332a20292cabc0e50591655634d84c30e05654e05197d504360d7aca8c01b00ca042aca7c6e700f554961f79524a5a31ac4968594d8afe4fc2ca5c4b30d8a4c7aa38c21528e162ae3f598aaa72b13442bd93949a975f246a59468888315ac2205949860248c2c6dc6c704160ad4c6d4001a722000494e58dbb1b60a5aca3c91118dd500e34d9402b28b1064472594386d22fbabdbc3912f6d632e2ea98caa62b1e6498a43b787ee0edabf0c2192fc15df6066977c80230fb4008589d8b1e63fac4bc69731391d562ea87548bff1d7c2ff57c78d36625aa5ec795297932963428ca4aa330b84be354d38d1e534a758c4112a310bce3a48eb0830f061c1795941a4ce01c401c8492ad3f0494b4f54278e76509ab61c02b2d8564fe033864ab27b1a9c908593b8b221f22a01c4c30e09197645d88c111f24d2c32e83468ea31d44a01593380da64cac9cc6c32c1964de3ea87db18e564d63ed8c4ab2670194266592f8fb664ba597cb2f0c2a2ccac3ec58f30f964c6633861b18e964be2c8890ea55f1a1c957592d84160ad414b592baba630fac94cd4b0f39649e15a9778b24b0e941e254d1a45a4b84a6856398ea658e2c91c6c50929648635786daabbb5774154589d8d826272c8fc6910d16296aaf3c70308b2183caf3544d8ea64fdc1e1860f289a13f2a59c6c529654e460919390b23b1d5c27e83c13219646e3079778a9a353442b25919830a5e02c8bc67108c164563c986bd040e2392c89c7510f61644645a8830b21f1e4c101868911c9128e25184a52539))) (q (ReplayFast.packedGroup 6 0xf1495085b90b66319c4d689ab186a3a746fb8ec92c860ecc09398c4a54319b433287010b7e1c0a725c7230f0e1bdc3c242af83c60354157478382ae1c8c3078e4b25421f8c3c156378cee199412d8bef27374e6c5b055d7889a0f12aeac5d50bb607c49b281b0ab63175c2ec851507c553b6b828e429c4737f42ef8e22a46b1cc415a82bb04963cac6868314812f4b5433285d92b62025c91a539b86e64e6a428c91310a21cfc1b9819705e14b4639787232547159c27e44c78baa176420384c72769392e307866502ae19b472587010e061cbc2ea85d90e46655426485b30b7250f2725ce4b2543175463385d718de184c63c4e4b935e055c30787e30cda199437f937f01da4ed2721c7310bae176c18b88fd2a8d346eb3e8dd49a1b19dc332825d056a0e8266cc7630bf92dbec9485e091ff0354994477d9d463a4c2198d3c8a0323b43f488ef10fe1cbc391873f28d217842b3998a82af055c18f8c750baa175c2ed9a450a020cc41968641347231e454981b11c2a2a4c5b085d718de1d6c2ea8c670e761ab43419a450cda19dc47f95d703720a741518229173a351cb6982968a0331d4d2289ab135a26bc2ea8c6702ae5a1c5f78b6f152631ecd1c8765066a14043bd877d1c2a3b240ca8d0d15e6390c68d93b52cd2550466c4d1bb48a346c2008eba9c871cbcd1785231bee0c2cd0e4d1bb48a3b241fc84ff135626b41ff83d32d0631142db84a11bee049ca764d0db48a3b242eb8c6f0d5a17546338c510ec6343475685fb26762354cb696829a1b31442838d9729c6373a66cc7310e52175c3918069018a58dc6fb812729da4e2427f965927ba167475685031da9140663a9a451db631d40ab8b6f152668e43b285d518ce2fbc34185d7283e1dfc1f4840f080a33640ca8d0d152631ec5f78c0d06d20b342ea8c670e8626ac4d685d718de0e147349a251cde39cc3c685cb1bbe159c06b81270f4a53b44898501308534360ab85d50bae507c202840f1a2a31d45b78a9334721dfc19a8c7b18ce2fbc3a18683348a31bc39786770e62294c0bf83750b96159c3d2891511b249c41b094f506162e742918c510ec6366435c85071b8133660ab96871c2d2dbe5f79687348a175463385d716c2065c70a86410ef6385a0abcd1b02ae2dba66ace171c8608a46a44b6f8bae1754cc9864082af346c68a8cd90bae175432087652c7a31d43bc8b6f0fbe16cc2db81571c7638cc6ec8e390252035c1fc85391162335432281d303ea07bc6ff8e190056658a66ac59d0b661f7c307866d0cea10142488cd482af16dc2d98157254203542b3860f0baa175c6338c6f18f61a0c39f86ad28d2245446688dd2f92178436d818f03ba0fcc72589ad024a3432950cde91bb637b41fc81e310bd055e2db859d0c1e0ba4b368156a41707bc7954e4b9c02394c6ed8e510056049c1fc853911624cac01b80351c9e386c0f7926682af0ba42b386770baa19942eb8c6718de31ec341873f0d5a51a448a8917119a237440b94d30bc21b6c5b080d907e6096c12e83630116294c1c28af302ae376c72b81631c960d3c6d44157935a3434092815696df346c5b785d70baa1f7c3204d158baa175c03480670c892dbe2eb85d51a3619043bc860f0e62176c3918d15208a31ec5b78c6716c21cfcb4183af0bc221fc489922b274e2fbc1b183029a3b12c43014d1598f631d468d8cd90bae175432087790e5e1c8c3428c6709fa1cfc30786770baa19942eb83af08161784322887f03ea244ccda825a9a1b319c4d597c5254533ae2eb85d9337933662eb85d51a3619043078c750cda19d43978723053a07e49cb9a3500d2103c202840b08220b2424a8785152613f466ac72f0baa175c2b3859d0a8e33646868d1519aa482c67586852fe933669508d1d19b21cfc96852a18d061ab436e88ef11da4ae43f4946919be244467c4d1b98ea1c8c68d8783346d346e63a95d5344e68ec39785d70e466904bf59a471a36396c70a8ec9347e39042b984fd075e04a40ef802b0d0631bc4d68b6118f21ab41538197308a0c941fc92a0b47f31d4d1d8573053a175c63a9a412fd6691c397872318de31e4356998b30195faed209a272baa0e0c63a866d0cea17542de85af0b72168cd249a3f092e692cbf58cd51d763b542358d70b49719b433a84970bae346c75d8ed51ae211ac6225a498bae5a94d238d1b1cb6385475d8e4103c6035c5b09643032e4ca2d23c5d518cd69162ea85d718ce18446375a43973a0a8c5b05a4198ea1f7cd1d5a3fb4660b0268dc61b0c22346abf5c5d50bae5fac6895a3d8db2390aaeacc750baa176caea81b5152668eed119a398fca68de2ea85d718ce31bc30898cab44f2a4cd139a230fc968d606f82c734671cc41428281062968c607993d6abab1c8c1808665344e688caea5a2f8e5e16ac2de851eb45b17542ed8245345707c40d856a59bee5a946ec5a238e46688ad14c3130531689e39187830baa3b6cc988c78abab57543f25a25ac6e49aad11c54d0f0d68869429546b43f383c2ef8e98b43b3a3cd0dc15f1ae2373cb56c0fb2d5968662088644b42f35c4747826f1c8112e6336867500da12e408d83d3092968561cd9a10a2c717548b1483f840220fad09c40f258153ae2a194eab42316443e65a0f8d8e4f2ad06d093341705347875a098832106c612516389ae) (q (ReplayFast.packedGroup 6 0x299a69dcdb71d063a647328e9f1aca144c74d816101ea19d43328e9508b267949b145139b6e03d474f8d651d2e3a0c74c86750cca16942d085131bc611646c38e6502b25aac69d8e9f1aca3a5c7418e990b42144474a87831d2611a4aa74e9f80725f146db4e9d880656c274bd6831d07685c2ea85d70bb213bc74b8e8307d20fe41fe83ef1d2a3a7474985b307c212ec320941f33253a0e6db84ef1d2e68ac6b29a291d3e167474d99b5344e69146c3803b2c8234ec2988e832e29691674d9a271d2e66d4d20c5311156203c08a5a3f8e5e68ee01d803f0a4552b601c94ac9ccb053c0a68e651a765b941c19640b47309741c45363ad5634ea28cc51926c568debfa8cd0b46b03cc96a56938baa175cb495a31ab6213f2d17c14d023e05e2d15c0392f89674e2eb85d933a568a609384ef1d2d66d674d84ff336a5c146c35a2782ba05846c38d652d5b00ecb565a17b42e378ad12c1eb05023caad0ec2852849686e3d58386b42f16dc74f59cb81c649aacdec0dd24d566e609c97ee8eff07ec3bf9a12b36b13fc2eb85d90a0a142474b998d1d25662e01a81db0fe165b612582c0b2c707e437c8644ae2b01d42eb85d92dbe5c5474a846508da5d6c749594398a6065c5ab59298cda19dcd14920ab18b032406a8d5ab08707bcd0957f58c26184463857eb80d605fabe4c0dd2cad5f162ed85d900fe03d401351a99a2a46a2ba1c7310baa176c39183032a3668c2724cddb2c8239229e7c54d279d5a6e39f996ead2f690c63a5555aaaa3a8aa76d4ed1bc959fe2328602acfb07dc33a866508be03949435541aa820ff41fd8eb2aa835504764563787e20fbc76444498baa176422455559d7617e471354ed9bae17e46fb4e2f9c5e3b6aa4fce930bbe3822717ce2f0bf23abaa0ec1f72fcd4f6e76d8e9f0bbe385a9cfcd1b1bed4e6e60699b918f54dc693792d18ae259fa703c77b03f617542eb8723283e4e4c70352a3adee027291ac411120307e496048518baa176cd1547839a7610d474a43978cea175433285d92d32117c1e24157872e574c0ab4397872e48d40fd88512a6a21441b18c7b0baa319c34589af246a0e5c3c181570cda199419883350c7a1dec5f79371053a0af415c8b61173a065ca698201273d214663d89af0baa319c91a839702ae2404b4b8331066a18f45f78851057a4e6a428c39712020cc45f792350ef61dfc4d781572d2e31ec2ea8c67063e19b433b86650e0a096c2638b6110a24b44a4f490198f61754633873f0d16175c6378397246a07ec18f872f0e4631e43238d0d0822507448087e925461e7291ac397246a1e0cb728dcea46b1e0c33b87311d0248d49ed968f06be31ecca18c0ca7b71e0c1cb96871c2a3a0433b866527b548d63c18e81072e19dc33282fd18f6385491a93db9a8e09841168b60a46b26bc33b87312c820d7ccdc8c0c9a1b17542eb81fb1a19381e33686650e061dec3824dff9a7239942198e6e9a1b102c32344b99a5a37641148dd4872f2bcc1cb95470e620c5c9ed8dff0972381c1c1878302ae48d41c383a11a1a0a3cb20942d9aee353c0ac8d9c872f4f6c6ff84b9070619dc3328af3072e37546ec8d9d2c820974696822916c10e5e52993db0e6250b4b82853b02ea05dc1c180f325aa0ba44d589ad1bfe12e470387830cda19dc33285d70bb653b412e8b61070e55541a7807f062a0e5c14c956f83de0742aaacda11b4e08a469454edae0a13fc2ec964100ee369c6d48dc11a9e078c94e816107de0fe46e58dbb2aaa36f2a16d3db0972381c3c183852c6248d639885d70bb60c5caa3834f073207440f78dce9c0f1cc42ea87230606319cb1b8c7a89734f6c72184b90e461cc418196308973390c25c8e0706f258c2703c15709724f6c91a44b9870e390c6ff93db07061e0c0ab87310972381c1a78315270307ac7954e0781e6609433b87310baa17641b08e0727024f5ca8a934f00de07e4c4d8df71a8e3b441e296431d3a10dc53253818cea0394c0597431b9d381e07984ef09ee381c9c0857130154e062eb85db11fa1b549eb9515269e074c0fc84651bee38b47648035285a12ec75d44b9a9ea390c07d815734664e0415c956f097253b463d566982524a72a76c5d518ce2bcc6228c5d16c2294c39f841b0b0615b42b09321a55667626ffcdff1c8604b4bf752a1852e0e82747c06902fd37fe9ed81570cda19d42ea85d71bfe3a3c95085bd0b7e16ac2db87e303de4c843239a2f0922102c6738e071d8a38fc75c8ecf1cae3a6c754812903c610c406c96ea9d1f37fc0ab87e30e620c640968157254205fc0348067258137fe1c181570cda1cc4332870501d637fcb3783189bff199433687010e0a103c2ea85d70e4637fc0f7813b0f0a191a6ffc66d0baa19942eb87050e02103c07581ef0c7a191a436c1df03c637fa1cbc21f1cb6390470a8df71d1e04949398229343621546a3886d2da6685c1cb53db87061e0c0ab93db2d3659b4b3453db831e0e0c3c181570e6217542ed8723060259f472181f1025603cc0d895d525aa0ad4795831529da0e849ed807f097231ec63397c9118e4c3c5798a5318ba31142b6969d8836672ab3ec7310602063c1c1878302ae19dc2ea85db2cd24114b4e835f0baa319c63d8c0d2f9221fc48999b9274d59a633685d50cca176472d87010e063904caa84c903c6) (ReplayFast.packedGroup 6 0x19b405384950baa176428984eb08160f1441683970ae23a4a1cbc513081617542eb8645127a17641e2860f0cea4cb4b689621072e159c7f4482d814e19b433b81f903de38dc712829704da286a275c0a70cda19d427584951d5a19b42ea86650bae24ea275c66d0cea175c74a44538812029c289866d0cea175433285d7078e13ac4168453196a125475d893b94da24ec5354cb58266202e075817e8f07330c39784f30b52147a280c83b1015114e1e3840b0f06031c06584531cca2da469944538baa176420583c5014e19b433a84951a7e114c749893d2da207e40f785011c7209b471348078dee35223c1c5d90baa102c1e283c7014e32d43c1880700ea46aa403c0a7078e1e0c65a85d50bb2102c1e2842d0162201c4328091235714048d4c5d50bae1c8c2df84c30b761904a0f87848a0317542ec840b078a19b433a8677092a34fc229893d1d26286c28096d08f07102c3c14cb5881609949058cb51c4e09b43c18e3896d317542eb8b689d2f500ca0f4cb58baa176420583c5098632d26f0c3ef2ef532d62ea840b0bae1c8c320941f09e616fc3c2482d8baa175c2ec8de9080e39941e28d2d085a00a403a80c701221ffc3fd899b01620994416920b1bae09b46ec8b698df64e5a416cdf7038213cc6f641c187e220dc01897711bb65a046ea81e12f2a35ec185830d1bc207046eb44eb878e1024053866d0cea127424a882d16d2144c6f784eb078e17542ec8a6b1d2e32d4307840b2d323fa65b78a729d2f37b41e3872f1af6148c2838a66996b175c53685d514d61c8c6fb94ed0c2629c4186878696d320b433a83c70cda029c24e84950812144c27b8b69196a3a5c29d8a669d2f29a4767857f13f132d676783c70e5e3b0428f850314cd20b61e383ed081232d42b38675078e19b4053849d092a144c2ea86650bae17645358a6d105a117c1e28a55081610d46a3893b8c22184c5378a710fc61bfa416c5130ace19d41e3866d014e127424a83ed019a00c40718e9714d23fa4749893d127613cc4168dc09fd329540528569152629ca416c0e3085a0f0425496d11142074c41687f32f2a04a46bb8da92c625a042ad927705d20bec6d08da71b4636bc113951c9d2f19d41e3866d014e125474b4cb58cea19b4053849d092a367465a8e97927a590265ac0cd1a5a01d421a88e3012114060f78296881314046ce85010a2632fc27b84088ab33b6cd1e8ebc8813175c74b8603196a101c2048fe90b5636ec6de8dcb08d215627f4c6650cea117c39187ad1b7636f46e28469115d32d633a85d50cca17641e2845f0b76175c74b86030062029c65a806103a64f5c0798dc11a5236ec6bb83ef0052031c74fc1231d37141c94e4cb58cca19d42ea85d9078a117c07585d71d2e180c9be8cb5006237046948dbb1b8a35dc1f78029018e054409185071b5e0bec1808da91b423a660ef929c9d271cbc2ea85d900da01ac02f806502763a4c1e24e978cea19b40538e97092a16a424d4e978cea175433285d907fe0f14258845e9d2b180c99d858f092d3a4ec8e8cb4997f038cb2b4cb5878204ccb7c810a96d316ac76948af915e32242b68c7e915f15ac2b78cca8ab31cbc28f86750cda029c24a85d50cca175c6e08dbb1b7a371428180cd196e32e465a856b0ada15642e08fe92efa32fc006889d152651843f0899b16d2055c65d80b10d1e080435788af2efd3a0e2d58ebc9ccb17542ec84072bad378e09d925a9b6f3b3c75385091b1d362669d8d879d7211a47544b6f8e7e1a2c5b74d65ac8a331666285030a0a3622662cea50a123632661c12d29c5260601d80fb2c7d1e0e2ea85d70e4607e49cb89010df24e4c02f97ee8a03029c289866d0cea175433285d90e4613cc07a84f70a021e0c6618ded1bde37a44c092d52c825fa469683c502a210d420583ff1bbe37dc24a8de52dca11a46ed87870ed2321a4c0cde91bda029c3368675007600fcd1f8d7b092a26046f24cc389ee19d42ea86650bb204ccbfe83c524b6117a3c1c4f709e600c42ea85d70bb2101c1e2842d089a1e0c3018cc31d8a3b3c6a28df31d5200a403a80c702a204cc1f78e7b24ea5b941808e571c2204a40ef87f300b61ffc45a96cb012638fc10f84c30b7e14e48d491aa998716a42d38df88f0717542ec840709620f12280c51309ee14046f787830b7e3b4a3c1c5790cea13dc053866d0bae125c3018d3b09e61cbc2bc85d70c06147c07a85d50cca17646f78ec11d4e04cc2819275196e32e44e192d52fd20f142058ed10c2632f41989a228a0314049d896408a0315e42b3851309e6175433285d70bb21e0c24e8407078a60bc26186032eba14046f68de508da140c65a8cb7197232ec2b686830d5a32fcc22975f197914062bc975d093a19b42ea86650bae1c8c2df968d0f92055c4bf856d1aca331c6628cc30d061ab430885010db535962368eae8f0715e433a85670a2613cc053866d0cca175c24b845f0c0634ec39785790bae144c301851f0f0534ee235846d1d451e0e61c86650ad615b463e8c890afa51840ab45138cda19d43328e831d323a5c74f8d651b6e03d42898e9b1a76378c2dd85bd0a764ab474a8459092e1f2423596ab02ae1e0c4bf8c7f0ada295269dc66d0a263a5c69d85b90f92055c6db8e831d32399433a8e9b1d3e359429d99d31d26126c2368a690afa))))) (q (q (q (ReplayFast.packedGroup 6 0x19d422f932b0fe222c443285390eca2474494892b2d6254d4224492b8eca035c0b9967b0b86172c36a87db25d211942cb49299d4e34f40a684352d252476d1589291d4e34f448e8d66925313fc28394e31a4e363c6a6891d829a3a5230cc5130baa176433285190cea117c1e283ff08160fa40e08eb31a7e3aec75181270052033c01b861f0c324a7230fc1e703c23944b408e0a8c3313fc28397051b1514660e085131cca146406280d701aa29ac75a8e39007201dc96a92971cde053c30c8e651d7600e403b92d52e123994391810507824f3cb3e87872cf518660fc8105265914665f385131cca070433686750a3268ac4c09641007e68fcb448495085a247430c8d71106e13ac4e14619807e26048d59541125224bc30c88a5116a12bc7598ea31b16141c2984619805e175430f86130c3224ac02d461f805e17542eb89e1125a187c02d492f8baa175c30d861513c124a601f89812356550449488a5116a14e47598d6b1d4a11a425449298cea19b401f8495007a00bc4c091ab2a8219942eb89450e0633a402d8929125e24b47f49554928b26048d585d50bb6546ccb393991ca6016c0a7802b1c092476d1f803f007a17542eb8949128a2504a9e9555106e184c308891c8a33144c7328be72a82070428c96812726567cb188dcf0bae37046d08d7700560784019929d09fe141c99d8dbaa72714640e082fb28a2199428c96810a2639945f39541038219b49c987031b9e37046d08127005607849cb8da3344a353c0189388a72f00ac9cb539397ce4e4c6e75397806a4e229c9c74b2cf536a601d9a348a332f9c39187870a3236a4b4281c10a26399433687310baa19942ed8723272536a628c8be70a2639940e0866d0e62175433285db0e4636a49c9c6d50e06546c181824b301610b49c94da98a3207047498be70e461e1c2898e652a82373c6e08dbd1b8a36a4224814f03ce31c46d786d90602369c6d09297005601dcb508d4e8a3307047498be70e461e1c9cb85131cca55042ea85db2c62042c9e796850a3206d412894519b8a053c6d753cf8036399433686770baa19942ed8703279e4a5ca8d962b078249329e7c01b002e19b433287032c56039415d8070a72f144c7328be72a821cbc2ea85db0bb201b4035805f00ca04741e2991d020a10b4b18926f2d1e06cc28c8dcf0e461e1c0e0967b0daa4e4e6e08dbd0892247228cc1c102e659642248dc11b4214646bb4e539d82383c28c8d8e97cf17542ec851308160f140e081730bae394c5f34d0d87f212a49b4853097cf070468685d50bb2144c20583c5085a39945f38ea327260184b208dba97cf34342ea85130816070473281730bae4e5c9608be70c894e5e1f78037024e01840e981f52c823684015929d09fe141cb828d76a72717542eb92c10c8a1d9436a891c9a1b144c20581c11cca05cc68696411b81394e301987d26753436030965b25822f9e3f185ca898f102c2ea85d7283e131c68642af8baa175c706822917ce394c15783290daa1d943204be78bae2f9c7654825904a0aa28d4cd3b1a8e35046978127235102d60e080c90bae144c20396752676496c8d596791cca34ec05a8d471a82349c69e8d2f0a0e46a60f0929c816b144c7328d3b038203242ea85d9080e0f14216866d0bb601d4b9c87ff0ff61fcc4cd81d32732347401e8265004e01c405680ed016a056443683091b013a6e2eb8513080e59d499d925b2cf217542ec83c5085a39940e085db2d0234ec74d803901c268ac013928700e6074c0fb91a926c703540678d32a35346ac8d4525bac6e3a941fe8eaca357049c08f8d8ca3531fc443280911a513a6e69d96791ae235ac6ab8d251a9a359c1fe812703c2033c74d4fe98db2356c2348e369c4b00dc01a8e249e571ceca284e95886a5ce2749c1271b0f04947294d3b805600a46974d1d83a63cac9cc4a6b81ae5a9a50dc7310bae176c0e8828f062d20de76496af1d5911266e08dcf0ed236a20e0c513038213dcb2b85d50bb201a422441c1838220dc6a9493b8baa175ccb14901b44a1cc418e4837b4563672416c1fb250d1e0e180966c88930f1433a866501d6587a204c47d0c050e5e33685d50cca175c32089010e0907062898409072e11240e045358d066112224c513089214d427b86650cea17542ec83c5197e117a29ac5d708ca180c69d8d870cda199420584eb0a6a59ec2d586fe8a6b16ac9d644eb9d7611a475644498a2639942eb84650c06029c224803b01e61e0c9eb44498a2613cc2eb84650c061cbc29185d50bb2101c1e2849d0cda199439185a91aca16fcb4684c323524f3c3e481570d761122229ce2f1399112653c8a8114fa29fc34598448383175c23286030e5e17542ec8de508d237a42038e65078a34b42168029018e5ce43ff8e6b09e637b41f781c11af6148c2839795024629ec0e985350c321d949608df6838320dc69680c7005200c405381c11bee2da4c948dd91bae09b40eb81bb1bc206046ed96811ba90e5e204851308a60e5c6f284490baa17641ff83c5007e13acb208d9c89d719d433284f708bd11262ea85d909d637921cbc5130baa19942eb85d9072e101c2248e65078a20b4c1785bf098646a45368a6b279e5fd4756482d8baa1764275c407078a175c68e4397814e144c33686750bae3a54053866d0cea175424a8a6b0cea) (ReplayFast.packedGroup 6 0x37cd0e40979d92078470640958a2613dc04a81c1012e00a4067814d02963b046e28e77024e68acb728d6d1caa00c405a8ed107fa05f63b481e70fe902d60e08095029a144c0be84071b8a68ac6b68075029639dcb728e55019e17542ec83c5085a2da43fe87831c7a38ac4368e0f04da08a4aee96ca812f0254289817d080e17542ec83c50a3207042eb85db1a82350c093814f1a5234e4d1580f52dca349469a8031019202d45b487fd0f06025c6998d311a7621b4030806b04da009c93a807305d20abc3b287f506560fbc42a8d3d1336180c23280b0855f17542eb88070c8102d669a8d410baa175c3918d470f0e0ff43b481e70fea130c4f697f513cd025e2ea85d70fe24b0204ac51302fa101c2ea85d9078a14640e087310bae176c1578095016a1314263885f019e025c1c188fd03d64a1c038812b062d0e0e4118e40812f144c0be84070baa17641e282af123a02d40e08097024e14642eb84c710be00a41c1840910021fec29c938a8707070428c817d0baa17642898407078a025c15780b5098e217c014891d024e496c71284490fe61ffc3fd40b5855e05f401d801700be0e0c74d968101691fee15781c1012e049c2ea85d90a2605f420383c5085a14642eb84c710be1fec048933b00e659d408c92d4923b1cbc2ea85db03a64e6467496810366390c01d80ed32391fee01480912e72002c6b88d592d7e359a224c2af0382025c09385d50bb2144c0be8407078a10b439785190bb600e407084c710be033c22481d3273264740d944c78e461fea04ac2af0382025c09385d50bb2144c0be8407078a10b439185190bae035430c84c700720384204925b012a3894224885f0ff74ed43c34449b45600a43f987ef0ffe0244039800b2b36368a04ac2af0bae144c0be84c70812496c2039a2b0c32070406a8097024e17542ec83c5085a1464224885f012a00dc4a18947129a184c75640958baa025410f8229250a3682263c51302fa101c15786190382035404b81270baa17641e2842d0a32131c400844910be14e43fd485f9a8e208e261967a88931c8c3c38335089120062ea85d9080e0f142eb80370062250c4a38d671ae2184430184b3129514e61fe85391ae11fee01485d50fe602543ff821f04525ce49428d568c3307940ee81e31c2a5a0472d45398baa17642898407078a10b40e085d724b60ff4301847908ca14e476a44c78382035414e82af012e049c2ea85d90a2605f420383c5085a14646749665098e00a430c8e2d1ab20ff4c364619838214640be85d50bb2144c20383c5012e0abc26380292cca0a7467480d5024e10b430c8d7107fa4e2230cc0290bae5ce413687ff0ff61fcc4cd925b2cfe552a263c6770cda0a7414b85d50bae351c6928d3104da287c51086110986288a157c1c1012e144c0be84070a3219b433b8b6926c61ff44118297055e34c469288011a650abeb328513080e2da40e081270baa17641e2842d0bae00a430c8e191ab65ce415787ff10ca131c4108e3302f207646f081611c6e38fc23c860290471ff42038b690e5e1c8c2ea85d9078a19dc39886650bae00e407084093456131c18c96312e0a647428f81f52f5a097418194f5070e169c3d647fd807a217a30cc1c1024e17542ec8513080e0f1421686191ab21ff4b9c46198cee19b4289840716d20a5c0eb8619100309b450c46198baa17642898407078a070439882af098e357418c963105d24ca2157c4c32cb5025e2ea85d90a2605f420383c5085a146433686771a82208c3ff880110b2213c30c8b691c760abc6b58097007a4f24498826d1c510abe0be8513080e18642ea85d9078a10b428c8d411046200442787ff10b200e404bc17d0a26101c5b48e3b10be38a40eb81c10a32350439885d50bb6131c7498319055e58c4079812b208a1e0c04b485f880e17542eb984303de131c3f8ce4b0c891866289817d080e17542ec83c5085a14646a081c1019e208c432861900523b243f8925b2a7a38a442f998a90475ce4411485f9a8219dc33285d72b3e3a4c17d968104c239cc706822d14211fc60be85191a8218647648ea5038217542ec8513080e0f1421687f1104735acd158dc08fe3033c01485d70bb65ce43ff87fb13361fc40e8826532d2057c0ac8e8d062636323f8c1d303da3a4cabb46198baa17642898407078a10b40e085d70c06102423c84651ad63b1429cc1612a9d112633686770bae176c0f681d124ee0c24076944882fb14640e081730a2619d42ea86650bae176422f83c5081618640be8ec91d82350421a814d14ba296cb4985cb0c2229843f18a5e82fb070430c80d70a2617542ec86650a3219d422f83c507fe102c1f4806d024e112429888b11cd6208c29c817d0fe205340a78d3d1a5234e401b9275060246a23f8cd431d4e00a40a580371b8a39dc99596e503ce39520bec0d702f914e60e080d70a2617542ec86650cea117c1e2840b00c6590c0be44498382186428985d50bb2199428c867508be0f141ff840b07d201bc03684ff08925c1441b44498cca19d422f87230892079c0f085390fe21e1c72a814d086a5a4c53047f1ad024e647048507061a35f229ccd2f2d0234d2224c6650cea117c29c85d50bb611240148d3b2d0206cc69a82e90ed2217a29cc0372cf23a9c69e89292c6205343a5894c889313fc09380d70cca)) (q (ReplayFast.packedGroup 6 0x179c81a822912ee25cc42f85df20ce112c82f45e781be5532161c0bf2b220b0c34b86070bce419c01a902f0a8a02fc1618697250a40ac0498ef7086625bc4da82290bbe40d437790728bcf00d48178545017e0b0c34b92852056024c77b959108021bd43769925206a41cc82f82290bbe25ca161c0311eee5644161906701c220e2161c2c320e6217c41142c38c8a15140498ef7005e02fc0188f77006a40bc0f785e70bd2417c815843312de08a481a80df0585208e2a280931dee25dc4dd808d129519162a280931dee00d48179591250a0524815907310be278c4dd85df110e649482f454581263bdc05f8035205e5644354869d0d46052483985450802221c833885f1375151605f86a30d3a1aa40188f772b22649482f854520ce03844114545ab2200d481780bf0d3a1a8c0a490730d52024c77b885f086626ea049c02f017e00c47bb8035205e5644b29847d20ce024c35482550d3a1a8c815814920e6217c44189e2829307bc20286050c89024e01896d31eed00be0188f77005e3bdc06d8092805f00bc10f814900623ddc01a902f050240d4114902b01430c04b174093805e087c018936d1eed00be0a480bf00623ddc0178ef701b601dc12b8825014100be0188f77006a40bc140903504ca001402080450552212443280932b22221c01a902f038e073c0e580311eee00bc46d906701c211f403883e107ca151400f952c91b710d4219906f09ee417a443c40107fe419c219905e829300d481781c7039e00c47bb828f3162402407a8148904b00d481781cf306602fc01b86a912f2681c4ba417b904a05ea441c5df0c0f417c145c3ff324902fe0188f77006a40bcac88d951b2602fc034860705160a4405b88830cfd181e44380311eee02fc0338069006a40bcac88d951b260a24d0081d10c0e020c061488780623ddc05f80df01c2419c0338035205e5644339818903a21814839870310be267a05fc0311eee00d481795911b2a364c44380bf091a4aa242fc85f0db240d205fc0bf003e007404080830c0e61841f0488780623ddc01a902f2b2236546c9828b27c20a2405e4883ad9255d49e8485f8daa00d481780311eee0a040f599aa90731004411c47d09992056033806b2cee0272403cb9d10030e445be47fd8f2a1e641c2453989ca13d439a452783c623fa28cc23d28bd131e3b49324809f013c09980c502fd013e1578d9d009e0abc04a83af0baa175c2ed84c71bd203d4b1f8383007a00fc6a980cb1bb2546c204939f29da2782263c2af018a033406c8d531bb2687448043838bb61764a56404f8706034406380d3055e02541d786750cca175c02784c70a3216ecce985ad0b4235ec6a98dd91bca37bc6f98409344a142421b94ed08c2323228cc0d3055e1462263c5190e5e16ec2d08d53098e149a28ccde90b7a3af2027c38301a60abc397804f0a4614842c784491d0637a2027c38301a2031c1578095075e1cbc39185190a722004403804f0ffa35ea403c0950bae37b46b58e3b0b5216d42049a251aca3b04a9e84371919200604a83af0cea199423085b50b6637e2027c0d1018e0abc0278053012a20046a98dd91bca1024d1283a30a0e53b46ba83d0900302541d7872f0e461ff62da84fc8a7314641c180c701a60abc33686751bd235a43fd859f092214e23fdc095075e5a0a29cc0c5280236f228cc383018e034cce98d69345636f21c1c5191a7e03341c14519855e34b4289c5b5012a0ebc39787230b7613f2157c0cf01920abc1c1cd25345634a2157c38314d601dc6d48383055e29acd1280c50e620c7403b95308707176c15785d52a36032404a85d708120e0c6b88d570bbe1464289853911fa1fec4c08d4e8ff7358c6b58d670e5e17546a685230a0e056c588453981920e0c28985191ace025415784091ae2176c2ea951b1aae177c0298051018a175c3918d590bf214e43fd8d090c461e0446d86fd1056507410f97928ff707dc33686770eca35cc37e941d058e2a4c14d839f0fc914e66b58d710baa175c39187871aba1da4684451381920e0c28c8d67012a0abc2048d710bb61754a8d8d570bbe03142eb840d0ff614e46ac85f913c2144a3fdc40d012a03241c185191ace0e8c15784091ae2176c2ea951b1aae177c02980c5007604c403881eb1ab217e43f8887d07711fc60c0805129f914e601e85128a330abc062872f33a6100422484790a3214e42d685208a73031406482af070602542048d710bb61754a8d8d570bbe674c200844908f2146422784ff009e014c02895b11ad614c409580f3021622ccbcf82e9105e087c0cf4519807e02541d7872f0e4668c439785210a274d8472144c788fa11221c1c383007259021c1c077055e0e0c99f44498bae1764bad4383870601dc1578409089236a46cb44498bb60abc2ea951b00ee119423f847d018a689404a866d0cee1cc42eb8da31b4236ecb6e81812a6217e444387d106c236cc602883b02ae0e3cabc4409881e2da21c1c38302ba552423f8dca870701dc01c92d5018a0e0c05f846508fe11f4078804f021e014c4098883012a372cb838dba879b0e8c1e643838bb60abc2ea951b00ee00e496a9a2500a209941c188151076368cb9a8da0870703c4027810e865720e408742af81aa4d8cc6280392c82369a04ac51309e602520e0c5d50bb633a4a8d9398816b) (q (ReplayFast.packedGroup 6 0x15fc2c18c3d338a31acc1987d927821f3465c8ba519ae0e2c1cd85430d0a3014a6295ad17e130f61ee8583039215e4c198dfb26061b3c61e4dfb8e7230145ca99c1071a0f5452543dd95d607262bc98330d92515cac7930307164f449f081c90afe2af456a87d9040e2bbc39c89f507ab15b46fd41c9b0ca515cac783dd07161b2498185d730662e3c5ff99350d0a56b45f1892b09b6563cc32945707ba1b249818bff0fb2313439c85d730662e3c1c599350d0a56b45f1892b099e09e461382d70d661f6c0e4983f0c1a0f5498997bd25ef5c1418c42798832676c2b4960683930f741c595ad17c606e40e681c904f212dc25e990c84f34bf41038497014e09e442399cf14890f7697b83dd31fa137c0e683130a4a4bf42dc9458a7c34f442bc945727c215fc3ea98ff189d4f462bc945727a24f842c187d518854f863ea8af0a7a315e4ac7838b28ae1b24981983327a24f845718abd0fb21f6c5778aed0e721a14c40836f13e94f862bc86c92606563c9e8838b28ae175cc1987970afe160c61b8b8d0fb630fc34295ad1a6a2f829e8cbfd0b062b529b3c1e930bd18b60e4862d26cd4f3e1519804a76f1e44ca253a988460eb24b8d305075924fe49f837712e14e8620c9438a72f1d242a687d90f090cde19b9286a68b039c26652d9a68a6722220c6950881244648892d925a54e4ec819782a71718ccb665383a52649ba9b6c36f2a854d8e2b9837ea6bf1a8c1078379303e06b44c1980ea69b1e640a1502f8d7a40ba994c54d264b1f8ca6253018ad2291a4f7c56f0ad6316a4e3c9dd13aa271c45c89eea5eb3d1c114915ca5d70d3c1c252e98e7e4e0a172c72d05ce0b9410794b2a4fb1b4436481d0a4b710349a65229a76e05940af9026a437048408751a98246141c2348d0ca22711ac8895155998644de26b95a6a227059c254921b2e2d20161fc8804868f1a4c1a35111819e68ba833c57b29a10d263b0834890370e3440d4e5f8056397a831c683308d417e39d95d8a05f1d84aa2502b8f2260ea80ec69d31b5392e3628e4a94d7127c5354fe98f3251c2400c39310013c9633899c69def176ccf64ed98e8267d2760c56b32b938a639c95fa938b1cec714426381c2098a1e6c3eb07990c0e16c8302885310a44e2485f8732217a752c1d52e693a8626999e89d3715d4c034e95818e65a26b9c4d71ae500be019802e9d271d5caae4e8d8d36579a741c757284d39de3c9982a9ccb1a0cbe54e5383ba5b0a728d76f0281392e21098889c830e44a4d4e3b872663a271cc73b2bb538de39d95b89c531d64bdf40038246000a710c02d2dd538663ab92929c1f1c94ae44d2f8d0e5d823c5c41103f21e2a4bcd6df1c4234ba048c30132c900360f19632800b10cc00387ff0122001400689789c1b1d5cb634e09848e5dda516ca2d2262454c0b58fa8945b28b48e8815f1fe128b60b181611fb50dce1bb8373145934ce699837706ea2d2a6fdc36f27dd37861cf86d1297d22a61e184db260a4b7c04c84608a17134428594b7113222a26ddc37b2449368e35292789b43488c6304d95a51214e26c9d0711fda05648a74d8fb1aa4ea48bc4d8d82be059480e4d8b886644da6bec56f27f135d61bd96349ae700fc01d853f0a45358e3ac95e53169356e831846920cd35660af815b1eed353e20583c30c8d353625893fd09265cdcac0434784060db41a34d3db2964ebc0fc84b30d361b14210989b08b203941d7809525ea4c5415f4d3b891e121c33f40ff825e03fcaac4d3585ae5352681c62d274126064c08aa71a0615ac6574981930215bc2b48a8a9a67544c5144d318052034c3fb4d2f82c205e2693c4d71bf534963cc82d92c21340603480670c9133a63ae86b10796185446bc5fb11ae11ba646c7590ebe34025f3c5872a412da6268857b0ada5812134cae515da1ac45708417093e1a1c5b48af30f1e161cae092d315d6248c48f889911ba4b8458886cd157a09a447287190aca2b9a5b4cae50faa1f645788aef0e7265bc5734b118d62237444c849f289d29ae20b86b108dd297603f927c94431854c2e98570ed61b74c908a1f83ae0fe4508c12901b24a724f6c7491d7d08c63448201054608c2181c75706f20c0a4f3c0e12acd278e0918110938b085c05c80889377444c7cb8469222126d601d8ed8930329842b68c9892f300b421983f3286925de77681591dbd25d63a098e092e71a14c57496f82be0594808494d8afe4fca4a5c4d10ac5251e1cd8ea0928b45ec79b822d22b1250e3d686a7070124c634192ea925f0b7c18e492d8402065c1b8922892571d5cace46618f22198248ec38f123924a61b18258910f1cfc443491d840e677248dc36d1235240e1c7890292031abc36e48ff8e7e5292315c62b0f01238e3a4854d0fc61e02153c2a71f81236e35786852c1d221e2be94a4910710642b4943890bf53d416f930d039e48ea41cd5ab31a9209634b85f4904717349af46ef832e3c92376c22b22a9191634287a28c0f1ce42f3c691282d15163e98904817f02fc038444b8fbe53aa05fc579306600ec01f80bf13be25ac2bf930113ad0b0e16185850b1a2712161c95b0b02257a05fc03f007615e498080bf0b1616144e440bf92ba15f44af4093ae7211a4471402f806a00c4ac8902f1eee02fc01780931dee1514161869b0d424a140a4902b20e6) (ReplayFast.packedGroup 6 0x58e6c0487d0ac6f19accdb56338c36598ab10d0731f21587ec1995269fff58bcb1c92989ecb00cc7b24f879f0e05647ff4f7182c23d826c6cf711b1a4142b08c6cf2c13125c249842707c5581e870815d2005581636a826892c3258c4ae896512b6417c4b04fb381aa3ecaafdc6850c36547aaf3d0831efa05947fa54eba9d63ecaaf2c15b02ba4332aeec7972b970d2c39a54eb81b2572a888c15d2221455e0ef81e722ad4bd61cf831aa50700ac2ef83f72cc148a614583a525053d9601a80311ec943e60ef81e721f1216e019885a9f7700f40f580709ed33eec0ad8f68a25300c47ba5109a2163edc0ac90369a1348a47ed913102b2416a42dc0311ec518860f3885a8c3b035c88446178c42187430b8d08a20700e4a754f31a5ea057c0ad8f609dd33ba406780d71e613ba678980d322053b8e7718f95018e3c4a770cee91dc257727cfd1291f3d3b8606980cd1dc1577678c80c71f3d3ba606780d701923ba2894cd8d225154de0ac815d1f694f4608f93d0aa5f00e406d8070a21303247f24fb3aa6e54bc7d950119f2a40440b391089dc7033c0648ee284d309a457149c795de186c5744967938e259aaedcc4318da22e462d55d9957a2e445c78b9511722e32314c40b074a0a2c31483e0abaf199c33c845eaa3f4e9c39f951eab9b0a8c5cc55cb81963e7aae4cc331a9630aa8f8c3ed23e1570601f83ff00e156e60ac9002ab63032c0688ee09d3f00cc74f55ab83ba4a72ad3cb5905462e4a839c16102b241caad0c15b1ef141660ac815f20b1216e1fe885aa7a305649e85435805a50d2acfc507139956363968316a2eb1cac096813b0a4145b61d1958ca2d3199433a845ca2cb4d344c4485790ae45940f281d722d9459642b916503b645d242bc1d903ce078c8b4485582be4d346da400f83be5aec42a8857101e20ac007810ea56f106495b559daa2e28a297acffd210605647c2400b84da002a8eecf7d1fea059c8474f4fa3ba4bd47ad84311e9d4bd6219843523c547768ee8f55086e47f24a2d9f908d6119c7f0400587e600123f3c9450fce4bd2acdd14f02a23c8aac8c7570bae558aabcc5c50b8255de09c80eb2e31559e268857f0abd5576105954f8baa1a8c33f5301a602290248dc203123552f636694bcaa9b1a4ccef554587465c2aaa0c66f0cf21252a9ec6750cda1252a98cae515e615f4573408580fe021414c513781ba5ae424597e2931344dcb8241ab889a039c20381332e525e7cb448071003e06acb334889824e2622401c3eb074611a4b4883cf1112200a2f6c185050600f420585ed250a092496f83a6aa3b03f4b0454758eae51d2a89c4d70e9e14eca0d4f7f9efe41f40ac8ff6a45f5bc491799d0a48b1d842c59244aa0342340ac8f8ca34b19943d64f3b9e7610cc8d254fd8e8a15cc2a695caa67b105c99e54eb81be01c273bc03b007a0c6a36bc8bd1182223c420934b087e609c36b8e76a2b748bccd44f29807a07bc038400d824a00325d2c6b30d621ab45d246ed897a12dc0384227a2b61bb4113822d1e691bb63768f28a9a35b542c2858d14d152fe2be858114cd52be11685df16b152b685590e30db243daa38c36b28e1419e1e59066a9571abc9d04f27805a00ac0148f2685870b0c673549ba01205647c7547184061a5433046258bbe0fdc3125461851a4f1433f5451875e133c27e540f8986503aa27c75705b20decba854498662664aa1cc56d31c5491e2b99246a84f0e6c3e6541d83ca4a72a0dc73509fa0ebc04a541781ea05028c3c73b10fe232c2f1876d031e0c7caf150638f225fe2795c56b21e12fc636682150732073ca7a885f2fca01fc14d497d87ea0ee24bdc2cd1045222e35a86af295514d6106974e89570becb1844a183ee07cc12c442f8d0e237421788e487670d7cad0873105ce52ca111c5cf07962382110c61b0d061cec2e6897d12f60ecc3588223173a1e3c3ac8b910836665c2c089232a4212ac46688dd11ca04a42f085e3324224041fa81dd04421284a0d42238faa088c5c843b3971a0ecc5ce84a38faa4f8a1d9cb8d0c361cec3ac86af17221d3c2b983b317163a6c1d78e390a6a45e4c0680d9118e23349098907262e1db40948d0c87671abc3ac868312fa25ec9fe8b8f09ae14ecc4e84fd172a0ebc7958e390a6a603409481e30945088e2ee82232c5a2e2a111c2230ad62862111cb930c361a0c39d897d12f6088c5cd99db1a962dbc48a8913076623744659063171a4f8c5ce875927fa6484480876d2be212940ee966884472e4c30d86830daa1cec2b992ad0d4e2cfc1608bf10af2088c445849f171a505c903488b8e9e1064ae683af09fa133ccba8a18844715e420c86830f22173429485a10a7654845c78b9d09a2164c2ae8b8d117a1ac424f9823230e088c4454bf1972610645f8853b171e4ff45ce93e328ae2e345ca857b093e33a25f8c5730e9e106430d86830e7617045f8849d173a57349fe83af287e2e3a9fec4190d5e4ff498b541797262e5c3b286412b9e2e74357989d2c5a2e3c5c88b8b262e10649fed4af12454fbe61782a317154f862c2855e902322f4460934b1ced0cae16b95e28017075c4088809015a0024005832aa7a3031cc2d8e949bf70e3ca804cb983e2578a61ec71d06850f7635a99cc83930f740e4857918da2fc63ea934928c10f760e4857907ba)))) (q (q (ReplayFast.packedGroup 6 0x1cd493096449e275eac9d88eb182824bf47d34d118c0a0c622f9d02102ca3e8a16dc2db05eb0bd40a7968c85eb3c4c0a8910685b745dc87f814d1e5d09a621086a508bd094e8398fef1ef10936090800a8207040cb81813709ea139416d85a32e0a094c08196d30a9a16f417a84ef0daa14a4126826927ee1f0c62f900b20be43140a790ee85eb13bc27984f50b721e5c17a968f2bcd0bd627284f52c7e09362d1970504a6040cb6986d50a9a16e4052950b30160932134cd112e7509366808f44820716e4ace8269049a5c14ace84ef09e6139436a854d0b7216f43ab85290b46449417e82f524c251ec75885f3297624ac36a97dd028655ccb3d900b02054496ace84e50f2e56448924ca5994a291aaeed5dd2cd24302b02c1511df14496126959d0daa4494688832aabbb053caee5125849a1f54277854d0b7a56743ab87970a52595489254bba0be2c94790475595fe15b457c424d84a61f541c3854b0b461394ace87572c7e51ecb8286d50a9a16e42de87972bce52ec3aa866d058221343e896a52d0a0934b024269ac96115c8b48268ac9756741d780952cfd32965288a4f148629146528a409e7f053c0a68f3ea24b4494b25565589e617544b0979cab3b153412987970daa13bc09b92750216008c07b970f0b7a152c3ea83890a72175433b96552cf621341af959d1d01592e5288a4f14862914b258a4aad1f199433a845888c3199433a8460a66f4b7c99b89709ea345048d9814b1ea15a360a58f32ad0b0d3c1c3568385462832b3bd45d25f9592e39c942aaa0360ccb254fef82ba3fba80dc0370066406a9cfd501200d0936805939f1fee0574854423b849a08ea129c5af04a559860989660acc713ac6b84e2195aa0dbc57844e1824a3882134c4e11255094e3cb82690d9e16e42a585a309ea1394279825333de5a24b849611092e175c93097671005094e27284f50f2e598c12985d724c2258440182f50655094eb3182690a9e168c272854b0b725844b228253331e0f8c011892b021559a60a68f00acc7168c27284f504d2152c2dc87972c7e5914af3d5e70a7159162ec86752cc558fe3cb85d724c2579e17b8802a20707e48814253890a094c8a155dd82963c22129d98f092660d40f89102847f094c11f81852a7155ceb588d9caabf1444a9e544395d6184457442698a9a09a29ebc36706ea302a94fc30104b946ee092929ea29b49d4c3d83848a5f199433b826087073eec18d42698b4609a2181c23d049e19fa134c79709ea13cc13485d50d4625842fa426984d20e0c27a81372e0a13cc3cb86d50b72152c2de852f0bae510c4b083df04b255cc00f95492c8a0c0c033809b0c963d169eb9676994b15ec9f9452f84d20e0c27a87970a5e552412c8961174b199433b825e92c304dc949955f0a7114be36a86410b7a152c2dc8269026e5c141c187970a520c0c3e195e7164a258482f96431b290c0e93a80f52a0a096407781a92bb909a609b84e509ea09a416dd28924c109a618195490b7a5c1436a854b0a5e0c0c07297030f8614a462f900b1b9e258416d809904d10b6e09b85b909e613d43cb809f2c8a108c949853905b6042a181c54b0b7204dcb3486d50a9614bc2dc85bd2e0a13cc1c18529174a0c0c3e19125152258fa181c1370a9649d407a8141002a5bdc9b0814303e20c0a5d2c7d508ae329414e970505662e947a287c3224a2a4436e900b11de27fc50089fb13f24ae4cd2512598be3c827a2d85102853c8679091251e8a053c7ac5125829605348dd4f219e4244940a8914cacc31e5cb895645ae7e027ab1fd00b20bf28044ff89fb13f2417c502548da58e050a8a8c92b2a45450e334948c820745447909143229a040c89d55dda76201c2a76c66331752a8630d8615193d0e0e2d1838295231b545488aa0a8f7100c1f24d77847e51ea401c13725491f0e8ee8b2521210e0e3ea86d50a9e16e42a585bd09ea139427987c30496095c12894771006041c17b837924c219046bb892b0cea0e0cb30845902364f5eaf382689aef041c0a348038daa042c93a83852c62008c07b954930f60f7c93095dd109a19d4b3084592c7d1f0e27286d50f860c04401892b0cca19dc12e48038daa1f0ca7684f509ca0bdc93084f328f219042dc854b07ca041c17d85bd0a9e087c3cb8529049a24ac2ed866d0fa2046c47e964527ae200c4b08d7702ba372aa76c3790285200e04a94ed1aa637a46f288031a591f0e2dc84f308ae139427a85bd0a9e042c93a83850046006c07b987b085649843e195dd257a59543209684acff138c495567d8d52117ab3bd1dd2c0959d622a8384ab671a0c39d95b32be108861108b92ab9b57345ae54f3a5fa125212ac39b29fd090612a8240a76719a4c31497192e2009a993d3b3188534463bc93269a173444a798d0aacb31d04ce44103a04a10d4081532788224c9ab1fd5e72cb13ba6774963eac67056c0ac8fd298bf58cc62f8c62acd3037c88182b10176030400f80832cc70f8ccc741038a12040ab30c6d50bae1904b5256598daa58441345645850a390cbb14ee981aa3ba2b1fcee901b2034478c5621957a0a8c5575607a7de2d4a805d00b02ba43caaf3cf7f2c424e7e36c960689734e7c25c8b589f4f01fc24b4b2d9f4e579c8124b25965a2ca430a8b24abcf05948974f319e62579a596c61b1659) (q (ReplayFast.packedGroup 6 0x557c846557daafa056c0ac8fd4aafb41540af8f74aabf401c0ad90caaa7f10442068706aa6f184c6a544638d36118aa8fd76509290ade15b82b900e14d9615d9364aa0b2b6c1c78ac4a97f2e6c5f8934318d950a61c88c0aa79b1e3c3af942926854b8e34d98a888c7118c3824909a5c61e84486930f242624225c2c393170930866108b35071a2f524f0ce2f13c14d261038660a59f4d243d6524da79a09f2143c7fd2b960e1213fc28704fe18328b8c4f31e9d22de34288b684f709ec143867ea2334464926906f02b23faa7d7c685259e1912137c727062909ae8b8826b04de3eba91ed23d1d293dee0b4816b1ef5526e8688f9302ca40328f5cd35070947761d183eb07a13e267c4815920013dc68ee949b02ba3dc27f9cd9f1b9a05846a84b2f965e2cda7f2cff31fc9044640f8821101e2194b7781109ecf3d9c6cf4fa9a3d63ea28b2d1650f8547ae8f5997aa97703eca82511ba39a41c40b28feca09b440418b45958b2a63f2172c73105c90016069800492f3035c4bc409387da024a109c21322353e668268f98a5b707ac96d54998d16547a923c7df248d521e2c198e4a79f1a249e754258b0263e29d9c7632fb14cce1cc9332a7170754a9f481b8b06206a9b0d55f23c14d6e2c9983ca2af078c8ab53558fc64e2a966c6b329311d363a694868003048c00052898d8e641238bc3910e2d235e35b88d68127034c0494fb180765d0a7cac6ad33f53d9e6e681631b6925be7d8896f1ece056c7ca515b8722456a926c15d02c23dd291fd361238d201e0b08f8c9003201c400838d18192cb659690592b413d3603d8f4ca2b7456c1a151ff87423cc28d2c723234947ee0fa818ca3c319d433684969eaf100c1f0485790ae58bc8ab4f4dab22027267bd1ff2afa4642671d23f276666ea462c8c50bc52a867a691fb1eae10cc8f04587954252fc534858714ed2a865418a8f0af629d2127caa1049d332667b8cc90b0215f465e4cc99992161c671523fa76609743398490a38b4714c39917ca3b3372c8f38dcd2b514246b8499ef2da53d4e84890de9e9b47647a684311ea5476621a843723b1479e876908f029a3c2a88eca530567291c2be8a4485630acc15880709f6b03540648fb4a1df3cfc16d86d91e413d466d8814f1b8d3cfe7a88f3f2239424685386d921dd362e6c58f1ca0bf590c6fb500ba59a1b82797c6830d122d626f1d289062d32a684690ed02ba401a288c5112125328e070942492ef05344bb47c3b41a43c2081d3550205093e6548ca282073cbc081824f2e0a1f0c6f1900b2e061b54a2b854d26b64fdcaa491e6a017040c12787c31bc613bca9b4f2f9bc613bc27986d50206093c3e18f2f2121378e3e180e9026e05fa3e1c7c32e06402c3e1854d0daa040c12794572b3a378caa4970520bd479e87b95b91649417eadc95b0a017040c12784ef0f86378c36a85c7081a4d126f1cde30f8713bc2798103049e1f0c797d24d0f911f0e081824f26923cbcb8284ef09ea13cc2a68103049e515c29486d5247e502c2e391e70f86509c0a147c38f86317c805905f341643c2797c54d0b76040c127813702fe019c79784e502fe1b54a2b8d01295a24ac93a523f882248fc32051e7881a52ea236c46d23cd4d6e208935aa3d705840ae8f7a8f5f1d143d74945928a47accfc45f5834a17d2b1fc0cd01b23edab0ac5710b8d094e12998369f53409c8a981671f5154de36a90918b8e152ccd1500ba01642429aac103049e4d52a5dc0e1099940d64a1874f0709250e4a18384a0231a143438a629fc73f8c8084ee3a9763b8a7f1d537303640d2236c46d1fc556e628891dc909b127c5214511a01a057487a424f8daa1534081824f0baa144442685d50bae317c76d424f849e1394adc95e7abbe050a823c36b06de2d7a7e2cfc502b2411a81cd039224d56e6ada824ea2ef0bf4b0a43a785160e9c24a484d88222132127c24f0b42166427984f509ca5a3c3cb9176ab634fdc59290f6ab3b104432481f52e753fce36c8ff2ab231aa4121867ea9d713cc22b54bb81aa56c283bc6a904bd41a683b90370db241a29b0c6d923a549363319916a2ef1cd416b88029f673ecca75400b8196002a126c0cb04993fbe8448f5fab723e2a652c7450f611d563aa856f0eaa15ac590424f8b3215347af81032db2164c1278ca48f8f0a149a7424f8a96153c2d2859302063d7c36a854d1fde45dcc05968901ca5e8c127823d249a4d8400d97f30f8e1cc4af1810a8f8f15342c985a50a9e152c7f781031ebe1e5c8bb980b2d1203941278fbb30261f1c9b0831a9fdf1b542d08f5f0af2040ca5683971fde5b14b3080230ea65c3c4264fef82065b647f7511d9e32054488e4fefa2ee55247a28fef15dd45deaee959b224d4496aee908c9ebf3d7c2a6854b0daa139427a963f26b63de42d284ef02061e5c8bb91251522373caf3512598be44928bbc4f50f2e5952892d0931e1b3c340a690eea20f042c07b914ca1ff13d4af34f5f8a9a16840818f5f08220e5c27a87972bcd3d7e08185a129593d5679b8f5f0db23d52862d0d102b64032839c48733d53fbe5728ae715e24fcc5704fa7a3fa463c36c92069f0f3e1c8424f798496602a7a2d0931f2605648064f2f8daa175c2ea9a190ab118c6318807086bb0d741c341038b72040c27284f5026e164c2a592890f2e) (ReplayFast.packedGroup 6 0x95c33f53d7ab9a31c2688cd110f0d477e292803f2a59476e22b98092122347a000c0330001475e12588c92d76655a892d1252bba58148404fdf8d4e1a94bea446d88da119c2358fdea27f1da4c3f5135a3be476c8fc83f723ad08de11b86051a013eb673587f30a6200d40188faca26744d489f83f5226544d61fc83f32269477e1fc91dea6d3049cb5052db87f24f5a8efc3f307f6477a8eac3ef07ea4752317c62f0c15476e1fa83fd23b514de1fc84a926d214da0c6d7a325b606329ebc3f523593dae5f08bef0b022f92318c03300623daa317c62f0c610d96a8b836495270fe4ad54519952614625a7d3d7169d60fe30a861b178160f6b1884ef0a4160ee1fc929c8a6f0fe429b436586ca2f72b14d6292b15146610786a729da450c33f444781ca1464223549382665bb211ac1970d1e08d235bc6b7292622f2c1bc37d2bdd60d63648b10afd351ecbf45349b406315a5b9d6f718012dae3599348969f2f741b78bec969b2d345b5437396e60dcc1ba8b4e918b1a0c46257f9aff231eab34c4d12cd10eae1d583e6b05730e424f8c28b0475cd46295173b04643f62c0857d186d3cb679690fd029a45ca83ed5cd22f2569a77ed07d214e053477e5827a16641fc0a68efeb04763e461c581b863a0c5c6769276a7df4fbc5b1580d8ae664f2c03c02507c560161c482c12d2e45eabfcc37517dd5fa69a983e6afc71d045f554e985be53a2becd7630ac15b2e39c98e0969b0dd41bb8b4ca96f0f2ca5b550f89861a6c22f54fb8d6e524e1e5889911b211ccc6092b497f30ad4363940296cb543ca7d94e516c92fd6a7d949317e92fce3a496ca96e72fe41b88b7296d72fcc1b88b6aaf971ce45fbcbf70e82348241ec203304e20f4987924324a13cce16096971e651b5e34482032e1615ac20c808d0dad5f1620c947106d6158abdfc221172d5ef61518b8e844308845cc579dab6a1f0a607c41b0832303a119c6890546080411957158d321f843d655b38c3656ca454c36711514f362e793ccad931344b8a970a91531d7445447b9840e0e3c3dc45638e1a158a687c6c533ce5c24b644d0b9a16343abc9c57d2a415e0e2b6856f185158562589614aa2339ac29b54e9a41e5444a7454b7a56a197613994b68ac71c64389871b0cba158aa26d231289a0694411577faef63162bbed47916c15deecb592bb29f55dc693f83e4aecf1fac48b94faaec74904c6a57619b2a5312a15c56d12113f062bd99d48c77247c3f4863a915313442bd971533a9208e35488a885d7232c39e86830c360bac4114907a856235495c88d90a5a14ac3f488ef120e5d0436e86db30ae03647e045778aee0dfa830c5050a06418261ecc3d309d5cfe2b6871d0ca61582430c6a12e7d1c763cf890d261e15b42b0855f0cbe1c74430574f8cba1592958c41b25624e52ba1c7410bcd520626c9480ae7f0f0cb9f5511821a5442b9fc7532fad5ceebfd831cae6b186ca695729a36e413c28291be96231a1c5885715859a1cf432ec7930cb95c2e2689814ab874e9c3cf869316b11d1e3a395c2a94b1ce4a52407d814a02742288447088a1a6c03e8458890b121490657078d8e5be615a97d0adef15ac9d056ef86fa51cab75c337071109a62bb8268ad4b3d1cb5291bcadbb19b4ce9849aad8f5b1c33b96c70e620d82b65d305246d19a633486710dfd5b2633c8496a47f48fc8bf435da29a4a7c1ae504da10605a47fa4e779cee4132b63c749246e5b1616f96c4846f101411b8f28a2d302541d79168ad8b518c1b056c398be3184ce18c70ad7f1c8c398872f28355aee0fc87868f7f2bc45728ae715c21efc56550c9a1924222250c4a104b20bf419d564faaba082cb2750a58e461e1a31bc6370c6a01c284ad0a503ba4252b5cc0772a4e072c01356afad5e423a205c40b1e515ac6866815f1f1d5abeaf290092d57058c7fe47778eee1cd2864d0c902b6400a99cc48f01be1bcc839512ba3a2056c83a5123a60a4ce27ebcfd720ae05648964f43a372448c0a68f429d0724844658923119a186c741873322555a9e30d8e82aafb052c77a45f3aafa17ccc4c45f58d4617d2b52c14d224d49163579244ad43048cb50445181ce1144bcf56a18252404a81fc125023e40fab4cc2472cf91146a2f845085331b4c14c559b8516625c99d556394722a8c1b68a129eb7566c0a5814f1eb5554e3b88734a3cb039caa94c2180d264fa5c2cb8518410fc61f891e4a3f71d5cab1445ba3f6116a310c1290c415a4e090901e9117222c3de568db29e58aa1d6c40708020eb29bdd37b2d1a2b72a6bc73929ad5a361c98b868edb1cec3b6567f883215accbb56698d5e63442b2497b8f2625ea5a5c6af31a50d96a8b83651695598616b8331318e530ab2ad7051f3141266998a5116be0dc45f65047a092411c5a88377181541265178a0d06da29427e3d04902b23f1a312c1e10c49592e5be8b9b06de2862b22c20d004d38c6c34874b1c614f4e20d93d331ed408e7d2816520454bfe34e92feaa3f19a4338870489671b14259951f275d590eb6980a32f3e01f424b55cb89de479aa82c7c727da1c1299bc099266d2e16a82839117091b9622f86e50cfd34fe04a8437086234faadcc66d0cca0e5c37f559d85be567418b55b18d865f42ad0c13d2669567609e952319da49dc49755919ff23e040ac907eaabf))) (q (ReplayFast.packedGroup 6 0x5a2c6e78f712cbe280a293c63d0fb21f8c3ef819f1ace1fec2ce8537214a596cb2087830e46475c0cf852712cd14de29b8d871bd9149e39786750cda17540a4920b0a3e1244a7a8587070a37cc72b8e3f05d2149a4b3d0a51192067c3b28095005a551c4b38da900ee47847d9966519d61fd469385871d89359e39482fb2dca58c4b5f859d26e2036c7b889f49a8300dc0188d66919302541f983f51d6518f639187850b963504b728573119218f26eac39313e93506a6287230f0219b433287051a2a58f43c285cb24ea4dc42b9863c9a5b07d4af14d299baa377c69694af1bed286e1989270936735046f649679bfa38ca31ec7230f0207ec17d926f002e04d4953936f07121024a7a89670c7a5baa4b3c66d0e461e04b358d14833f153439496bf033e34a433685d50cca175c39185b30f921e043c2937f02ae183c20481fb026a15cca0f93a30996130c76e975d089226d46b289671366270c97389c8833f1ca40cf96be864f1c8c3c287810e5e68fca0d851e833f067c39185b724d61e120cfcd290e5e286c28f95cd033e68ac9cc419f9a521cbc50d85212b9a0ba4095851f09fe17243f1819f0eca1754ab98dc10956015c85288b31a2a33ac0a4840510ba499c232893b03a63ba419385378252049c6ed4327812a0ebc29b83271c99286e69485c90fb2055c2eb85d92e0a286cd1591e107ce3594883c5d90bae47841f38d1b186d286e69485c90fb21f8c3ef8095075e067c33a866508ba19dc2eb85d90e4655cc50d8787026a5a0417d9107071209740fb968b23c20f9c7134a1b812a067c6e083f51a5217243ec87df2e0a013c1d786750cca11743b2802d0cda175c2ec877b2e464da424896791c4e1fd40e98a1b2a8d38ce4368e32a83750c4703526b8f0204e43368665313249aa953d2a707114e668f08ceb0e95067e2a6819e9a373624a128d6e833f1ca40cf96412d1215c4b5f444f8cda482c72193ca833f1ca4227819f0b6e5afa0cfc7292d7e113c3ec87df1a5216cc0cf90a50ae25c248f08ceb1c4d067e22785b30fb21f7c6948765012a0ebc2eb85d90ef65a042b8970923c2389c1f383e109fe22fcae68069061a36a417480a5273201cc10f941b2c9237b46fb8d1b1baa015cc88819eac93049c6e0541bacca02541d79695005a3eb46f68df71bd2354c066987e9f5b599404a802d055e3eb494e88091d2f3b1475996df1ad5389e0ab872f0a3e5c147b88d65162e2c0c58792e715ed35ee6f681231af535fe01a80331afd3676a7a83848a6f0254016986b0a6e00d4713444f8e461e14ce587230f0a1e0469485c90ff6039c227937f2d1220b2694cd290b3262c2694d8bb0e461e1409a8d29298a49d26a0cd41029639ca694c72331761e1409a878103f63a5c6ce941b0cda19dc398866506be34a417d859b255a0e2493792a7002e53d4b75964926c95bae68a82c69d2f1534c5d941b1d2e1fec2b996ea9d2f590474b85712d115bae39198bb0f0a1e046ce866d0cee1cc41af87fb05f6166c1c4937111925f4468a48c98cda199494b80e51192092c00a96492dd562ee394859d3175367633287231b3a63042ce859b0b321e043c28571255a5a049b798c501ca631ea629370b18b19b433b86650e0a096c68a80a49bfb07740eb8dfcb183050c6e8872931753a5e33685d50bae1c8c3c085cb0f0a103c2048e9723c93676a0d81431a5216642ce95730cca1c8c3c292ad26dd34a66948d9cb177168cb5f58b18e521534b5f541b8e5e1cc439487230b3e1694a0d58a98a5e411ac4cd7ef2bc31c1468a483d86d620f29c9c6d32725091e12395e0888f039422399e69ea33d446cf430589ce0c12c4ac1432aa24a3ac45c5f913993c460148f1095bb0dac1bb8adc99ab4f6c66a8b589b8b018c03092c09a5337140a68d289b0336046ed81211af5360608f81251b01622662a8c39188e315c6748c58b1031b0cac95765aba2564a94ad51f3245475624386c508fe5d94382432587f24752156c1e3055a4a54192501f824a407a231c4630d825f42c39c6e30dd601eac36d09302be3e4ac31d52329fd5886b108aeca57b53b412c9143257a06ca80fc1210252407ac30cff902b641fab9dd73b062d5a967ad96a4b0bf021c0a0585b80ca538c12a545387da0f3ca2984acb027007400a801b042252ca897c69d0d86604c073966aa22b4e7c7c384311fdd4436373823a9f733ee48865059ac5a44527eccfd920b244babe3cffb02b23e0a800c03700664002061c0c332a20302b49d64f21c9564e38395930e0950f638287070d82191a8f8c3fb07f247c288ac74f286650f281fd369207e5a4c88a414781ea051a259d7c708424cec259517fa2fe431ab27cf07029a422a25ac6a9096a60b427b9894ac5f593cb175859851a34eac27c01b24dd43062b690c0b08f22fc4f68d27080a26d2c22c3f330b212bac21c4f9254960f62ba86a5305d5e8e1a78380a71f11ac06684332ffd1d163a2938ea2ff424c0a58f0ea2d7083ca2f43a984ae01eca8b83a9004d09ae135917f22d609cc7db446388c64e76335939cae4b1b14bc2870488c71c1c34e84632e4a0972b5dd62d32b15a8626b983cac0b148c14584fc83130624c4555dd8c0a55ba941c1e125055736b1888beab571a6c3cc842504361b920bdc0d502f554b62198d0c86a71e641a955178486) (q (ReplayFast.packedGroup 6 0x250429b91e11b4e259c30c8d7a92cf00142ea85d70c8233ac3ed8e2692831cbc33b86650bae1764b40825b014a01a41f0851f2e090d76227859d2c82025c4a089671c8603942ea85db2a36175c00296a30e5e148404a83af0cee1cc42ec81f731be104c1ae83e7244e478418e83d92e11259e4b3844e933300142ea85d7149629445249537149d259e2ce9641000a19b42ea86650bae259c38196c31b9d259e3978521000a19b433a85d50bae176432097230fb612446b281572a92441a4a0c72f0a421cc433b835f0bae1764b69942d23c20f9c6b28ab113f62b746d7461f9b0e187a436c8011b65187e6ef82af12cd149e33b866519aa5a0412d84aba08e3a1a227d6411ba10d76002866d0fca60c495943278ab2558a04bc8c9000a17542eb8cc50b3a25042278da9095658c4039853706020c9cd158ee106ba5a8cb8284ff0a4e347404b98330a621f9445588b10daa266c442861f10da37da30fc095075e187c0f38e4d095d21b675d8ed52dbe35c2293c53711920254016852710da21ee94e87831bd921b600280950baa00c46b58d5d13d2355a3c1c8c9012a00b43f7929d13363a5a293c095005a3b246b8803125390d7618084ab0b3a21b4d1584ab0a6e35ea193d63106020ba429b8da91192001433a86770baa175c044835d2d4668946e08a2b2e0a13fc298832711660abc42e8df72ad6376a193c095005a0ebc94e8035064e21ea1aed631060214dc43686770cca58c4180825d08ba04ac46480050cda1cbc398835d070e0e2cb8284ff0a3e0f1c98181570fca1c0c307952b012a00b42eb8dc113324a72227ccc50b3a250429396e51c86176c2ec852701ea009c03980050cda19dc332844f0e061f943e892eb253e5a12227c5d90bae1cbc2909a2b23c20f9c6b296792dca359c02788c9012a00b433b86650f0609744369a1b253a113c7d68dec8a4f00142938d4b9a52390a293c8c90cda19942938d4b0e06373c00285d50bae5b0a6a5c72f0a42359c0278095005a175c2ec87832e4621b4b3c8d65253a37024a0ccc52c8225042b88f78928300144a08537127a16744368d4b1b5201dc6bdd1e11b5201cc22e88c9000a0254016866d0e5e1994b8284ff0a3e33ac38187e50fa20c4cb328fad253a37b26a5c93d000a2504436845d0b3a15c439785211ace232404a802d0bae1764b8491e11ee20f9cb3c8d65253a2c0c6c48d6a998b232400285c9198a3454d168d290a6e352cd158ee11c8604aca7184ff0a3a235c04a802d1d96385c74c8e5c8c2f001404a802d0baa175c320967331963b2c638861730fd352e0028cc51a2a34a42e48e431a8319d433b8da90112037cd199985018134a60fb95349a2b3354293c2fb0a4d33162b88cc499ab001433685d50cca175c38286410ab259cc6384cc5800a19b42ea86650bae3de438286410ab231c4b39894185f6548c9b843279c4638b2002c54d0009067e2188ebc800b0c9cd1f803f007600140cf8729128235942cf96be864f00141938729198a5afa193c5bb064d331600285b5064f15343fd80050e46331439496bf064e16dc0024327800a167c00287230f020c9c33687c90cea001470394310922067c49c4cc58b6e1e1252dc0951c0a177c7404a2b9456079c0ed8e1a9457396c0ec8e2c93c302541d785d50bae4f6c4f04a1b812a17547438edb1a9252bc70b4949812a0fac1f98ea2927b17542ed8251060206d249dd681127500162a68004927719dc332825d012a0ebc2ea8cd49273161c76b48d79a82689471247af8a5e02542ea8d288a4f19dc3329687347111761578de901b23762002c0050e4611743c285b30ff5117600281350e52117424e819f0baa19942eb87230f024dfc307840903f6507c9d184cb09863b7422489b5129268fc4a0893d12721d8c66283cb082e235a22ec5b32d7d024e04a83af1bfe39bc69c8d61012639a2002c723000a1e14852852708ba067c3ef860f0e62578c0c785d50ff6159c5288d4b1491117600290a50e461e143f1963d0fbe149c0cf966d08ba001485287230f0a1f8c68a963d0ff64b4408540058a4e5a0449d8135033e00143ef833108bb14bc33b873124ea28ac1af9046800b286c33285270f5e5a0449d852f012a0ebc33a845d033e19dc39885d506be411c6ff8e6f1a7238146c38a5b141e064c0024a2b8a5e02541d786750cca11742ea8dff1c0a296c5158197141d24ee3fd893b0ef6149c3a58d7a9b0f377c0938e729af75a0433b866526e20394c27857104b6028a49dc5cb0e461e0449d98c692cf381472f8e1e927719b433280e52bc118f66a58ae88a8f291c52589f5148a22e452145279192067c04a87290c7a1f8c3ec852712ce4294b2d854701ea68ac96a96bf00e616748f08ceb1a4e161c75c8ea922da35122a3c967214a1e0c29b85270c7a35ec49d84050ff6025433a87d9033e19b4397859d0a8e12442c38eb91a8a395c70881df000935ee4b390a50c7a149c6bd87fa90db38cc43681dd1c0135ee33b86650fc658f43078095075e19d422e87d902ae1f7c0cf866d0e5e1cc42eb85d90b3a0d746bd85212e4612446b2858714ce295c53e849f1d7135ee1c5872f0bae5c1428f83c72a56292a4b3c5270c7a1f8c3ef819f0ef6259a6b3d1ab1af5259eb7282fb2d0204d433b87310e5219941c49631229a5afc12e859d03ee) (ReplayFast.packedGroup 6 0x21cc3f98d811d3a12446f283a308ce5c6c2be8c7e824b025c2eb85d9045a001404b8411258207bc0e9866d0bae17543208665246a1c143ed81570b465ba436a845d001a0254016867512921244712853b016610c40be88a110f21fcc1da81250746393a059d1731d71003602780970bae17646f782af001a07542e380b3045b14eccc640b3809e3b3c33a8ed1012a3ad41f9866d0cca3a9c24883a308ce08b436a87db0e0612b4a298157114222742fc8873133638acb8d9381344a162c13280b31ad908b60278eb508ce3b4411680050a76040c3f2422d812a0e8c00285d518e2514c3098cd083ab013c2d18ed2801b02540278eb507e60abc002802d0cda175433285d7246a190420887051c7a1b543ed96e92582168c0ab8e5503a607bc76781251c5600d4006858d0aa505f621884ae81db013c7694097809e1fea044d7a90285013e04485b10112013c2db9a3f000a371401f803d0076175c7658d991c5e567c7574093807a17542ed951b13c10226002804f1b8a00fc01e803b0e5e175c04499f1012616b42d98d6508a5024e336804f007219d401f808909361cbccf880051b8a00ec2ea85d7012616bc6b289d1139627344e186132cc5024e04484ef0b910226002804f1b8a00fc01e80630baa176c2ce85990b3656e404485590126278476d8e872a3621b4b3d40938b3600140278dc50b3a166403195b90112156401f803d345a2782044da3f000a371401f803b0baa175c4e789e513d65fd441b404f809e025c20485b30b5a03b42da866d0b361f240be80890992637cb3986651d9a5d740028cc9012637cc73d814b1b965c0c6a2417d8ae6013c04b84090b6616b40028d292ce616d429b9a2d06c60a74336859b0f9212742b38095005a19940be86d51d9a1124bae88d7199237cc76a8e11055e18920bec157000a17542eb8c710d5e3b6c7d78d0a812f013c2d986650cda025c2d693a30b365d743e4815722e63b5a04bc5b30111013e277804e811300142eb85d52d866322027c5730e5e175c2ec804f0b3e025c0be812d01125ab466191e10a3e3a3c1f040899b5204b433a86772b4602220bec097009e167c2db813302fa0754d15822d0bb2175c397852123c20f9c6b2866d0f92055c00286770e62175433284ab06b20e2cbf78d1b0e0a335465e8cb719760c7c4e2422dafde2e920eac04f0b6e025c0be86770e620d7c255822d02fb00146a58d14812f32fc02740938cda1f2449c404f9192159c33b8731012e0d7402780930b3a58c41cb83272d5a3b841d8817d03aa214420995e283ab0c9cb568da900e658c4002866d0e62175433285db097214dcaf190450e0659ec0ea44b991920c9cb5684b9076105f6b56963109720ba439885d50bb6578c822817c897319dc398841386160d648234397ac620ba46d48073025623240028095005a0ebc2ea85d70bb22e9429796a32d0214dc1cb96ad1dc247841d8817d03aa59ecbd393652702104cb328a2b07ce13fc43d417d8a6e025401683af13663924b4f8d531bee00c40be43b1812a0ebc6ef8e6f1a7237fc6b097731cf50e5e297818f2ae626620eacdf71d763b544bc8d708127013c1ae80970e621724079963101260754c4a830b19aa2144af141d581e604ac6d488c9012a00b433a86770e620d7c0448527344a2144b8296fb09fe235c8238ddf1ce638146c38e1f055e075494e40938b92013c04b835d1b5201cc079812b1192159c10f8ba50a5e063cb4085371a825ab4a718ee12df613fc46b86170daa187c4368998809f0d748b48097012a0ebc39785d50bae17646b380930b3a14841168327345647841f38d65009e295c5338a790efa36241d88d6b1ad254946b7404f812616742ec85d70e5e148404b835d045a0c9cd1591e107ce35942ed80f5004e01cc6b389b3072e12e442887af10a217642eb872f0a4268ac8f083e71aca59e4027878312ce347430cd225208d12e62ec85d70e5e1484d1591e107ce02541d784131aca359c33685d50cca1c0c25c9a210e62296caf18b4c897368ac07785db0bb203d40138073119202541d785d52d0204d494384b924ee074c7d64397b456167400285d50bae19043ed910702ad0c9e33b873106be411c6d7422d974a14bcb408e4281270d748b480970ace001404a866d0cca0c9c30c893b10a2286c04986ff2cf6296c75d8d471c2a08b42198a0e8127286c30c8851345600143988397080a01a4036809324ea27a4af14a1b8c322144d1580050e6226cc50d839700da49d455895e294b745a40028095075e17542eb8dff14b63a041278ca0956300141cb840500d2259c4f4c1f7208e489415f4967809e02541d78e6f1bfe358473491a91b0924ee30c80f50cee1cc433285d70bb614bcb409281127614bc0c78998927735fc6b3804f1192025401689b3127659cc51587f49277087c2ed85d9004e01cc46480050baa175c32086d50c3e21b66fc814b1a91187e04a83af1cde34e46ff94e68c33001433685d50cca175c3828cd50c8224ea193c35d012e19dc398957306be36bc1938e430cee1cc41af8daf2d0262a2193c0050cda19dc2ea86650bae1c1412f8641064d0d7604b88c90cda19dc39885d50bb659041af844f0b3a0d746d496310ae201dc17486192a36602c7d8821f061a0c2c30f87d1053621b44a0ce2113e918666d4807723c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b49cb4057800a139c3b285670bf216742978d272b9a4c8c1e395df2bce0cc43a5860f000a262417484ff0bbe250402b862515ce160457886790c8a245446c882715c6516457546258cf219bc5808675092e36e46df9709086634aa02bc2e91d8e37d473e8e5900ae049c18088b31c262174b5445df9ece0c4c6dc8dbf1b3e36946d5802d07e6035c01a81d9237514be2b385df09ce159c38087211282189435785270d0a14bc38787152a62583a312cb1916462cec580970b25561892390c00502865c142ce8f712e1211b41d0828f050a1c843918b4f208e47ec33394c08e4712648614721a6de0e1417b83188e030014b0c46d7adee2b82312c685286e1914a348bef06ee5df463345f989ce1d2431285f91d7e4eec3368677a69a374a33ac143161a2c0424f8dbe8cdb001409a943b0eed199600287992bbe4a92312c61f000a1d24a628b4f070a664c74593828c3f001427396188c2f2bcc6288c5d334230d22fcc5670bbf294c3578a4714824e8452245db8bb22a0c2bf8a8e8bb316142c58a768baf27f44fb8a0713f628242be81ee8bab4bcc50c4559a69e001406f924c8a5f1ed44a08645121a4c3c909852f15ee605458745378b0a3392297d53132e5149e5908b172dee2bfa289c6ad31ad142e285982102c205747b9450ba0da451a275cb1525a62c22270cfef0f8e432225cc36f180d12d618998f3074112aebde8b54893342040ae8ffa88db5abc82695e52d55119e3ac99ac88c31b34aa7445db1aa65cc5d844538eb21d8458a444f889e114c0b1816b1ef9114eb58908e889f113c84181611f09113eb58912c889327d41c88a2e88270014b884409800a48da1f3cb0b093e2bfa1dbcaf106ea2b2a1d9c38f145d0ec6c2393ba874712c48ed43978afa59a21aec36b0dad0c9e35e87b885cb4834bb842af80725ae2007c11f001d049621a8124812f15c404b424f813612d204ac1e3012908fe34e82e4845b1f7c3a241ef8ad24b1498d870b08321c54c55855c83ab2d3c52541c1807a08fa007c15b001d067e3cc83b282af15ec285412581a6444a076c0cd235102ce1f78e9e812f1a84cc14095863e215a049c6931235013e3ef94fc801b0e449174005800a00340278095075e144cb4740058126003404a866d0cca025c2de85bb000a1bfc0cf835c8127025c00685bd01d9001600285d70baa190400685bd0b761044adc400d809e001404a83af001a00f401f8dc50166025c2dc8093085a11846fc81c1045a5a044f04093801a02cc04b85a103aa04942dc809502ae10dc6a480b3001a025c2dc80051b8a1994336805d007e19d401c85a10936018c26680930e010756336803f0cea00e424d872f33e200146e2803b1b2e35c475693871da9049639799f1000a371401f803d0076013c2eb8ed11c563a9c6db988a816700340278095075e5a3c04b80b3024a055cb448d3e82af00142ea85d7137a26e430989b6824b00e401f953d009e02541d7968f000a371475d8d71086213ac4d840b3801a00e401f953d0076013c39781d51d9e36dc23699f1138500360278729001a469405985b92d7d02ce006804f234a1c8cb8a80050baa175c04b85a3024a5b0c00285d70baa190404a83af2d2a013cb47866d0cea417c6fb8ebb055e055c23284911d3a02ca0abc5d70bb23d5c04a8431000a175c2ea864103dd049602791a50b4602541d7968f000a175c2ea87232e2a190433287b31d6a3b3c768824f0866350cb848d6d26c211ac092893d343d049600285d50bae333c669861519a1003619381250cda025c00685b90b4210343328397099612ec38084490a76153caea8fbb0cda1f240ab8095075e17542eb8ed71c5e4f6c9ba8cfa872f0e5c04a83af009e11842dc844e872f16e42d08675081a025429d835d086e35249a297092db90d76002824f31950c9e04b800d0b7237e400680050bae17543208665012e16e491a93a30892684c0e9866d0efe04942d087c902ae025429d822d086e0c9c4bf856f0b0d0c9e6a296411b9508b615780951d5e138472e4125812e00342dc80ec801b025c2eb85d9045a0032059c095075e5a5475d8ed51b2e10c4390400d824a00340278095075e5a3c04b80050cda19d42ea86650bae02cc6fb8de91bca10c412786ff0b4612446f98467190632043098c86849f00142eb85d5049e3284bfa8ca681670494006804f012a025c33686750cca0abc19385c7092214ec2a7854b07621b543ed87032baa0adc0ab938106ba10c4059435d8cea19b42488095075e5a54027968f0baa175c1ae8ebb072e382a1aec09502fa228443c83b506ba0e8c75643b1855e02541d88d3f086259046de43b18cea19b4248804f012a0ebcb4a968f000a17542eb81ef1d763ae41278c8f190a15ec64b41ef800a02542ea85d703de093c7568ed507465bd4c3883b4872f177caaa8c9e86bb055c04a83af0baa0d74754949f26ea32521aec005012a0e8cc2283b71c223324233861328a50c9e1578125001a025404b85a3033e19b433286ff012a0ebcb4a804f2d1e00142ea85d71db63af412781ef800a02542ea85d7086205f46508ca711425fd443c84991d590496006804f012a0ebcb478097000a00b433686750baa19942eb92350c821044382845d0daa1f6cb7492c10b46055c0e981ef024a37a46f98dd707e610c40be80351142) (ReplayFast.packedGroup 6 0x41224d9cb0b0d76149a4d8c59d09ce001486195df071121763cc897910ba26668b98ce69273638cbe18b0290bb00144cc856701ea050442e89392091217600292ed10ba26c4bb786f3136626dc5858b1732f22c824dbc07f2caa51f404288fb199638ec5de49b396ca2434987921325ae26cc58292d3161d26ce03f94cb2caa51f40428ba325a62eb24d8c6ab0d8e1b044d8852719e223ec3db8c9b199633f45b68bbd267a248a4d8cb65121a4c3c90992d7191a1eda4ccc69704721b8ca0549798d8a259e07a8949af563ac242ecc7b06e7185c5b24239800a5eac34b87532fae5dbc42e41058f5e015c2b385c90af2165c36283730d3a4eacbe896f91d9a259c0a18105047225049cd887b11f6316a43dc36f17fe3004a948c088473165c2bc8567047218dc578872992922b9a31bc729167508e600283a1100221ec6da91d4820b001434e875328f251dc2fa8637169e0e1411c8db1020a52ca4b3c59712971e6411f800509f2139c39a4805800a1a74362927b041e1d4ca3b85f5048a4bf407a819e86e717242cb846500ae1b541b98143070e411c8bf9127236e46d4b829709207220124a4c45312921ce4a94921d2e7e2b624a4cb2915fa23fc58a493d85ae0c621b9c373127a41241c490c6927b1d5c27381090cc924ee99795de8ddf5f5c1c497c086e71e642e485970f5e015c2b397ab25ba5f5446b893b20920e241b991af236a3d1c2198c3286e75eac0da83890af224f41b984530ddd24f61c490492e0a03d4a81903891f723ec3f5892517360e4c81794cf0eb233d2394c729164524ee002893989ce579a30bc90d261e185a48dc7a525d21ce468948fb8ac223ec20c8c908ddf246c39c921d25ae2acc58d8af90dde2b3248dcab715fa2ca43778ad086e72c8c58083732f96179a46bc0050d8a1a5cae896cd0ea65f5c8ea9723020e53ca464d9930e92135c336487b87425c14798485d820e050242bc6c50fc61d2431597ab25ba49c43c4972301ea540ca7947af800a015c3f18339264a664c19a96ec839307243bed99b0a0621b2390ca652a52295a269c73931c2244c465891511ba1a14ccd8e291f2a6064c2b803503ae12943be405789a6015c639455f98e22a942c2952925ce51ac9628a7d14de133c9a1858f2bee2a6a02bc4d318ae015c269855f15da00143cb8c712952215c390857f18951c8662593f3185d157e02b84d30fca52a42e444d380ae134c5288a470abe293c4fa8a410ace1ce4c70891511b21ebc42e84d70a3e0f1c43681c90e41217639c98e1121a4c3ccd08a448f5f159c2bc87208abf1f942af85c88bb30014545873931c2243490989fd0d5e1d64c6a9557318617641c583911432135c51a8bf122c648dc5438a913081175e39c98e11226232c48a88d913ee404450485d70d5e4b940f784d713f215e4afb87af14011c8639c98e1121a4c3c42e455f8ace15e42af873931c22434987921331aa2174532455f94c207bc55444d380ae134c62d84d315e2001439087970abe134c2b38c3310f6215c3438c4f0afe559c45e983317361acc4648c6d0d924c0c0a18c0b1b92081c9db48c98d66237446c86870b9e185466c981904ce4eda43dc4190ace15e42ce85930ac2310c45e849f1132522c3fdc90517351c862af84d30ace1f942e48579186631ec20c97d88abf31dc269c4d30abe2b9c62c8721000a1e5c42b85670e726384486924330662e449b68c0108aa0e6c16f923b2b1e06e47148c548e43159c39c98e1122a15e42c98591187230a4c158417306a62222afc5670fca17242bc8c590e726384486921331aa3172269c0050ace1fec390859d0fca1e5c42b84d30e726384486930f122a236443d8af7272a2bd4268894b0abe1054cc783c710da072243dc4d308321ce4c70890d261e1c564a58ae489a71ce4c70890d261e245446c969d09a6135c28f83c70e2a21b461295f7185921b63ad85128e2b147c1e3873931c22434987891511b21064c0a85610e2a144c0e444d38e726384486930f2ace309c39c98e1121a4c3c20c98150ac21c5426981c90e72638448988cb122a2364ccd8f950a26615c09495248e431ce4c70890d24264c3c34285c90af2635443685930b2221cc42e872090e7559cb4e8561083231f2436c579106e2c0442ec4190ac120de2bc95672d3a158420c8c8b0b1e324a3fdc567106e16743f28aef000a1e5c3fd885793124c8a428d6f118111fee61887fb0afe313241bc5c90af230c43fdc419290615843f589170c8a3b641bb8beb18c651e45ae43e795fe106435795f70a3e2c2c1f383c70b0256fccb5470f89fe1abc2c2875931aa248c490891f11b2237446592e127c25a742b0870f0ca6106464489c1137e57dc5108caa8fe734846578585083215843f594cd124a308c9a194cb1a322fc45eb47b98b0a2d2cc6a8c91123e1064c8547af8c2a58023c1d085211210cc77c477f943e1b6a3bec12930751dde2c288b68e8b2bf459c967f16291cc659d86af0a4d1cbe0a190e3193a127c666472996722c049f98b188e432bf457b8af50e72669a33ac0f52a05015e02b8a4d0ace19d46398c5715da1614be193090fd64d0ca658701922e51a46348b972eaa31820a2c391028919d6a5485c90fb231d2312cafb2f4a2b3a2fcc58515d9015e273852f00ad177e97281ef14a914be3a4879705e6)) (q (ReplayFast.packedGroup 6 0x139c2974155afaa0a32082c10502aa294211cc6b50c2658020aac23900ae05542e487e3020a0ecc2938449149e29042b386910bde535a30cca4725ce290a293c6b90ace293c29385ef93ea14ce2c28a468a4f290439c87590d224fe4a6b8913121a0e2c6ea88cb24262864cb593430d8e53d4be7896714d90ece0828a5284730414528805702aa17243f181050ace294c0cfca4f148e54a45224155820a015c2b3859d033e05542c78a510af208e41d9823f0892535c3488a4087674e6c5548a650c0e2a3a11cca53047e08e4b838a191baa535c8b1991e84730ecc11c977b148505560828a510ace015c082859d033e15e40aa85270892293ca6b8691084d149e9cd8aa914ca2a3ca528a82884f1c8452c43b38d261a44507423f94c22a2c9738a7083ab29a453393f314a9055600287990ace015c082859d033e15e42cb86c514a605541b197c103aa647c11c869d041e08fcbe894b3249e07c4b96423986c634cc08382d9149e535c1c5989506b5075600297c10d8a1e6434b95d12d9a1d4c41293a323aa183c40285330472235c16c842706b60e2cb82896d1e8a28020aac5970af2055400287990d2e5b343a993a323aa18d440286ef0ea62094ae886c50f32041c16c81a727ba53ca0cfc7490672067c26b93bb0cda27b20cfc19f0e9218ac2f7857903aa2aac9df8a63151a2a5c54f8a81147a134420c868d0d6a157445e87eb322a63345129707142d07560cf87490c5617bc2bc991f02aa2924823939b0e7e5c1ca6281d514321d7c1d994b086e74dac491419f800a0ce43a4819f09ae57cc9dd419f94a217bc2bc859702aa0d8ca628857033e34ca0aac155148e29145208887149105565328a8f153223fc5414105800a055408283731282584c1db4373820a05543d7805706e60d8c2b38c7b18b631dc61987590b0a10642b087eb124a533c5cd852728da0e2ca1486b92831149e1b1859d2e0e18621b9c4d70ace0dbc3d2881706e61ca46004373800a159c29383750f3220dc69a8f6b06e62f9241bc0050f320d8c3628967033e34d482445278eb21ce42bc858f06e630e461485273169205e00297f92bbe4e6a3d2c00506ea0dbc604961317d505560aa81050f5e015c40b87a490330f1c28f481789ae4bb42b38af115c22bbc573942b0d22539420c873915c6245448986c50b1e57dc46c88cb12ce2bac2e786b525f623941c581ff102e2b5448e9471157a2abcb0082b53235205e35c83608f4b055457946b985b25a821a8c6970e0505560aa80570f5e04141a885670d72316c63b8c330b0a5edc20c87590ac2302ca3687eb07262494a5f46b98d7230a461887298b0a0dca35cc4d70d225394486930f24265f0c62c87590e72630cc5a8b9118721b4cafb896718aa1ad438b94f51801055662e87af02aa31ec32ccc45186a31e42c1860682ab159c02b87af020a0d440aa86c512ce31ec26b95f70d8a1a7461a8c7918de539439c875b122a244c48693230a3e2364465930f2486045c1e383d326ca1c0c30796010d7219645ce925129ea30320aacc7b16ca245c40b8c3516c202340aa46178bce30d21a8c5670af216742c783510c2e1ca4b838c5b093331dc3ac84992d3a1fac49294cf17351ca662d800518865a7446087eb269624949f38c770eb2533c6058b9b0f32489469a83888c2f185cbbf8c388c2f0dcca158c4086e71d6439c921d2f850d461a88c7b06e63174bb3883686e715e46828cb1106e1a443f585e7122e2fdca3c891a86a331ec1a8873906e61a443d2890d261e20dc62e4527a57635f224ccccb19122ea420c94b5299d0dce64e8b67264220da1a8cd0516e232c441b808d118220640aa428dae12028c0528f710036019408d4105851a266402b87af06e60a341a88567020a0d8c0cf84991281067e34e820f033d12669cd887b0a6d041602b87af020a16741b9828d06a2159c24c953084f32c6459d8b3916462c04268873904f1126630b85272e0a12647b8830108da0e84147901c8c2f607c293c9b70c2e13ae67c857f1a0d0d464cc80050286083c9a697ab0d3a03d4a59428d86e6015c082859d0f5e159c49d83510a4e0a341b18941137e5c24227d7051ee10a36146863715e21ca4275428d851a5c242278f7107420c4c363992c851b1a7414697050d8e26c2293c20f0a4e0d8cbd74527b03e159c2938637136613ae229885d09d61ce4bbd921d12722c12293d81f0b3a5c147b894f501850d46002869d02864b749a6976d24f65ee437186e706a20d8cb8194ec86a300140a192dd2eda49ec35583510c6e114c293931d160a5dec58f4351a8265c0c0a1820f2caa0974a3e835106f23ffc91d493b800a015c1b9869d020a16743d786c512f2252c49d8363169e25040838dcd137e5c242239677092d26febd3970513630e84b57493b8ace24ec31b8af10f7e1ca6a3c872892770014362869d0b3a37341469709088e124c24b844f2f0e3dc421383a12e460c4c934428d800a430cb8283851ee25abc180953307420a3412e485d923e1fa43f68bf48c2f5f2c30b87a086e704142ce837302860e1c82390c3208e0e1c0a19705093254c21b9c057020a16743d7856710ba26c4002893b13720dca4decb170afa2c824dcd531136f16142c58c4686e70dcc67c8d070afe2cea4d8c00500ae1ebc082859d10ba26c449dc3631276) (q (ReplayFast.packedGroup 6 0x160458541fd84f207f402b859b093a159c0a1861709ae31ec29793230a3e045c200861f07ce132c76e862d07c2007c05e8a6d15e1187e26b84bb0c3e2bc230bc1fd04f2050c02b859b0b66159c63d861712fe43d2297c5b30a5d185e63d84b7097612f43d2861694db3fcc4a64005800a6162182c0050609296e002981294af0014c3944b3800a12ca51ec005308528ae002988c944b001488643a9800a0ea21a9c00506a51436002850c94430014a8b4a1f800a524a50dc0052b55285e0028d0e941f00149524a07800a2fca500c0051b2901f6002807c93fb0014bb049fb800a4ce24f5c0052d1927a60029552860700141814451800a11424f2c00525fd278600291fa93a30014b1149cd800a67ca143c005050d09ee002827a8dcb001437249cb800a43fa4e2c0051e99270e0029712938300148b249bf800a52324dcc0052bcd08ee002823a9367001483949b1800a62124c4c005245125e6002915084830014120496d800a35da4b0c00512c1200e002880292d30014a304967800a54722f6c0050bd9253600289889297001469a4445800a111249dc00522a924e60028d3a925700147f4491b800a6672124c0050491245e002955891ff001492f4539800a14e247dc00533cd235e00299fc910f0014af44883800a5e3a43dc005296521ce002931490bb0014bb74857800a55fa41cc0052f7120de002928c904b0014bb54817800a577a03dc00500f511de002847684fb001413e4805800a5bb2080c00502010a2600282888ff70014b9e451b800a146a3f9c00529a903f600280fc8f73001470c47af800a56a23bac00512551d1600287748e6b0014ab44721800a54ca387c00525511bbe00292928ca30014328467f800a4a6a32cc005258d18d6002926c8bdf001493d4527800a394224cc0050cfd11ee002873484f309e40fe80570b3616cc24e856708f6149c31a84d707ce2bc400287990ace161424c85ef22c634d41cc922525120e222f7cd252d410f9e30f8b33166e2c2c1f385810bdd18d630b84cb0c6a2c5ccbc8b0a8c6b00144bf879911f60854a7a839925ba5004bb6961b26ad149e02b85b30a4e132c26487a48a4f00140fe80570b66166c39887490a4e48dccc9878109b60ccc19a840f023601c40708fa888f709e40fe80570b3612742b384bb08f6185c26b989d0bde161457845ef8bde185c619861f16662cdc59786871071187e3f9870f18e5185e29387f30f7231ca23dc0570b6611d625b84bd0f4909e663d81fd8ae2015c2b381fd028609e430b847b15de54a431a8ae50976627423a8ae088f7050c30b8e2108f5185e2cd85b332f914bea628b4f08f509e600281430b664e6c23d861704f2374c2974617800a4e6c61a8dd30f5e14be8f590c688f700142d994c5070a664c6d88335308507f602b859b0b66159c0fe847b0a5e18a4269452f800a1d24af5923733261e0426d8333066a5c6408d8edd01c23ea43908aec89a72b849738ae288f707f430f8af3000a1e6423d8d352ff2196223dc7af186907f6002879900ae166c2d9849d0ace12dc25d84bd03fa1e94314847b09ae57dc8b18d35076e14bc48a88dd15da1a14592992088f718a457687452a522b9223ac95515de2bb42698aea83fb001402b84bd097612dc3cc859b0b66159c3d287fb09fe135cafb91631a6a4c8c28f86ef0c825fe4be5811708fa11d423d86ed145a0e6418583130c2e6014c518d77047607f23fdcc3515e61ebe628894d18f11e969da99928e630014af547218d0a1abc9728af511062c0a377cb0112d22ce459a84d31661015e2b880568d1b2414a6f94dd07360b7c36497ab24765fec34646b98796521a346d56f0f11191608c91de8c6b3884a158ae28c5316143948629294e4c24cd78b9917e23022314c5850e524c249a18c6a8c4b0dbc38e46078e521ddc63845ef8d5e1ad468b45df8d0a1a4452f419f833e29422ebc5d70b0a17ba2ebc5d71405176697285df14dd157e30385d91512297c2af8a028bb3175c3bb85d88c0f2a8c5468a070e1e2a9a2f7c5d91511175e4fe8a070bae281202bc4f700ad14de36399268a5f19143124441811a1102293c731166513ae4dc8c5d0afe3142146c53709d503fe002858f277627b407f86290a4504169a18b9717e231a202bc28d14a20a34520828d020a015c29387db0b9215e4c978a4f148e4fcc52245278fb617242c9992f0e920bcc315860f0a8d0a361468af100ae041414687db0b92164c361992f0ace313c62d8c43272a22f442388992c161fec6058c430d7e02aca43838d040e0f1c993948f0c19111e0af903a8767576c627428d851a041402b87db0b92164c2bc992f0ace0ecc6188c2915c21ce443988c10fd64d2c48b99d916a65c1c5c5936d2c162fea1d9c005051a041402b87db0b92164c2bc86c3325e1e5c348960b02860ecc20b85ef088e4b241c5852f0d3a56c489797072cd64aa42938b7d24ae2e42297c0050766050c3618797070e411c2979081217a5c24cf380a31f0601a4032801f003611a408d83df1f11111e1d981430d86111c297869d2b625c1c37f934f0c1e149caec45ef8af23884577860715cd0ece5fe836f0765149eb8285268a5f050c1c39047217a42ec2198f00888f00143618797088e679c03480673101149e2708f87015610cc76f43b39882181c61c428d820a) (ReplayFast.packedGroup 6 0x51d40aa964315722b7c58086ab28e1089e3ca853b096209a4b1687af0b461c5a10ec4b10ae2089cc84962d043a4c4c50c83a30b260b142e5834908ae17dc27d84e9026619921a4c571044e12c41628cbf0b950b1611384b10a9e152c30383490d364cc49d1936505890d26113962d096215c4c84821d14320e8c2c985a50c0e549c22e854d0a5215e4989842d08ca0db4248867706920ef41da916b0d96111222ec4b1044e2864b16857132120e8c2c985a50c0e152c2a7854d0a5215e4989842d08ca019ca9780e501364ebc24883bd076a0ebc22e46078ae253aa1d1c4b10ae264242e096150a9e568c38b42278ae2089c29d987d197e15c4113858f0a7661f409984b1305e568cbc24227844e1f6cae9931317222e745c983a31735089e1138b9b26265d7cbdf4227844e4f049898b91173a2e4c1d1c61d171d089e3cd821d262615c425884210fca164c9ad998f0746181c5c88227157a15fc5c74607a6b612c421095272cf90e8e2c985710745089e160879b0fca164c367933b2b1e667ca93822726062cf2113c79b2b7a089a22ec56d08ba2f245ea8bd90c362dba22ec56d0c0e1174556471d8ada1dda22ec3770ada1fb4303845d15891c5e9898571096210846a684972f0a49fc3378673131260221a4c5290a9a19041de84910ada0d24903461d957628622fbcb8117062e1c5c48abb16fd12465e38bd317ae54845ed43b58ada0ed21decbb717722eeca908bbe876b453c8fe8fed23c618741f984a91142227443c899b2f1a0ed21b6cb8132fe2e1a1a4c3492fea2f445e58bcd2f262eba1a4cbc5307e2f0a10ed3130ae212c4210846506920874101836d09222f1c5de8bd3077a63bc9e0859326b62f5ccc79527078e115c1d79179118e228c921886d242a61545e7449186da087410f833d2c5a57bc3ea836305820e842488ac92d2e20040a190a289232af4bdb8b90877b0cf45de8ac717a62f6c357937b31de4f9c43589270ebe2eca1b6c3492ba62e6a10ec349067a4c4c2b88421077a549c1b6935b0d361b14ae993b9178e2d1c5ed937b137e08741d08db509310ef625884212cfa60f45a3436d8692549c9ad836d16822ab45a48b4731ba5eda1b6d52726b60d2419e93130ae21aa4cf78a19075e0db45648bdb17922f54cff837f17b22dec4009179317e5bc21b6cb910d520db45628ac733fe08821b6d7b706c657bc5cd42c58d361b149d182c52c190d261b683490f360cf49898571084217dc1de950f2a4e4ee42bc858f0e2e12445618abf0e7e50e44f8471797921cfc345879b067a289c9cd871c8bef0db41a4833d262615c425884210bee2f2438b8b4933de59f40a18a27075e0dbc2b68ad92932437c12586d9214d1c5e564833d100223ca2fbc5f707222af2308c53b30f917de1a485f70b0a2af22fbc86313e20d243cd833d0923592cbdb43bd867a2f545628b850b0a218c511436d86924c4c2b884b108421b3c9e0859326b61244a9383c72cfa115ca8783af077a0db45e1985311e50db6101836d0bee2f14a4c88f30c220e2cac78bcc8bef1ce4ae18915121a233446c924322f221b45e0985524290ef65a18b59168a186c5b7856d14150d262b884b108420ef49ad83492a4e0db4b3e8b40877b2efc5609313176e1cfc34583bd17721b1421085712a1e549c68f858f175a1d842bc8391067a1eec48f87e90f3e0d8c56e43bd8d5e1c5c50e4349a6262edc2b884b108424f049ad8bbb2a4e115ca8783af2bf62ee210ec21d0cfa19ec339866b0ae260bc2c792330962549c24a933b0bee00fc2c98579077a11945688a2109b657bc56e8bdb26f62ecc5de8349059a27845bc4add82862b745df8ac133ae287256eca1915b30dbc860421d8286163c2c9866b0ae260bc33e86730cf62e0450c8b8916fe087451095ef170e2aee39f9438843b2aeca93867b0ce619ac03d821d28be5c7c0108065023647fa568c2112c892b36283850523412ade39c94229567160c2c28cdc956313aca984a9989de177a269c4d315cd2a462cc85de94f31b1424b4a6daa7e6202532c57f0b12331a51ed1d12262057482d43b1899613241d84a098a9a177a213c427198125fe87e8ce68bdf1a742f745c98fb612ec2e443d7a5fa0f5c01348f5ae0e1e9641c93c526b11b7e24f8d2f11ea1b7a34ac393171518b6343869516b5187e2bf941502d9185e781815b1dd917262c985c88bbf15cc25e45d9a99e080490c45d7a44a2e5a2c3c06703e2620a2b0c207298e1c6c9db455fa7da14ba25ec4bd00ae067c2b8859b338a64cc3cb8a3d09ce1dd2297c94d1ee112f602b85b327c6067a23ac57f21e90ca60f1947f0651109e2c5858d186d0a4e9f6829312d10ec69da8788833f0ec40cf8ae68763015c2cd85b303fa4d344a686751f5108fe6518fa883fb374c21341d581c250020cfc1fd14a207f402b859b0b66159c0cf84cb099212ec26181d5076211d411f94d10e721d642b394a288eb159c5328a751552106439c93f9121a4c3c2b085831411109e4a6851083ab294c0ea87a5047d067e2b8819f03fa015c2cd85b30ace177c52984750bb2109c2eb44758b3616cc25e83b10ace135c2af43b193da4eec0fd83b0884f22fca629630833f07f402b85b30ace15c4529842708ea067a213c5df0b0e17620eac587084e4b9c0ea41fd8ae207f21f3c58504f3)))) (q (q (ReplayFast.packedGroup 6 0x25343a78155287e163c301c4d70c06148a4f9c795129a15cc3a78155147103febaf80fe8693221c2b9874f02aa50fc2c8858f0af227ccbaf979b078627e41b183490ae61d3c0aa943f075e27fc5388a051516285455449ff86c6294c6c789ff2f6e2a124fcc5790b2227ccbaf85730e9e0554a1f83c32f360d8c1a483af147628fc6c78a3693ef68ec46b43498ae61d3cb8a834893e703fc4f985730e9e5c5452640ff8ae61d3c0aa943f09ae1e543ef80fe93e715cc3a78155287e0ebc2c8858f0af2135c3ca8a5f14a663546c78923123e226491689f313ee0d8cb1a8a4893ef253451993e713ee28c44fc4a3394b229a4518d4b914d527ce2bc858f0b2215cc3a78155287e0ebc5298d8f13e628c46078a34946315e4c6a892311321abc3ca894d146628c451b849f27ea11c42d385ab014e3fba52fcaa91476297c57e8c871932285620d8a1494bf28145458419142b0e4435797b7299a66a41b185651246603438c990f1429296e5298a472f6e28ba03dc07b085128e626b9604944f0b04008444fa3b2113a511d7e110c128762b597c4942711ac7e647478e8e5982501c419072d0be617c88368143094405049f187f256624dfc3f902521fda244c489288d26e6a6896d5151e160c53a489f8f5e45fa2eec5050229166e17b847a89d31014aee8605300d0f9668183e48327103c7944011802226fc81b40118326442c50189f1002246242cd85ad2322462c28285df0e5e2572008c5dd23160fe42748fb70326442c4f88a030bbe00fc8c2850700224e422eec19309de280a274c03903262a6450143bb901e3a420c9d0ab0326460c27489b8832732d48c48a13075e00cc09980f532b61d5c50e91910b3e1694bac918b287e5c0cbd584d90246540c79b8fb72c7e03b48c2819308ca5ff41ef419387e600b425497ff1142227c0e9887910ca0eecc5085dd0326087c0d89158943b32d48c48a1307e619d47db963f02ce11acb7f4a13885a10ccb908f36937326e4cad4a039406442a23cc479288d280e50189f113e9282e1b48a2e9407463c0a690ab2e063cda4f8c9bf02e642ac33a9108939b0094bc049bf9c8a2532187c30f0a71262634e8a5a92ff0fccaa24541822e15042904949959a4672493cd5b1eed1e2610082a325991c969cf834f30051876613857f16010ec62a187e3124e1e2430e813907625fbc383461d8a861f8c4938ebf0e4a68ec30e83b18a861f8c4938ebf0e4a68ec1d849278fc60ce446443038d36108436293af00f60c0cb1548f780be01740bf48f38fc6664a46fc8630fc61534a07405780ae172a431c54d0fc61d2419c94c50ca11f263d98a50848f039412347b386d228a229fc53f0f0d1eae2c885988eef150c08145998bbe17121e6c3ed08663f741e644bd8b3e166425e472f80764f0a38fc4cf0ee911763b1845c8d9f1a1cc2646aba49653645ac465d8f32252a327c9cd1c1e013a30ec5df0b95181e39c8759314917de3ac96a72aad14062ef85c289231d2423ac4d708f511761e585cf0f26134420d88f72a0e1c7c44a865d0c9d111630a88b8877b173430d88de876b1e544a543a38dce1262113c5011d29067e3d585af033d06de6018c091b1e30320aac2270e9e15cc0aa87b107460dec3d6962d076a5e742dd9171036d0ed63539958836f089c3a7857302aa1ec41d1837b0f5a1a9cb1693f52ba6153c2a6853b2f3a1694bf7817f00ce037461081b72f0a0ed44cc8103192e2bec2c18c84876b33dc7ae8b628747089c29d85730e9e05543d686a70f6258b49fa95d30f2a153c2a6814307465e7c3d78f7901460294a85801b1842046ca568f4515f63cac58e43a3844e14ec0a185730e9e05543d6962d27ea574c2a7854d07461f0c2dd85a52fde05fc06e8c212f0a11141de83b4888b040c67b897f0e5d0ed66478c9708ea2bea1d1c22702861d3c2b981550f620d8cb1693f52ba6153429483bd18522b843da83b50746304a1dac7b52f6e0ed21dec7c30b7645c21dacad71822305c60a85852a410e8ebdb90f10ad632b2113c5730e9e05543d686a70cc61ec4b1695d30a76089c0818a8914fa297c50983630746537c51c43a389a2080c3e587c9071615e495b422782aa4fd4ae9854d0a7614a4529911d044d0d261a48a88844f29345279521149105560aa87d50b72574c2b9854d0a7614a41134349954a280cbdb8a38858b119c541875d1551089e5238a4d149e294c522911d072e548420a84191492501452041558faa16f42d185730a9e14ec1d18ae70faa0ed4579853b0a9a15ccae985b90b4616f43ea83b5077a089c0aa86a509e6116420a839715d905560aa8ae10afa0d220aac79516721d74222899902aa272c8924155960215ac20c874f0f2a1ebcbc287b306c60b14a2781550ac62b7a162d95932be0b12222cb01069315ac8764227877a0ed43ea95d30ae6153429481432f56657c1a48fdf2faa51d4113886115c62bcc5748aef17ce2bb21a4c53b0ae616e42d185bd0faa0ed42a5854f088a2ac41a44445a7624b740a18d7528ea198c35283c501ea25244bf8aa115c10ef61da853b15c90ed63ea85bd0b4615cc2a7853b07472ac43ca83a30f5e5c0c22743a3a3ce0d240a192dd27625eaca71810706f6009c7a1807f22320db60a8814f1e3d0d2693a91e6858b2c6456f8ad316725b24580415586fe) (q (ReplayFast.packedGroup 6 0x271436588572ebe050c1d085490daa190462f90ce801b4d8c0068795026a1d3c507400d801a4d8c5ef400d801a0df4c06400d801a29041b38bfa801b30d435786a70eda0034cff8a60801b1a9c00699ff1829003600699ff15f90036bdb800d184e08b464c476d8d5e1d645fd82cd2cba2b822f1c3090655147e2c7851e832b1cec30d86830eb2248c49088cd11ba232c4bd91790bc6648448095f10eda13441fa8195142117e62fc8c56875b0c0c1d645499002152457949cf865a06a41954261811609824e4d9330b9526be3e98ca493534d2451349a1b06616ac48249978aaa564a4c2c11f130a04524c8c3f907fa47a24c7c6730cd603843874987929a56ba2d9c37b1aea492c2cec59d0b5f16cc2db85af0a0125c6107981f2e06589236ec7571d05005600a86dc88bf005422f4333802a0cca1dfc015077d25ae00a8a908b3300542cc4057802a015a4b2c0152899140600a8500897b005425e47ab802a1eaa0cfc015033d258e00a8ad087af00541eb495f802a2a622efc0150bbd257600a8a0892b70054abb4959802a53ca317c0150c5d254e00a8a0692a30054b62494f802a5b1a49ec015224524de00a9336866f005419b42b7802a0ada47bc01526c90ac600a82b090f700544b8482d802a55e2376c0150dd9208e00a88228f8b005492d478b802a1e2a3cdc0151059084e00a8212812f005404b472f802a647231bc01510f5187e00a91008ab7005492c4555802a3b7216ec01505b9144e00a96d089a7005492444b3802a518a24dc01526590f7600a9538860700549ec42cb802a1552161c0152769060e00a855a827f00549a84071802a4bc2030c01525f9017e00a92de80bb00549824027802a009a01fc01500e100f600a9463102d00ee18184b280731ce4342879d1226232c48a88dd11b2173c35686151c52666c3ad981930ae00e416586db02521054bd088e51066099c0c181ba80731ab430a85132bfe1b6a00cd5f92d9d005600a8958802f0b7c18c40158586006402f805d007e00f400b8015007200ec03088f709360f7427f861f09a616742d38637027e3cc41d0810b06fe0b249c985968c6f0b0c269859d0c3e017c00b93b10c6d187e161861f0b46134a30fc49b135e1cbc24d801909a61f94161859d07ba23dc2bc803f002e005401c803b0d5e1d843db891f124a4b843f4881d02823cc49cf838b0f361f1430f89dc8f8b24dcbe18ed9127a261a3cdc2c30af224dc0a789a90fda265a397c0191341134e47b803900764ec47a243dda762134c24d83dd09a623dc24d8019007200ec7a28d730fc918dea27810a89a74ec416180ff1321126e47b8015002e050401c803b05861f1479843dd858615e400c8937139e27244eb89d50ada22da161c8f7007200ec51940bf82ca402200cc8f727620062031c15d1f350066518895b147e24dc01c803b12b23dc47a2859d273e15b44ed89df147e24dc01c803b017e00641b182c305be0d841c589591e8a3dc42ce939f0ada15bc2bc83dd123e1fa49d3898f12b6017c02e806100c64cc42cb916313b10b0e00c80bf05be0d349bc401992ba02fc16f895b147e1e6c49b805d007e005c00a8019007200ec1af86730cfa45ac8bf91250b5e13dc2ce85710e5e126c1618f7109a618da05fca3f0f36253c4a88a5f017d25464a7895b147e1e6c01c803b1e620e8451c8386929f256c49b805f00ba00e401d806100c6257405f8f711e623d142ce83a1224a28e495140bf9462256c51f893700be0174030806312d6258c4a989650d6a0dbc39c895f12a228e405f98b7129d257e49b838f040e0f544af495d80be005c49e810a92b76714c32803f002e00542c885930fb60504535896312ba256c1e590dc94d7005400b81410fb6017c02e8039007605fc7a24a5f927a0e1251fd5d3135128ee357900a8c9b1d643264a3984160ad436393c8946f1d84c534a35a38e11a48e14113901e20ccac48112927b00f401d833112791f163e28f4494674ec47b84a31807e00f450ac6c10c19282e2c685831a0d28161609697002127fe5278c7706de30224fcd683143127de99d947893e71084354849891af4f5c513449b893600e44b8449f969e127c52847818d7a6742372d56113d1127e5a78a0b0dc911c63588417093e11c23b3c20b056a5e9caa493568dcb2d3c51446dfa8f6560c3c0445d840e117236ec59f1521117e2c984b10a010cd67cf96331b190cce3c285cb0b8a0ccc19a86ed0b2d0efe212801b15a2026437243a98e9e0d263ca8a0e846f316462e8d8f18a503fe3a780ff2f364fa42d3857302aa520411b84d70e9e1e54443894b13ee02641c042378e9e520435284d70f2a08da165c1e303ce1b7211bc45f084a27da108c0cd01a63df4aa48ef881ff03fc1a485910ae61d3cb8a858f0af208446388c57292e64ac63a8c2f32d615aca5a42118ae627ccb1a836327ea16ac2d3874f02aa50fc1df869f0f2a03fc1a4894d075e1644b8a858f0af2135c4fc852308f61bbcd1d82cb05ee49bc4438ef711ae0e0410883a9304e27fc30796e3046e180412e831b053a1c8436f8c0115ce456c62e46df8dbe4e7c2b5964f186a2fec618876731e91b7e5798ae115c61abc2b586870dbd27feb1a83810f2a253495f9575048a0e840618f3115c22b9c2b58f5287531e541d482510c024afa4fcc5730f2a) (ReplayFast.packedGroup 6 0x105c54082610af2585c5464223835a1ddc521822304c31d249cb82f30fb220b42ef93fb28ae1f34a8485b50616251445f86de844706b43bb8a43109a1a1c179860f309a23b4970888d0af21d2420b8015148e15a4bb494510ab906b61308225154e06b42bc8a43109a088c50c859114fe099c44a92e104e9099e2bc84170d6211bc1e383cb241e2a72111c2230b2229fa111c78d0af2105c358868706822a7411183cb08de225c44992b911d64ad413386e0868315e43648b11117a09d69f28a8a84c306b41128a43109a098450c82750af2105c1a08a9f19d2164454043418da215e420b8b11117a164454689f5084a2a0213ac84d148615e420b86b10d0e16444fa8275122a243444c88dd261e11bc36d83c70c1e1854c488a7b33422a1a13ac73904e909860d685791486098439c89f5015611c444a87e904eb676c5234261844a29420d6c84d148608940d6842d14a2293c9808f94835b06b4af68a4a835b28bc4008a4b04ca1e5c20b86870d92563c1c58261053a27e45288a4f2b5a1ce44988a29149251e4a5081ad075e183cc2688ed111a1fa421e99c9011624a2130c2070f26105c3588687255e4b3447688eb10ce223490b88450b9a0d0413a8a4906c61f2482381b90d4651e40d6860d075e0e943dc843d12c60982193d9331015089611285d50faa5b6a112c44b149e17542258a43109a15cc301878f2c6a1d3ca3984170d621a1c5248327141a1cec30d83bd044a2312301c74d2db517563a7857309991516301943e899b0d8c2258a43109a0c9c2a284cd148e0d8c1938a4f082e1f542c887ad286629143538a4919d21344506861b14964b241c585d506f64ffc51745d586c628a44a1883f0ba915164268a4308960d8c1938579099b1f54967432794a60c9c2c08a46864f293c5298759082e1a1ccb58a3b12460c9c46e99210c1e1854aba8a4a864f27e450c96ef064e28ba225d9ff0ae61f7c266844b0a9a1702225c545089513362a286d5085a1f7c225924701d6133420793ac8897112c2cb45458fa61a9c36a88510a8a27e400848518fa6561a2d6c5ad0cad2006c198a188edb177c2e5474d8faa294a346c38d0836160c92987190e1a1c4c38d94448d07290c1e58a4a88971e543ef88c90895195e2da85de8c9f5f040d945f18d9a08541cc81cf2fc910962bf9616837706ec41d8d308667513c30f40a1aba6657c3a7888729ea17c405083332c420b04a98842486670284a7a95d332be193c9a494f50e9e17c4caf96970b0a05cc443944f0666312c5268b9717d22d6c3b08393205e533cba5856b12461a0c61f4453875e488a199d4f50e9e17c4caf9697110e513c4fc84ab08a658b49fa83332c0e569c9fe93d688a71abc3d485bf0fbe5bdc32b83972c0e231c20a8459280a114a327c0a10e9e17c4ae9995f29ea0b0444384eb084b00442d590a8866758b432740a18e9e17c4ae9995f29ea0b04443944f01420ccc2128a1906c629345068a29148a294c357839304021a24ce88923108223749e382311492063c3a69432884b3bf4b1896d31efd0cce3a785f129ea221ca27995f0f2a4d24b4b85850666312c5268b9717d22d6c3b085770726533c8178425124615ac341c8cd27de3a6c98983af1b410ccea7a995f26921d3c2f896970b0a221c3ca86af13f212ac2bb842502aa0cccb7b8657118e581c74d931308a70ebc83e40a1a9ea574ccaf96210d061a94cff944f32be574ca7a82c113ea3bf440a96d32c621a341a6838b0d061d3c2f8888705be54d40aa8af308a61c5c3dd891f25c21db491880a106311db6160874f15ce1db41d78e9b09fa2b8c267981c8e2f15e438b89988edb1e543b68da3084a20dc8c0476d9116248c46688dd0eda3cbc59289008edb2b3c55a9223164d1a364fa95d332be53d416082df289e0d844a7821b2c62588477e9863013917c61cd85f08d0727d4ae9995f29ea0b04a27962132b23bf2199c7df0d1a0cca173c4db05ce11ea2f8c9510811161ec1297ee8aeb083cc0797c10b0e06ca260c2df29ea0e645f897ab0be24bbcb5a8314889f108449543518c660d421edc6130c2a307a1bec56d2acd0036268857d2799002e2ba995f085a003400581430849002eaf7936300160656b1893228017065400581550a01002e0ca857526c65d7c216800d0daa13041be89990eda479c8ec844f2c6202641289297089a00bcc47908f21aa3e3c804909921523ed408f800b213a510494190f286fb0df40a141c58d0629220d2c1a50a6a54640e2921e832b57bc1be93630eda0d8cbaf842d07b60034400885106c6050c4bd8795032a2b542c290f50f4e19420cad7b712ae2b8c4aa8581115265ac0ca8ae528122ba24bdcbdd2f6e2b2a428cbe50eb21abc6008ae7059a5972400cbeb18b225ec400885092f72bbc1c88c0890a366a448f922d10a1200655998668edb0df41b1876c87b74d8c1ed861f82660ea21edc00d07b6294cc1b857502861e543a78155290210942e1975b15e615dca4289988aef4764297442581fe165a1edc3db306e30321edc3db0aee2fba1edc00d05d20cf40a183db02aa109426b80ff19dd10964cc859710010f6e00685750f2a67dc90794bd07b6109430f951290030cf41d08549219908b61d094e0801b003411695ee8edb296c4fa422db07a0944918983d06fa1a9c3ca84210136))) (q (ReplayFast.packedGroup 6 0x258cc769629031a5172024c0cf00923d1a029c53b0b310146aa88358809b04b4ad14025a326077c012915c80973a2c4a640499d16035c06a80c9236a45ec7e697092da61aa4221823d08ee09f4b294025a3263a2c0ec81e303ce45bc8bd91c13232041c2f640098bd24112000c0091cc613cc7388049004a0024731812b1b0613dc73a804b1a6e00046ee8051019e05344c240018012398c0258d371b5a0124012840700aa174c2e785cd01d604cccad803f05d2074c0008e03033a20a44188833116a14c41fe8e7f08164e2c70e400183a60124000812b1b0600cc02a81f503e607c473f8e471c6a034489f404b8012398c012844d23ca36b2024c4ff004a0024731812b00a6360a000c0250012398c0958d83005600a4025804d0092380c69b81ab1bba01442798e71000213fc029c5050a0e39e423c8e66804b0094738800909e6398a012ce6d00a6377402c80091cc6009427b8e74804b14a40568dad02660fe402a995b05d2009429840ad8012398c01580291c0634dc27b80e31b5a656c07a972100f2234c27d872f034224f2012c3f90012398c0958d830066015445588ad116222044328885004a399c1ff80ad0a26570469b80c501d2037421a932b1c6a357c25782a5314102b6459882f116a04ac6c1803300aa174c2e681d300b6067406c8e0303e238d202cc0531bba04ac6c18505037d014e0958d8300a605646d686751abd014e73681730a52140406b83f90012398c0958d8309ee39d402984ff0a0e399c3b994471abe1194056880d114a12a421a8058815b5c5c02ccdad2e0634da029c12b1b060154d2040258ba2173c28383d0801317442e68009004a25f47384051825601446c14025801217442e680251cfe0fdc1dc4025801217442e683b9082204dc2e985cd00b2014c1f983eb1cda399c2698e35004a37740c980eb106a00fcb80882b1c0606740cd82e9043e08a440a8d36804b04ac6c1802500a305640ae8dad1abe5e2473c4025882201540128d5f01c202b44198e90804b04dc2698e35082204ac6c180250f363ca4723824d1c3900962e985cf01ce34dc0128e1d04da089c0de402581ce34dc0958d8300aa181401284bf1a021de474240258c0a5e2ca3d802509fe5774132923d022900260958d8310fa21d441d899b025e377400483e900b20fd41f983f707d639c47368e7f1cce014471a80ad01c2039c6af8d3702b23a54b8b826504da119470e978b004a5772056c5d30b9e04dc794838e80a300241fb8e7f07e639b41fa8e71026e134a004c12f1bba21f44178009018a01446d64009805a21c40048e710256360c01980551a46016c0568e3503ae07940ee8e1d1cfe380c7068960815b04ac6c1803300aa21c4016805b03a60024738813710ea22042e885cf0f8a39b40568d5f01be5cc473383cf08ca50046d640ad801239c409b812f1bba21e43ff8875110200b40568e670386039469b80752e3a13bc0a68e74815b17442e78469079d00262e7812b1b0621d444082f91cce00b4438812f1bba36b4407899b10fa230c417803300aa076c03281351c8e112c73f805100b6077c0ec81e31c06387471a81850c0a577447e8265050239846af815b2436002405642f98a0e4772028c5d30b9a014406a80cf1c6a34dcba28e09043e066c70141db825e36b41d781db1a6e0be429488d32eb10be629485de83b704bc6ee8dad0a5221e43ff81db0bbe39d20edc0cf0a520ebc2b3814d2de65d640399262825f21f441d8193025d070e438887d0256360c01980550b9e100cb9881d300b6036471a8fbb03e238743f88e028327173c1fa83f307ee0fac7388e6d1cfe399c09d80eb03265c0470e938b1c0504be097843f1ce104be09781bf9cf216ac742412f90ee22b40958d8300aa1414298412b825e398c09583071a4620da097c12b0616398409784711c3a0ef473885d30ba2173c2e683f501e606fc0ed81d71cfe38d41dc887d10ea20ec44081c304e6357c88184051cce0f4427f811a8257391c2388e1d03b2348c079812b037e398c08582f9065506fe2e985cf08e238740df883510ee0ef473885d10b9a25f2238c3bd1ce2348c2e885cd061a0c44723812b106e398c1fa83b910fa230c2258e7f08e2383423d84d7138511c6186812b01e60cac085444b8b9e17343b481e707fa188a21fc5bd1d090ef6098843e80ab01542e985cf0b9a112c73881230252360c723830d1c3a06fc41a882b2c620ba417e83bc8897047421fcd2314010ef60ce8e02871f06fc70e43458a4a309a1a0c2812ee90bde17b8a0e8543433413acf8502ce3ff20afd07f02be3e02138c4d7102e58c20a9c2670ad618b420c815306d62cfc13896972e920e3c38c870d0e261c6cc7d427184ce054c1b58b5b167e0cf41b28757208e0d8c31682750faa1aaa0a9c267056228740a986b30d5e0d7435886ad173a12ac5c68b9509ae16520a9c26705622874101808d083218b42b5899f133a2e5c14f82a10d7e09c41a2815310ce2bb44478175087e3b042a942b18ad610642b1862d16b62dac59f4275840e1acc20c856b067a173433090630e3e0d92133c9f914990986158820b0d5241dc12d809b035200fa112c775073612cc9104223a5a629120d6c1ad14a6089430c8a50835b06b417986871486183cc268223035a1ddc11282670b220982133c8ed25c2) (q (ReplayFast.packedGroup 6 0x31a461f930d180e312c0a28aec814b1e544a5826328661d5c3a8991306f609840a187ad0d320d8c0528ae117f630a4613857f04fa30d414895cf0b264f0432096c321e50a46d048c25084a1ac4408427d8d5e1d8443540a584c2644c1bd82630eae1d440aa81430f2a0dfc3d68663014a0234784827d0ad6300213ec26132260dec13181430f26080c7958ae7188e09f49228c5c84fb50cc62985cd04c2644c1bd81550eae1d440a18263011a1e541bf87ad0cc60294783827d052232d42e242918f2a15e42c98c3911c225342838eec84fb170478285933055029622880a501c6172a131c2610eae1eb434c991306c60dec3a8837f16a62d445ab82b1155e0ed45aa970b11824d2c9f3890516c10986131991306c60dec4fa8a2f148e5edc13042638eae1eb434c8a4c84c3644c3a887571482294c9f184cc849b0b041338010847b1bcc13d422781821b1438741f390be17c20f8c10d129105f61f9817c83db13e418241dd8de627aa0edc00f1f19047e247811e83a71c9c17b407b90ba01ea0e1c36f0f6506fe2b68728837b1e6428c41bb826e28020d5c3ef132106863cc82e6833b1e546d1419b89ae15020c9c2e3004203ecb9d418d873253a20c0c87f05d505ee1a8976482f315eca5b412f8f224ac2095c1350941047e06f89b2822b1a6c22c407da8be01f2073c78b09a61702067d19723961da48e940bb9e963b9c0b38ef2813b15c41e194050d42589c2ad40918d521e5c9ad87af0b2616bcc1740838b224c8a037c06f0a7a1cba040cf510f5d003e0078dc70f5d003ebe48dc7129a401c784908d224a0244174830105f6425c8598081013a02b477e8229001e432c14793ed21be077c067811f006600a46e396c107f2020a056c281269d0276892809105f642cc180909703be371c4a6809d01050206892809105f642cc180909705d2371c4a680810107272c8724081a00e426c0ef8f09211a033c08f80330052027405690df01c24fb41328ea510661fbc1f480bd27da007c0418081022902b60c081df07f206ec7298265269e429a04ecf09211a033c803811f006600a4232800321b211f424590df21da32a405685dc81233c2484680cf224a371c4a690070052027400f801b01060204937810b216601b409b90e50122039c05d8dc7129a401c08f80330186045486f983b016613fc1ef90d8822b00cc6e380b321b25cac1f084ff31e2180494e849907ea565c86940e7a24a027400d926f21660244085813721ca01940418f09211a033c6e3894d200e047c01480e71dfa04540618265051e0a44aaf962f212e08a40bd41159e12033c01480ba81cf0a0406080bb88ca039c00190df08fa4362048c1d903be078c84d90970122429a04ecf09211a033c6e3894d200e00a404e926f021642cc0328137017a02ec872811503b2078c84d8281214d045607390df04c602cc86c40e7823e00cc1fc80b3253a4364282848b21d9027604e90d301ee371c41b409d822a5c9c86f908d01ce43941fc80f701f23c240678dc7129a401c01483af086604bc2e5812b013a5e54450412f88ca122c86c85070799027607b80f91b8e4cfc05e8efd013a078c859412ba1be43941fc8dc7095e12a436a8465267e02f47a9806900ce27a4a03864a81cf039c08ac0f11e1242340678dc7129a04548928dc71395045665490ed200e423408f90e50a0a0eec4f141119332165c8f340e78b461f0a068c48112d2263c23b40c9882207d4ca040af826a0bec0f682ff141d02b61fc8813101e4cac4f880d71e39027e26b88fe813b2744a91408f88223ca202cc0672fd50156132826d2c3a3dd2025c2fb0093287cc14402580b2012402a91b50b52009402585bb0cae5b6cb9491bd00eb27d458b856d161d01660248055236a431c2d4804b0cea627a02ad0c700aa595c0244055809201d402c91bd32b61d5c0128069018a03a406e80e300223f347a38029086a1694025904f006646dc09183f901da46c49a983e307be119402a97fe80eb016424e85c12e063d1c8df8059237a012c82784f3235e0fcc09286751f990166025904f009213bc8db812309ee46bc2cf86750ae246fcb948fcd2e4201647a340258092012c82784ff004a46bc29d91b70246431ccad8757287e5c0c7a385b5236a034c2cf86752a5a284c8df4059818e11aca96402589e6012c988804b209e46dc09184ff009200cc02c8f47005216a48da80d330760094cdc801103ba431c473915c80ab07940eb91c10c0a45ba024c0550096413c893811f009225ac8de80591e8e5a9403a84f30b4246bc8da83f32dc25c3203ad1bd224e01242bc91b70b96127403a9789218d01d6025904f224e047c74480011f9a40e49e8807502f2207c410899b10ca02bcb9c808f082e1afc21c82010ff2226c23783ef0a0e222202cd703218d01562cc853b00aa03d48634055a37e1664893805909de171c27991af09ea152c09b804b209e0574085809d2e565c3c7e68465013e0154863409fa37a3d1cb5296fc813b012c8279127237e057404e96a513e9027600f85c701ce027c04e961504c25fa44f394570e2d01662cc84ef0b8e13cc8d784e5224e01248df804b209e46c428490c701ea56d402c91e52752015603c82dd00a901668de804b209e449c0ae811f1e8e5a948888437022101562e3807901ce5fdc8f280270d52) (ReplayFast.packedGroup 6 0x1d520f3c1b30b5616f40bf80eb01ba0314bfe80590a260124bf7995b2c62042c8708f8f216a008c0f38f3503c60bbc10241e7805e00a485490e703c604a41fc929d09fe079a102cf0b03cf00bc014843521ce4024076812907f20c1a0d9c5ab0b6e06cccad90ec836701240d996311bc506cecad81258b5616f401681a102fe03ac06e97fd00b2144cbf79631021603dc011802101f2124c09282ef07c504962d585b700b21b2c24b867d024a0ccc1af87e50712625c0d998b8824b4d041d040f9a6222662016c0f90b5600b402c804902865eac03ad30324fa251a016c0f90fb61f542d585b70b7a06840bf80eb01ba0314bfe80590a260124bf796310216020c011802d050e0dfc078963100ea3c1476f8f071dda0fe40b395c480eb58c4062802900ea3fdc7b090052006078c018846b025210d4c00407582a2079c282812500ea059c7c541e7acea42fa092c435024200cc01480c50a0a0fe4c1d8c27024a079c1028f9086ff00bc8738f0b21c242a48048129005210d41fc81e301660c1ebff973321b50a1e85a90b101d6037485783f91f023bfc0928ff8805b42ccb18830701ee1e5c22a8385169e20dc8dc90a1217643947a091b31f924b6c0f1802d02524e3a0a2cf8d02ce401a07cd7fd06fe00542d2814506fe16442d28015034205fc07597fd00b20124bf7995b021603dc07c8287045e0e248248024850f0a1ca56864918421d4c930428798e20eec27e87531842537414343bb8f2e20da1bfc0590092515cb18810b01ee0084a80433ba8ae55c4b084287870a2d3c81841a180924e5c0d042618ae605120d0c1a10f2a287a0d0c17f01d603740249631021603e440287491bc6664c2a681a1050e19bc33c85ab0a420dfa024c26102fe03ac06e805906760124ae687950f3219bc33c87970ffa0dfe5a78497133239f2130c0150b56656c13080490f321ff45a7802483eb4f7c2b69348837b083cbd79703002d061e53e8ce10ada33ca00bc1870a9a005a0c3c187037a57d412c801706620dfa0c3c1870a0106f60c38501041e07d42ce8187002e614412c818f20ee06f48a194ed2bea1e641dd981f05b224ec33a97fd25ba22fc24b83c513322a841a8860f148230a4619856d2b910eee12c95f506ff016432741f5b326005a0c3c1f5002e1e640c398690922005c0fa82592bea0dfc3a5929886ff005c0fa8187041e0dfc25b82592bea53b4c34835f0c1629749838e3086ff083c0fa8017030e61a41af98b320ee57d412c993329c638c20c3c20f2bea09640c388e706bd07d63cc80172bea09640fa820f316641dc1dd85df0b8a1dc41de873306be0404307818f037a0f344a6814100fe042437683cf22320dfa1e7c3cf06da1d521e7d30105b90f363cc80172bea09640fa840f041e62cc1dd85df0b8a1dc41de87330ef653b494c92bd08b60c6428d9704877b07d43cc88170dc90eee4ad85bf0f0a5f0474943b983c607648b3430b8bf231d2095c30b0c3a327200bc12b04b257d41dc92992c62005a1dcd851041e62cc0de881705b21e6429c87e50b3232d427385c0871f5b0c6258c3f15da315c45c8c6886db44641b68f9886ff18f457843518e9211ec2728786869340547779019204a52bc807433797b22efc5d08bb527e62f6a154c28d137a2cea115c14b2042015602a947d2095015611581332fde40cc02a8349061240b2115c14306c6489409997ef20660d8cb818ef504565874154904111ce096459f42a982665fbc81981e31eea032c11582a9066e32d48324349b2b6364483885ab129641bc0a1825515610cde4248865109e00a47ba83072d2226fc82e84f320d50be62d582f933250c2e613858b0afa2be2183c03322510be63f1833910c60be43b643058e921f8c19c830526521942182c8f30a9a159c3f183390b960be626584c905f10bfe8a4913b0166409217cc337026a201217bd30114a10bc67738ef302b23c5202bc54d00ad0bbe00d80210c890bae1d086d330960c64b0482e7851e5ada0d4ca53149a29245258a450d06681204cc75729020264083896281331aa4a2e825b04be06a404c809b00ba1cba038d53b013201c2171c271117d00ee34d803a85bb298c0d68aa285631f6c98f42a58fb6500a11ac60d2f66182a117c69d274656c42cb420580ca025c6104153809e1a9c384404f814a5aec0a98173009e1f0a0c8c74f014a0d22027c0a50e9e1eb434c92752b6a10b40a981732db20644a1982050b8a64cc251858f25ba599c0278aef15e62b9c5728ae927fa2bb20c8c0a52d76054c0b98191040b05542e5419186c6054c0bb8175014a50cc24e92ad0d020a942b5814d16ae26546298be51326065c3a182b1119e2344448884310a608d4117819105de0bc432f820503c60b4498c843c8563574c62b8be52e6a488c62c83af009d0a96052815302e605542e292ad0d02574c3a78579085a1274b188795054a02345ab8b5b0832516c45e87eb111e249421d83af009e2d7450798d532664f8c5b042a59dea056477597891e110a460b98977273d054e0a9808d04c60294b5d8f2284c70294cad826082a7054c2b58b5682a7453c0a98261814a5b64199903482a7453c052995a828b0294085802309b64162052c0a504c21d5c3d6869932260d8c1bd875106fe30bc62b8c0716b615ac41e8a1d02a6241463a86b50d76))))) (q (q (q (ReplayFast.packedGroup 6 0x32e0658fa4856f12ec2cb4285802a671210dc7990c6e086c0134275821207dc2aa863f0e9507de09b855505b204dc0fb87570f3209d4335867d0436086414282b685cb07ec69642b7820e13cc43d4285881a143425d85b907c909d691282d906be328c3cc928f061e16ec2d085b91f5200ea130c239063107de3e281f7197108e6196832f007d08163d78f44814b15cc052409fb13a2ac2044c3870049020e44f8f44809f61b4868403b93ea027c0448083009e2bb457382050e9208e4572997915c60984315833915d600ec35a86d684c3013c57687e3040908e6573804f15da0224102826113ea027c26b82750fba2bc414289090fda08e45714275840a135c3a4804f15da4eec4f683390cd909863da83b11561081604487b50106013c5768ae70f222bbc3ac82610af216045588ae32ba61b1425d8205313a2bc42808ae915d61ce434b93130b9e1ad457084190d22676c48a888f11b223940ff82750b3a3b349d1860f2fde17ec09698ea84eb013c57686970ea627d40418ae7287e04cc65f83af2fde1104381957b155d09860448aef0eb2027c573826115e21ce4a514261809e574c5764239a68e4d0c5754205809e2bb4ae98af1013e0224573873f28d2638c48a891315ca236446584d70762163cc4e8aef04722baa04fc9f5009e2bb4573856d013d0726adb942e81132bcc0278aed0112027eae98af08113027c2bc808915c6013c5768ae7325e2b940e48ae127e65a6c577827515d107260278aed0fb61b0c041940f054a049609997ee813f0224571804f15da2b9c3eb8aef0e7264bc3ed8ae528ae15eccb78aeb15c20f2c34d857105ca47d2044c083009e2bb49e087db0b9212ec2c995cf0f9e5ff402c833b024a6202041c04f15da2b9c294854b2ba614ec2a6854f15e22b94577875d0e72022457987db013e020c57082050d2265bca2b8ab715c62bac30796cd0c262ba2044c04f15da574c578854d15de1ce429d8ae501122b9a097c8f72fa1020e0278aed0d862b9ca01960d11ee0adc88181f9155e2af415f935b0d2608040728ae3012e1afc57485cd025d013e027815515e22b9c1838af1009e2b9c29d854d15ca040c577952915e5013e573804f15e20724572808315e61abc98b891f25c2098457182c3b2e227d2130c08315e6013c5788ae703922ac40f78ae115ca4c4c574873f011350e44fa4083810623ac0448aef009e2bc434282f327821f643078ae30d621b3c36d8ae1093a15c43b685c1197e115c1e082608393135c041890d009e2bc434281c9050a1e8a0e4c04f013d020e0278083013f2b9c1838af08107484c987808915de2b9c0418ae5319e4e5457993c115c5020e0448aef0e92013c578868515ce135c04f8ae325ca2bcc3cb9397122e020a04fc08915de135c45192130e92013c578868515ce1e449e0989d0a3e2bcc57583c707a64be42ff8827071606e430794430a7e4c4c570835908321524bab82c30da607fc05b829a8113013c199890d0112490c98789131196245446e88d915e21ce43428ae712ae255404f8ad513ea25042b68625187a15e41c5958f15d61d6c30a86ad0bfa6064c2b999b0efa1dfa04fc04f06662434044891315e227d40e4809f15960dfc572859103290dfe39c868515ce1e442688b690eba2b8c0c0931315d1027e0e48571009e2bc457389f50ada0ccc48680890e721a143ab82d9013e2b945b48ae326b619d400741c9809e2bc457389f50ada0ccc4868089261e2b8420c81c90eae0b6404f87148393013c5788333121a02245708205032a07221acc4d7081107265738af115c215a4199891511b22b940e487be86672bc439c868515ce1e74183c56d13e90226579875915ce484c45198d5332e15e45588ae309ae6274575881910d9013e2b9808913ea67fc3ef975f0d4e013c57040898f2a2b9c577830701122b84b1695ef0faa2bcc0058381129665245728ab115d20e5c6c7841b075e3a6c5714089811227d4573856b0ae6054c3ca8ae70faa2bcc5a58ae5129a03fc9914307811215cc143c74f01420b7cba84089a5ba27d43a78ae72e0603d414383332bde2b842b5808915e60c1c5728573301a50fcb1a8aaf138e571c0468f588113554404443338f2a25340a196e506660954579433382865c0c4fa8307110e2b92183c6af15ce5bdc1cb8ae1083660f45714287850e1e542488ae501ea55440a189f50e9e2b9c23d84e7060e57bc1ac89af15c20e2c579856b146d0c1e3ca894d28fa5b9418b428785be050a142c9f5076e205c4a04049827201220d0c139298a068213ac63311c509862d285ab33220f0c2d485ab002a060c65f95d72b2a012c83b8aaf22ee1f9a102c5790b222b9c9f98ae483cf2734b7141259b365454b4582850d3a220a087cbdb0156337a078c12502fe037406297fd00925fbccad810b01ee03c40f38205076e009400887fd0aa258c480690b70242078c08781bb106e204c87596b321ad0816bfe81250216008cb18995b02fe03ac06e80c500b2144c02497ef0aa20044871900d216e3e4c787812103c6059c01490f5002a169487890eb086a0fe4059983b2ffe5cbc86e41e782aa09820d9c20504e904960bf80dd0b56079ccad9631024a06cc150820582d205ac7b041b382fe03ac2d580dd005a16f42db81e72c6203e4bc297fd00b2144cc1781b30752) (q (ReplayFast.packedGroup 6 0x21041cc8b9704aa2fa42ce834f04ce57bc6174267ac6a3184526892d32be2d6a12ac03d0fc231d43c787df18e21d642ce875726c60deca3a85b31b765e6c5ad868118c25efc617803b0616173435e85d90832315a10ec21d1416332c1f38cde843b2c8413c8b3a842700f43f2420da826003a0ffc56d281a559a0fad7990ed9076e1c683cb01563f420d2ccc32e750626bfe80590c91057e10682e1034902268238088820304048959152820305a40b19026817f3084c24817e812314ec081403d820200ec01e87db0b3a1f640488c71326e301c625873918ae15fc0af8b970da20e7cc1998390b4630fc05f841b071e31a4b0b82130d6d057e62b8207071a0f54526409182be040401d803d0fb616743ec818930720e2c0488c59189a30242bf81f50e22522452740918fb216743ed803d0202057c0c48593306600ec39c81db0d6607d45ff8c01329a2fec989809126b612c46018b512c3e115c15197de83eb00ec080815f0fb21f542ce87db007a06242c9983303b61acc34281f5148e07fc48a890d2486536c2b09047012229020ffc03d0faa6724c70904701220bda0fac36f25b24db20edc21d171e2e44ca68b8a83131a1401d81db0d6607a40fa8c01188e30e4c578207071a02ac2c48be503121dd436484d9148e08d4ce781b933c107d639c8685007607d45ff8bfd16d228ba0fac685040e0e3434683d5148507a662c8c090d1a31020edc6850f1a040c01d81db18b231345cc8c410afe1b441cf9833017e1ac420d8c6b084a173c45e88e503fe53ea0edc1030e72076cc1980bf0af206220edc685171a2e3c5c88b691431062639c86850312301462a86251495062639c86850d5a18540c48c01132a264c6238c39120e64020c4c6150e721a140c48bff0c4a29120c4c685007622e45fe86250a8d057e080810300761f6c2ce87d50fb231dc0af8b9b073e60ccc1c80bf18da18541d9415f8faa0404627803d181600ec2ce86b30286294462d857f02be550c8238189188602ac40d814f03b506262ce87d50b260244876856b1865057e01d87d50202313c2bf803d18160e3413287db10ce21a442387eb1f82516c6218c3326b6024405393df04ed040601d803d0b3a1f543ec87970b2260cc080894b0a7652141e3815f031231dc5cd8bed059a316ca63886711322364a43886d1886627463641898b2214eca4283c703122e645ba82cd2e820da448a890d11b2490c4368b952b1e0e2c1a1418992e62fac39c838d040e2f941ea8a2882bf1e5c4a587d50b3a1f6c01e81010b2260cc01d9937172e2fa4c5786910d1630bca048c6082031644c19803b0f2e252c0cd853b145e050c078826681db22e430793f707b502febda920f04de1d4c9a940198d0a006201ec03d063e0402042d4e300d6499203ac2a1017e3e3a01ec07505b20e6c01e85ab2b1e1e5c3ba89a108aa0214b9d801d24c5021616c80798fe6330a03ac03d0b561f6c3ea87d913424c0c22a97dd0cc60164c149817071201d412a89472976062201ec0ed0736057cac78079007a00ecc198085041e251c98193670cc607a40f5926483d33efca5d825c810b02140afc079007a0e6c01d859102be3e5c88781652e0a404a0afc5912e0a0d62076c079007a0e6c01d815f215901e601e839b03d203b42c9859111d2504c03c803a81db03b422a41e983d260ca0f8c1f1233a410c281903c83d353d4a37803d0b26616ca004079b0c242b201ec03d0faa0b7c1cd987b007a1f641cd80790b220b7ca9199e3026a606a03cc03d010a1f641cd87d10ce6198cac7983308aa0b7c0c9952319da0504bd580792e76621cb2689b4810b00f4bee87d5071100f619c803d010a0404c19839b28ca1f6c2ce87d92c420b044fa81e905f60b6a0f4d7f72faa5d142e1897909c658e2080c797129a0952042c03d06720214076d8332c06504a042c03d07361f6c2ce87d50f2e2534c19946503e900f619c82d9073651943ab87db0b3a1f543cb85a30b4e164c2c887c1020200f494792dd0282540c03c894d0676021414d81eb059201a41ef80ed0be65b9441b845703d226ec1accf6902b2111a076c9f50202050403c96e5106e115c3aa8fbd234e468c8208f392332467c21980ec86770b040fa89f52c425b9479641f5858217cc0fa896e86730e6ca4e82d906c20e74a3287db0f2e0ce419d960328cd0cee4a68f3086730b641ce82c12c420bec84f42678f2e15dc19c8c5b0f2e15dc28082670ade30a422f855e8673160c133856d0ad6310c22f8c3284cf003c403908c83eb07d413341e9915e07a4539856914a90cce13389ef2c0d0cb60aa857304c61712187c50f13c10c1e3ab859a856f5d8ca2d415d82ba3bb213acadb015630620f4ca59035a2a220c2c18503d24d9cc5e81b080f71b4c03d426f8f2e0e7c90781cf2aea5f4c97a826f309219fcb7d4253973a094c13a8b8f0afa2e4213ad2f9172a094cc4e8b8d0b022e42129d2f9172a66a4a7787bb26162e5c5cc8761171a4d1c5c742398e9227444f48786844b1b8c375849883ef00fc3cd8d2c81ab035416c87990a7103563b680cb83ee197411280cb196a0adc2cc40cb8b4e16fc37886f70dfa089432e827503ee0ba411c9705060e00ec7df850b04a63f8c3b48c79134a268c62686210b16035406543078f324f140708873044d08e626584c90471) (ReplayFast.packedGroup 6 0x304a099467224a01940e983608323050c0c88f31029a552478142778016164463d859104df15b462e4269a7da54242e54267801e4e7a12ac2df07320c5a100c00b0b1e12f4100803b04aa08b2131c12d01e109569a6894b32b508b6101802528fa08b44e082338cea3422116d54929763422110c00b18b5080eb818f5a840300ec00584bd21e206dc2c78201341a04cc6e984d713c203c2100d549197e3d120e4d4bb036f374c4a641b58ada18a20d6c03d00490676363869b17f2130ca01998108b20ae4bf64197892614547d44089801602220c8c3a1028608b42d590cc830300f49f1415581fa5fca09dc2d70a7104de7d085071f390346068829281ff0e8c12f40cf840221042178232817f002c1c440a5abe21daca4a8a4881432fc4525400b8ae6028400582628143002cb1680a100160cb42c995d3026e0642050c0a1014a04ea050c74f02aa002c2d687ad0d4e1ec4b8a93e90302029405f832d032216a40359933026a6124bf3847f2c621a9c07f803b032e51f40508fab019e5efc1c99696832f3d1401d4181801615cc0c88153826a4dda09dc00b0ae6055430f85ca81cf171c2e0951f0cd204ec0734137826e2722082c1ad148103fe52781531861029600580a4817f002c9fa40a1ac625e8c93a80f50282190c03f896e811b4904a2d400b817e04143f0859d007a1f7c005874f110e657c07f8c7918ba2d840cb8c3508320604633869f2c6a294c2b5808d01421304bea8f32830331443ae8c5d09a21e445f7818111762ac42b24197b2be2d844438c5117de1a94af7836301425eac430993118ce20fcb9a8b9d118e113c5f888a3328e311207fc00b0b3a657c44380bf020a00f43ef828701fe2f8c6268b55032e309c55898d512465eac46688612e6a31220cbcc4715620adc52240ff820a1abc00587e10b3a657c443874f067a02fc01e87df0ec203fc5f28c59132a264c5ab873d032e30a40ce999518a6650cb9a95b31c6e2314463887f0a5a14ac19084a5242623bc3fb92c331aa4f3c43784eb072906765ab8c5917ca1a7c5588a4731aa248c260884131ce2e420cbc00b0b3a657c5ab87df18b202fc5f28287110e041401e8ab131aa248cbd588cd10c2608a07fc59d00160a1c08286af32be02fc3ef93171246233450183970836065c07f8c3116ba31049898e9b08a6318a0cbcbe1033a2f7a07fc74f020a280c3c784d10d5e4c5c4908761030203fc2ce96352f3630aa07fc78f09a20414357931712421cf43b0859d00160a1c1cb865b11f20b441678181083e10543298a031196248c46e88d932be02fc3d48353069e03fc3658197033b5c0cc1e4197931a262c0ce8c2c81ff106cd048a231875002e005819701fe2fea0cec73d0eb21854436985d3032615cc90876b0792075c19198d881ff041401e8c0d0d5e300405f8a2f2dee050c07f8bfe832f002c05f81050b3a00f43ef81b5032e31e45f78c3518ba0b3439e84190076050c07f8c510eba067207fc0ff03290676268857f2e9d065e357819d0eb2065c5f282cd2cba00ea0dac363327a0d920cecbeb18b2293c1b38197af6e00ea005c0bf020a167401e86a500160e0490840bf85ae00f49b181050fc21f7c0cb8c7916c21a2405f837b0b6636ecc988c6704424f3c4779187110e1d7462840bf832e00f462e87df007a065c63c83b518a21d74606936316c226b44d5803b0eae0ba408287e10b3a1e542bf815514a6050c1ae836b186a5e6cca4993118ce0674295852d036a15dc05f90f2836b1cec10181050d1200f42d3859704d23a6c04583af22f207244688843054e5f6a0cec7e10b3a00f43ef90e721d238e42d385970c820ebcb1b819c832f00ec9b181050f2a065c0da81b704aa247c916894b17fe2d5491c8a4484ab1d6496198d50722161460041b7832e1f7c3ca81b6836b04149b187e10b3a1f7c3ca837b2ea651d42d98dbb0716198c3408221036a06de4a58c4c836b0b5c3ac955712465a9c46e8b59279e1e24b614197820a1abc01d82d726c61d5c3f0859d0fbe1d842c587b71246211c46e819706f65d4ca3a85b31b765e6c1c58681044206d4b538b59292223c49e78c3b0372183cab296c2836b30c45018c58832f065c3b081050d5e00ec2c587b7123e48b49b18757036a06dc91c8b532f360d8cbdb8b56836f04143ab8a41148e5e6c1b1827c836b065c5fd87572f3600ec2c58105007a1f7cca48c01036e0e5c1d7841b1d362ff20cbc1050d5e065c5b98a2e832f041401d9363032e280c52341978ec21abc2c587b7123e48b491c96f716ad04163f08a4d0fc20414603803d18ea00ec0da8be906ce065a0dac03b0fc20414603803d18ea4d8c5ad836b032f5edc62b410585be1674133826f0fc204146178a4d04aa2fa4133989316b60dc401e830b007631d43ef8c710eb2267c62b97ab04ee630c1c982011246247c466884125c23a840aa888710c2312c63081b5032e1a3c9e3922329a666c48af829f07ee14b4a1a42778fc2041461786a504ce624c12a87df172e175c5f8844f0f4e1304443838e820b1f84526803d061631d43ef8c710eb2315c01d945b083215ac3f5946d124a0e4c082426f81420d6a133c7e1149a00f418587df18e231d41c594ef123e4b841338c2f28b6315a133c59d04ce0284af742678fc200f418587df18e231d41c594ef1246))) (q (ReplayFast.packedGroup 6 0x198c339853b09ae044c3ba800b070a042a089c03d3429042ebfe98170112137412f80e32cdd02ee7fe810b32b603d433a98952dca0c0481d8cb5205202ec828410ba0ae11b480b81610cea3db205dc1df00563db4066905708d60a840b090170062416c2de859d20a6415409483f92ffe10b421a9721017503de0f88344815f130c36182a503f20ac2039d0f50b3a43b2036c03b001608042d585a30b1e12f42bc807302b201b40579549048a03dc085814f129a5f1c00581071b39042eaa4816c81ef08042d185ab02b2422c2d390890b1e02bcaa4807300da006c27f80f301ee041c005810b210241245a7820b06bd042e0058ff502463df40668031252e0e247bf825120f200ac54940af801601b40ac80730402169c2d585a30b1e12f4892969301e602bc9cf8fef052202c40c840af801603cc00d84ff001e02f499f80c51dfa02bc0ba814d1e0a3bb4019815b1e060a3c77d81d7021660ec2b689a6815f003c0588efd01e6449427f8ff50066048c77c9089005260ec0f181d720fe02bc83d410b824600cc27f8993307501b60058159040216ac2c784bd04225524007806d016302c46cf406d801612f42c782010b4e08440ac800f2a9216ac89296e7304e168cb49807304ca13fc4a6806d207e05347828eed07f2056c2988f0311560a3c77d81d9022501b60058159097a08042c782112a9225342d384d70b564494b7398270b465a4c03984ff1fea00cc091822b060e042c036806b00ca02f4b5e801f042e0f84366849904763bf477481e302fa1aa4aae896d051644cc793929c82fb002c0be9124847708ec37982c8845708042d182768423002c0ac80730402169c2d585a30b1e12f42bc822b048a05b42bc8245042209dc005814f0a3a145c14997c6842315e4122827d0a3a145c1088fee85270c1c6ce421189fe422c1088ff507f2048c29888b10526002c84089e129ea2d3a149c00b1fea5b9c1839591071255b4128907884fb15e41228277929a4b2a122c72b1ea249742918d9f001619ec33787991aa22154189935d2ca108ae00581590402169c2d585a30b1e12f42bc96930456371c92e95d7115e02c46f58de708d23552115d125129a4e7c7f7829103233df47fa8ef9086a002c09183f909fe135c29888ad10ca628410f817d860e0e220bbc7250be505660a5807302864b749a682010b46163c999825512961cc49658ced07c1052e9a6894c81630534695407380e600840058b910ada2e6a045c0a71f12421a039c00b040216ac2c784bd041a02a40b6800b097a02a44a6800b028608042d584bd0b1e08342f9835528fa1c9404580a90042169c2d1859109fe5c0c07a8ee11e7e0504039814b228a40841fc812302b21d5c31a913917462ea45d580b1037e5444404415980165c0c10085ab097a163c106808b028617cc392814b1e3a00a42d191452042048c2d3947d1e7e3b8401884ff24e2445c122983b03c60bd20a5c1592af9022e054814a8043002c10085ab0b1e12f4010820d0152022c0a5cfa302ee050c4a685f30e4a052cb818eea82ef02a40b6c94d273d030698494ca8117002c25e8021040216ac04580c1211a002c0a18021040216ac25e85a72282135cb81817d1b15030600584bd004202a42c7820d040216ac0ac894d273e17cc0a197030e4a08ac77a40a9a69a371a045c00b015202ac01082010b4e16ac2d184bd09fe022c0ba8159018234348328eb71299030600584bd004208042d18ec3129a41aa045cdf1228245146868123129a4082010c0212e06002c2c780212a9205dc2bc84bd040216ac2d3819104ee532c492881d01160e2c2d184ff1efa02ac05488af085a05b484581231a1900860058177032208042d385ab0b22163c25e827d224a0e843cc834b069a253414980ab1efa4d3c060806500410a4e00588af050f20dc22b427d801605dc2bc84bd0b1e08042d3819104ee532c492881d0716050c0b780ab115e115c26b817d89f610220bbc00b0322163c25e814d029e05dc0be934d282651f4772894d02b23bc20bec14d1a5625344a580c3052105de005817502ee15e425e858f040216ac2d3819104ee532c492881d01160e2c2d184ff2e0605f40868171015622bc2168d0d1b8625320bec00b029e163caa4970302ea05dc10085a70b56168c2c884bd09fe5f1c1d087990696252c3988245106e0e241098f87222a094436a83f302fa228473580070a624252045c08b029a053c13e828728fa3cfca5d8fc481170e2c6f5829301163c64b81894d1fdd022e0458f3f28fa4222149c0a702dd0a1e7af8dbf129909f6aa494131e09092e0058c7a8043002c3cc84d70cca27843a483890216084cc5c802122c64a64b238318848b002c100859107421e6416f824501ea05040e9849104250916005859104020e8416f85ab097a0914892835f01ca45aa122c00b0b2208041d082df0f32163c9a785a70b56168c25e84ff04963b84b49894d09c20a4442d827d06f2091483c802b050e0474a7b813530761be487c9590850f002c0858805106e008c00d8213330210ac512427d80160e843cc894b0711092ecb680e504961b9c03e41d38dce1bcc42e41918b2206440e982798f3225320e9c1430a9236d44a641918016163c10085ab04ee0e4c2c884bd0af206440e98f312e063cc47a48fc32dca53fa0e9c7992a92) (q (ReplayFast.packedGroup 6 0x253407c41eb82e6257a0f4c5712ce2353c3b68cbf08ad078617c87d683b71bec0928056834b5f1c8404101820228f20cec07f260d066678984df01f60bbc40b959c80a700f402941458ae248c41e1819d048e660206fc2cf16a62d5ca418b5880131c1c0048704819f1acc067401380262912015c02b1e2102b605680df050207acc7f96b681930514876409ba11a201c876408fa98a155c4fe4013834a28bc1508a53011e2864009954d1419004e0d284ff223a291c0478a19145e0a840d28a530ec237ec48f922d120628a43f492e112462334490821f0d7a081c49989350f2613449f28a41130629242e6868b0e7e51a4472902b11f2159c20f841d14860b54169801333de20a41d785e10bca07840cc408f834a294c3b082a109fe28bc3c98a47223a13440478a4d319e1a140f78921123e29043f497411452026c4c18a490b9a1cfc9d3946911f20d8c2b3833f0dba4f4c4e78a4f14861534cf7874b0212093c24d409b834a023c5238a53149a633c48f87e9245a0a8451783471419023e0d28a4714a628bc04781130135023e0d28a4714a628bc047809baf6e27d2047c2a1034a294c52382b504161a7436384d109fe44743b08a2f06c60d4cbd395bb04b6292439f93f128aa29042b384c317f2026404d99550b46153c064808f2ca1069602781a5149a1b0c4fa8a2f1432050c523802d007a0604521868d01561a04a828f92834b0a844fa8a2f0d0a013c50c81810349072ea4a81ca837300f40dc41d989765c1a085c03d14a5014e085859100a506e62a18380827b1b5409e40918ae2024404c41a594861a3452341878ea60f0c2fa882309f904f610981c7027a00920beca4f02af2e6436a803b04260a4c342815701da31e438e8c5882f3063c1b9415785260d14604891d18f24f8c0f440ed873600b2053d4e3036d021636a837e809f0e7c016c03d120a00f49b9802d009e2c74027802d007a4b24d089839010a09a46708bb919fe0f2c05587cb0f9a029ca8485a9034a076a053c0a728f607d2053cfe1227a23a4a0990c4810b013c0169839198d013e016803d25926844c1c804f0f9a00540428179014e085c0ab8a6e814f02ac05381d9153615b40764179842228640abc56d041a446c8788cc30459029e05580a7030e29f4076c20d1fd9029e055876307964ecc0ab81b9021a24ba042c03d0f9a005401692c9342260e4562825116562c1c58989f50ada08348e68fed04e60c52027c02d007a4b24d0898390f2e08ac0278ac516562c1c5898adb0d7e106c2bd808507962b3c053889511aa11cc2378179093a28d41d589e0814f4b84161404fb07200f4d0892c9005a08ac0768cd7174e32ec60c8a65071a0e0c8e890d1014e0054ac591cd0ad2321413a91d32ade09ac0be804f1a1109d630793f705e668da076c02d172e60e401e9a11259200b411586bf01560e0c6028c1b04ea22e42b4860f17f603b41798c7087070e347ed941321a108ae1288217045608440ec841b0d724fac21241db8cc6307458e8bb9198e076c1c680ab0912242c7ea8fd31f9e10c464b4315a70a4e5213acb7d180a09d460c90671835076e60e8ce1163a2ee466381db19fd05f6074803d34221e5c3e699bf0b4a53dcbcb817d1386060c1c1408586d21d04166845c809f00f4d089704805b00ec01e9a11020660e40d5802d009e34240a1803d3422678c9648085128d05f63ab87272f2e56147dd9335062900b601e9a1102060694c1c81ab0f2e050ca4d8967025a1d5c0e3802d02fa00920d2c03d25926844bf082df034a5372134c03d002a1f320d5c2692a12177a0c8d1f1032206ac8fc438182161eaa1b6cf71069e0db211fc23f0a210dfe10988d686b30d64a098360845b08b4027437b817e0cf4012416d8ae22592007c00f02d906860d0999082330464835906120dd046608c92010a1247b208cd06123e5008e011801b023239da075c5bd2cae03a407180eb00ce13cc27784570a9a169401d8f4f18622904164837b186a06fc614437b820630bca2b8a6c86e31b0c097436f886a10dc8d6436b88623cf21b3c4932f0a0f74cc64365a01a059c7c9435d860e289a1adc4952596165a031c16700c50d6610a9466866725347eb413d86a628ba01fc411027a00fa005c00b06650876005821c8553002c15440578016015a17bc00b05ed0cde0058336830f002c0c3410f8016043a16ec00b05b90d4e00587c88697002c24f4345801627fa1a1c00b2ff10a36005828c867b002c824433b8016592a19cc00b2d090cb6005987a863f002c4f7431780162602185c00b115d0c1e00593de85eb002c97642138016084a170c00b18c90b460058386859f002c5af42c9801630ca15cc00b17350ade0058b788563002c4e942af80162a9a153c00b15190a8e0058a808543002c528429f80162a7a14dc00b14e50a5e0058a628527002c63b427d801631b213bc00b1555097e0058c4284a3002c599424580162f6a11dc00b189d08ae0058cf2842f002c66d421180162f4a0fcc00b196507c60058c7283b3002c68b41cb80162a5a0aecef902ba3c2a0e3c00b070906461fd83fd07e1046ea9381c701b600fc0e595492e6e01dc08d82af00c20eb41eb417d80161f24824950d145d056e29d85de82b30e84363820b06120a5a089c00b208d042e01e8591325e64ecbe6957128ae) (ReplayFast.packedGroup 6 0x164bfe82b702fa3e9c0e28151197e3d52101c203072200541b4439184060de4107981f251e02d401d8279002a3ea21b4c379002e489432e952700765c147d4420386f2489406a802501da083c947838b05b24d7cc0f817d040607160e28a530bee29221a5c54b0a9e0f3206bd48b2e96521c06b83ed271109b67d090fb04da44121a3c067068e11841e942ff9ab2408a00cc6ad0c2a00620e3c46d007502060a1808082c7018c0b1816b1ec502060e380808387053430b40b387f23fd480d802b01665ffc21a8f16827b3c3401582fe8103070c1b4834b027a00ecb1881a50b3a02048924369827a0b3609980f0852b059c7fd42438486549c848840b0529070e1a58024837301b42cb413d807628bc51482cd027a10e40e182a10e820da41c88a8b03722a3a1c8c03b145e28a4150836903865edc52941c3827a0e8c00941b98722193209ec013027a06e4517803b0542070c52d44398762004a1e3c54d0a010e760838936815315b40544345817e4892193c899108e0e741a283c7284210da027c6d5064d0116022804e841b083402741838306013a108c211009d076e0ed804e83c3078402740e381c6013a0a2c145009d10de9d2804e86e30dc402740098012013a219c767009d045608a804e850b0a1402741d983b2013a1aec6d506b905660ac804e83a7074c02744318a6e013a217ca15009d03fe07f804e815f02bc027442b8daa605a212c6d51351062636a8188883f50f4027400b8daa002a073c0e7009d0c16182804e8197032c0274225844a013a10dc21b009d06160c2804e81ab035402741cf839e013a0d4c6d5035104be097804e844f089c027419d833a013a117c22f009d1076c9c804e847b08f40274419b302013a126c6d504990b7636a82dc882f1b54bf84411b172013a0afc6d502bd103e4cb804e881b17bc02744078daa281200fc01f009d101646f804e87630ec40274403a52a013a1ffc8f5009d0ff6cd9804e87ef29e402743f58f4a013a1f9d707009d0fc6a87804e87df262402743eb94ae013a1f4d593009d05ee0bd804e87cf1b54c2443e5ae4a013a1f1d39d009d0f86231804e87b762cc02743d99436013a03ec07d009d0f5e4fd804e87ab566c02741dd83ba013a1e9c6d518410f469ab804e879f279402743cd91ee013a1e5d2e3009d0f2636a9988878b1b54b1d43c3a6aa013a1e0cd3d009d0efe48d804e877b1b5468041498daa05221dbda0f009d0ed647d804e87675e9c02743adb2aa013a1d5ce8d009d0ea631b804e874764bc027439d8c12013a1cdce4b009d0e56c4d804e871f20e4027438d8fae013a1c4c825009d0e1ebc3804e870b5de402743838daa556a1c0c6d529ed0dfe1ec804e86ef3b3402743078daa0c1a1b9d3ab009d0dbe9d1804e86d74d640274353921e013a1a3c6d50c910d16313804e867f1f8c02743298de2013a18ac6eb009d0c46363804e85f31b1402742f38d86013a177c6c1009d0b5634e804e85a71a6c02742cf8d2e013a160c6d505810b1e36a82c685871b5432142bd857a013a15ac2b5009d0aee261804e856f1b5432542b18daa1902152c4bb009d0a06265804e84eb0aec02742738dfe013a135c707009d09a639c97e284c31cf439c82b684a70ae431d825284b70e6c16f832c84a32cb47ec42298d0a07fa0fdc58127a507c616b826080df01a4037415f8d46057a00fc6a9003d067e2db819e83c307840e741eb8ae21842031c16900c5073e3f1876c834f24fc158419d8d860a92060c3930f0100fe0fd803e80a70de44b8401f803e0efa027ca4d0182069c0ce803b18ae07c42b68053180e49540278b968183030463a41a7818203b463a419d98ae07c40ce856d14990676526819d00a700ec62b857f018231d40298c4a833b07c41bb837518ae06745f48b5b26be205c63084cf2895067625c81f08183030462b81f1007629340df8c710ada1614be193090fd64d0c38040c18076315c52681f10ada1614060411b81565d2c0f58fea80bf19e402f92911e49027691881a70ea6041c084805f013902f61e18753100650fa05cc77509ca5312056c7590ec23132023cfc7223d01169a695b501ea1db437a86e90a4d010e16c95e280836244c3c8596806f1c8c01b97c90f5e0d8c33a859d22fd00debe483630f5e19d48924035816a005a011c0370a52008c01a80bd315a03842804035808200d402184ff006e14a40118047008a007c03f94852f1642d426390f280875c140174041808200d201bc02f2c621d5c01a8023005e00dc1898311061a02b402188e9039e0eaca3d8ec713c102b63ab8eab23de19fc18797f280871454763851a806b00d40214023806a008c021c19d2139008e017831300450106186802e804700bcb82802f04b6145423e848d061a008c08b811b015a63fcafe825104d20f5c05c93672ade1524020804322fa46548e48f4b22c2473c8e282290ed20ca2134c25b08fa569401785150a01096e0ce803721b509463cc894d005d06760ce802e823f047c2ac424f86de0daa123cf3b233505968e88ff102ca41d2075c53b01d508b6337867b254108ae77497891dc5085e94285e284270a3c18c421189761b14012811304221db42a7854b025d084601281132756595a071c0e3142d08362c380d4840f1b54109418399da4e8c25d81832b421db20fac06d0152)))) (q (q (ReplayFast.packedGroup 6 0x54404d81b9014e06544cc40a78f32054416f80ed00320e64010820f06be0e2c04d81b90b3a00ec1668576814b14ec0fa409b840e0b541b18a191372042ca6486bd1246247c3f4809b0e161d643af82af151629c454e879f274e106c32a83271529026e08589b92992247c3f48921119628a41b180679486293c150873d2ef64e9c17b816d149100e6b18836c806b05f40aa8a52804300641cc80ed02a2083c3cc80210af2163c00a8035040e00e435484b133de24e493c8067014a026c7d340a5870648c4158409b807610ac1c080a71b25019e35484b1305a019c0ab99ef075e4c4c11b856d0496363c17040678962081c01d8a2914320b1452994cb1242232c52780670a5232fc3b640678e7a029201cc38b00720bdc04586af00cd022e62e856d0ad607e2033d78300cd00e601d80390136022c129409b98ba314463c824b27e630d2045c6b32996247c3f4806704d26382033c23b04425bdc16440399452286452994cb123e1fa44ba82a3054e52ac14b403580420be415280352ffa16ac099812e806b0b54152803506de0d2c3b64035841e1e641e7802109060b5449c82a507120fbc00a858f08ca00ec16f85a3007200d4a0b88371fde44547c38c27094e228443c897f01163e2409b8f6e806b00eca0b939e804300d415280e30a02152c0768035054a038c28082f9041e1e641c4815105be00641cc83cf01ce008409883130b3a0b5401d83cd038a0e14a3e815b01361ebc11382890822019c21786470a6a17ac07e83a882b7167429d814d85ee04ae01d8577055215bc095402181da14042ce82d5003200ec0a8820f0f32056c3d780210e4232a40ae8411070a079c29d82f72b9605343c1812a82b7006401d8f71069e0d2c0e240e382a20b7c00c8399006a083c3cc8389054a0be416a98291456038c0928411070e1944b188e0d0631039e15282f905aa0dbc1b980e704e6060c13a872109260d2c93385df025a066c05dc4e9063100d600c8399071603b401a8a53017610ac0de817d06c6055630382a08177081c00c803b041e1e642cc80bb0b5a055401097ab25ba3ea40cb80fb06cd05561038599017600ec3cc851102b613b40aa40bb840e166400c8399006a00ec2e384b1047e02ec17b90f0817714ecb6b4035840e00641cc803b02a200d42d68cb50b3208fc0e4979c806b081c00c839905be05443cc8035305203c42158065025a06f4a3e94ad03120f9c36598ff0d460c6438784e9092500d6103859909de171a010c34f0f321ebc01a40198042006416f820f06c21e64bd58039011a081c16a80f507510236119803a80730544b18402181760544c1480f1025a53fa00cc2df041e0d840a8995b02a203b405d82df003209941ac803b0072008421383930f320ccc05d80ed0371008601d82650042065201cc0ed049600e4076826f017500e60a880ed041e00ec622826924420d8c3d0890d261e5a7462e40198072006415c8039003202ec01d81b51721006605d820f24420d8c01d815117e2023413481b5003232340c988db022f163461c40198da6045c01d80bb011a06d40a8826917e2083c910836305be0d84646819f11b626dc0cc8c5518b2127400c419f85be083c1b097ab0da61e6442b8117007602ec04681b517e24884076815107fe0fd41e7836b08620ad40cf8199090a1ebc4db8ce32f022a846144117807602ec04681b502a209a45f8820f24420d8c2bc8c8d11b6080c1b5408d97e202ec0768799022e088401d81b910ae023208bcbf1017600ec3cc811710ae0884046c58504fa0b240469342822f08845f8803b0b0a064c103825f04fa0a4c2228615047648248b182b0807303b408b8b9d0072092a0c9c2df041e0d84bd5922101da1e6416a83ff06d60c441c7885d033e09740a0403997e203b405d8c5d05ea0b7c107836124420d8c01d81510f3209a42b687a1121a4c3cb4e837d188a26b44d58c7918de3144369803907ea066208bc20f244202ec03680ed037215e462e8363007605443cc81170326215c12582690d0a179c0ff8c26832709145ec8bb504c208a208bc20f017601b407681b90af21e64101838906d60cda05dc0ed05be083c1b0803b2f564b7405d8579002a0b641b4820714a6169c2d185ab05aa0dac50c8dd50d7a532c4918925108e20740c981170b2e03d410d4117943215e416f820f06c24b74bd5922106c600ec3cc858f2eda1034177973b021a045c0b887fb01561cdc534829b0bce29520c9c36b05aa0b7c10783612f56488401d8799043e10b41c4801f0b2e050418180fb063a064c19a852305de181421b8251070a08241fd996729ce0bc21b4c2d905be083c1b0815132b600ecb188d0884070b7c10783612a060054bd5879905aa080c49c825c81770b7c107836102a2656c16f820f06c25eac0768151145248841b1803b0f320b645168207033e294c16a836b1432375471d80bb01f652ec0a083a907b226e4534829b2e86295205dcfd700c602ea16cc2df041e19d41b0425d8ce20b543cc87af02a2083c9ea855908320974bc083ac8407083c3cc83cf071e0d620e2c20f2f5e083cb8183da82a307141bc8151040e083c1ed9703303d07160a88207303e1e640e99417303d0546101812506f2083c947820300b25ff41c582d926be06f400a85a9038a03b49128150838b0b5420f4151804a) (q (ReplayFast.packedGroup 6 0x18c044833901a901de12380f680eb05947bd8fdb02ce416a039c0810032081c1bd406380ea020202fc1d90032050c040820b2126374cbfe85a90266041c0bf97ef00c20d1ca56403f840200de0a18022806b0e3c243836a806306dc10287c2805b00b43cb82f3007a0e8c0768353050a00d402c97fd006216a40408775030204cc26c97ef06e2103c0bd82d1042e08d201ac08105ae004c0a185390b960a0415d83b50f8500c61c685a50b520782014c12702460d22010c0630041009e39880808047009c01f802321ce16f487a4023807e00dc01380770046017c87080cd01a63e3c3d78f0a8047025c0188027007e00a40118133197e32d401a8f0b21c2016c45290f5040e452c0394035807e009c01d97ef02fe42a406e81e303ae42d484e8309061a00d204bc03f006e048c4a6900880ef00fc01383f921c2017e2df90f48063009c01f802900461d9402f85bd0b7e0cfc87390e107f201dc85480d90db243cc3bd90b50252078c3fa4029805232fc78540238062008c7c74077824a009a02fd0f5007f00dc4a68027007600fc2db805f06c900fe01f805faf92009a027c03b055226dc137403f807e0b5c3ab80370076032402f804f08ea01dc01e945680ef00ec4db87170115017e16b8757006e00ec23a85db002600f4a13404f8076032401f82d70eae00dc0138475136e017c045803d017226840c08353031210ac02794ac80bf1c5c01e80b900be062404e806798be43da01fc081007600fc033801904b622fc5584067817e0cf414a8f82807f020416f94f504b600fc013805901ba66f4a848319013e0b9a01fc02700765f2401a40379b9a00fc01b87970e5a1e64013803b2ffa0164033806522ea04b409c8999051a26dc1758c5d0b5a02a2033c79901021cac01d97ef02fe03740338d5102ce35e201fcdcd004e00ec6da816902d635e40268d50806f1e5c01d8a4714a616146e64027807600dc04d8dc71fe619bc7b386670e42025c3cc80810e5a19e405780b1014a01dc06d96d32a4e552415d8115070a068c1fe8501007e0e9410980f3004d02be01d803701363fcc33380970f2e1e6400980af305e26e46e640af83d65522052c0a5007600dc04d8dc71fe6025c058954909620f1c10340a583fa00ea04dc09b006d025e04b809b8b3a374a04bcff32e12371c05882f6806f00ec01b852e80eb00641bd4037806e25349914037806e253401d809709ca026c40b80748137153400c40978076253428085df0b8a071c06883290136198c01e80e119520e2c3d780a500ea02bc08893ed020a0a3c08480970c5e06a2057c4b10299029601d894d0a02177c2e281c701a200f465486a9029900de4a681c700760294009803705a202bc2ef850119521714068803d0d5204aa057c13b010102964a681c70102253409d80810bbe17142808525007a038420083a1051e07c203ac0bf00e9026e103851080eb0cf4391405f857615c401e819d00be0d2c09285ca80bf02bc20e819d007a00b43cb82bb080a54549ad8075057e0394074876d028a15c4b3883f10832138c27887351e4a062c02f4075833a02bc016951526b6107401e879705a60aec202827b08465ecc13f814503d1019e3ba875708260c4c116406382c6018c7b68161202d00d60d98074802f0d541a780330032005c8a195f529da09642d385a30cea03bc01a80670c1618bc3bd93bd25ed019e2d1929906261d2c2d185a701da05241ad4035869e00d49129366806b0d541a7879900ce00d404d97c12c8d026ec378238806b1dec3b8803480cf1d5c3a58331006b0f143fd831880670cfc00c402185fe3f5a00fc03b2b221ebcc134019804200641cc838b01da00ec0a88035069e504c0198067003e161408b401f8136054407680190732008401a834f28260e2c0198067037200ec00f930b124a207405280ab02e205bc7f8810d02e6053c2ce9118814b0ae41ba81b516ed007e0a880ed00320e64010803528260e2c01981b9003e656c01d96311f51007e076802102a200641c58399006a0d3c01981b92826081c2ce80a5003e0b5496e803b041e1e64bb680ff29765c8488c401f8b3a081c01a8799003d0296076859d040e00840a8801907160e6401a80330f32029204dc15101da00641cc8021006a0d3ca09838b0066019c0dc803b0f323f2c01282070b3a46e404d80a58616007e00f9416813702ac15c942b1721019e1a1802518ba06e401d859d00ce266410e856d0149019e8dc8fcb0ada043a019c03b143226e45298a29149e532c49088cb124622640338a430eb2532c492881d015605c4019809a814f106c0fd96170a621354a78409bae96049ca65891f25c2248c44c8a471266106c06b96172719019e39e87590ede290c5238933126a0c8c19080d6806b008400c8399071603b401d82df02a2083c3cc835f06c6026c0538a2900ce1ebc3e3950927da1db401a852907c209ac3078a531486030c1578a8b25ce2982061c73d1ac5019e07680a714a6026c07680a7007600641cc8a1902a2008416f820f06be26e41b18a290186165ca65891f0fd2019c15793a722c62a52033d4cb123e1fa449088cb0eb2019a061cff10156290a053c09b004203b40a881b9014e03c487a819b1331029e0a880ed00320e6401080c3037200ecb188f7081370b7c107835f004200641cc838b01da) (ReplayFast.packedGroup 6 0x50a00dc01b003a16ac00d801d004f16940d0401d8036009c0118037069e330c1bc804929fd006e00d801d0a9a166200ec01d05be0de400d805d065a010c02b405d803a00543cc801b00760d3c018401d80365124040401b804e00f419f801b05ae0de419880370b4e168c3a581430372017400e97052b5e0c64c25828f2a8227dc0a4405d87425c14ad7401d93c21d5c0d186d3003a28843778060803b10a402e401b8102083c16f87fd067e00f42ce8765100a58c44e5806b00ca047409a8255058e53fc18c834f0046007c2d381b900f6007400d81d103820f743a4883704ae3444b498efd1dd23c9c19281e320021fd203dd63101020b7c402813506320cfc3a4883712a60d442fa81cd0789009e0138379028601b40114073a95a09aa038c66f05060d42007c4650286020401d8ee92d26609c77e800f02520c04b8281e3038601c4798848b016501c60a190c880df0c3cb6b40538002020c01d40138f3200043d797c904ce070c841400d820200ea000c2a10002014c009800d00320c14202833f05aa01c4037836f03b60dda038c79907320ffa006c053001a0acc009800100e2027c48f92e1148e4b145228a4109a20efc20a856480e3014c0008a1900e210145238a4500760034060891f25c26684520406f801a00ec50c839300a60acc3da859700de008c3b09413205e046c5344071801a00ec1c986bd141a1a4c02982b30026000423394cf2f62248c51488cd149e1ce48fb94d7148e29141b1856705ee1344065807103f6290a038c00105a61e6417c9313305e10841e08a4903ba0eaa037c053001a29dc61392e714cd014e523805300020ec400c8a0d001a00ec2c2809f00a6247c3f4922b0cba28a2029c00d0f6a00040408439145e293c3ac87390076161452d8e4129460d8c0898a410a76159c26b806f013204241e6400d800200b452940018542003400980ed14a6014c01d858b32e6247c3f4807105ee01cc006801305be0d8c0009225049a083c1af80190f32023c04a4073acb24e9c03d8a2880e3162ccb9891f0fd200340098799000225d4b658a29011e293a029ca45001b00343988001001a00641268a470076014c2c286af001a0a84342922506c647dc5274053801a03b4529400d8102000416b86770fe5000600680ed00261e5c4a58000801b01c417b800d0076176c0008a450542167404e810b32e6247c3f489230d5e081c2a6801314924e9c39f8363148e0e5c20a841b148612c40298a0d30ee3992029c0992d32014a038c00d0076176c1508a53116e291a006c20714a600343988448801b000410385430e96183c1988a530d5e00ec150873105ae28bc0498a4714b628342c2836328221ef4195817914910006040800100e2286400680730546028414f82a701da09dcc67892311b2029416e829b334a072c48840a581da09dc3cc885714060a5a050c08101da003413b807305461d840388a19054e633c2be84d11242229c0c64073810200340388a19000200643cc859d0a8601cc05082dc80e700642c782e2801b01c450c808100021e64006885702162904523807303dd00360388a190102000400c8799001a16742a1810501431d242488271027e19643668544801b28a40069659121a484c0858223148501c60068a2902160a84b2c890d242600ec29994ca8003081c1508a2900e228640069659122a2374420878d141a02fc4fc8919279e08c40008a490c1e063c0679791148101c61a28080801b01c4085800d054101ce2c2803a80e30204039833d0b3a0d8c1718081041e150c3cc858f2f82041405e8071092100360068a450ec2020419e820f0d5e03b43cc8ab1148e1edc0f784d1123e290497086a924f26074521400d945229143b0833d010203b42ce80730e821abc5258ab1148e1edc2a681ef001a248c52082ed119a061cc3a8a48813f00eca6593430142286203dc09d1491011e2c88103005901167d3826a804b010ca3e85a1004a169ca6285a90016010a012c5a70b5200540128f5b008a4792021d34d0076169cbc485a9129a342200bc01501ea015c19f86752e0603bc87781410ef6011c00e87330286002c00b810905ca010c0fb86390361011e9a680a513c20d540404045802a13142d396a5028e0064ba2400bae06020407681b9001612c400a83550f320a1a005c047067a01140408033002a0d3c01d97d505b658c407a9503300648940054045808e00cc040834f082e0112023c08101da00541a797ab0076027cb8180a9016a01ec0238125011658c4c0140a981020d3c95e806b24e902964f487450b95027e04080ed037200541ab879913e612c4b81958080f70204076833d0686011e0408019053a00cc03d8046812b054c93a407b8d0202041aa838b0af21e64cd4892324e22374480860f06a1011e040803301da06e43cc80f524ea050403d8380806702041ab834f0f3200b40dc838900660cf400c82d5078615d2019d95b01021e641ab838900da0a9404f80332faa0be42328015069e4b74bd5803b1e7e08acb18927101ea56d493a903f2a06086c4ac876d00d618c47dc8177008e0c54167828b035e025412792db1e4e5ffa019c033045d027e00a8081069e04940228019057a09d401982ca808b02043cc9777002a027c07a82c3304a617c11e8044813f49d4892409b86220ad425a836a812f))) (q (ReplayFast.packedGroup 6 0x5f24004806d000a00b41f181b90806002c168821080170b5ca7a835f05f602ea004c003004601b4b8240078006008c00a806d000a00ecb82800705a2044c89296d30349001e0018023002a001400396d30f861e640018023002a01b4b828005000e5b4c89280bf05f6007c18094f52f5a03b401d8267040e168cb2781b9072a0f5c245848701160c5c77e8ee90ed2078c18f813d0d2a08941a68012800f000ca7a80ed05be1e6401d8023002a01b4b828267000a3cc4004800b040e168c2d381dd1fde3ecc0dc831f08ca0be4253807d114201a40089953014626c4cac830105f60fac167801f207e455c1d38f87226a001a008c2df0f320e241cd83cb06fe0864aee83188017000c01f4009800603b43cc803b004600540369705000a449414880bf06020bec0158ff520f2007c09081df2126000c01d8023002a099c1488f7d1df2031c42d82070b46169cb278fef03720fe4cb0400380764d340a180090006167400580f52e0625340a0807f001b0db4010400b8cea050c9a680f5129a656c00594ff00966252005c0030b7a16fc9a6800b001203d4aa88141010e0894cad894b2ffa4b741fb83df0322050c076859d129a03e409997ef076e0014ba383d92cae03140b9803b07160d3c006830b0116661c7f38927015a5d2c48f831f02462e7c97080a6801b16f42df8191005e05cc8908055240246349028119034e048ca0e40038016002496e814301da0b7c9a68005001a0d3c1cc80110b5a006cbfe97470b6258742c383e5003a1d5c13c965709ee07b423a8571018a0cac1ef8999030a01dc1dc9203128a41d400191f4803b00141bd401b801a002c00280968023050c0068399069e002c0048005007600442e380d52fee328c01c40118286002416f934d196a14e42e0400d8016002401d800d0022006c00e82a52e9a01d200ec0eb0b81006ebfe8059269a098c9be806f0b8100469a6803b0b8e0a940ea894d00410036004814305be4d3400280110b32003403780fb017e0142006c009001a00460a185ad0016002401d80592ffa004403a807f315a66f4ccc81f30da60c6c1a083e880230b7c9a6807904c5002e004814301da4d34002803b040e009c031839917e2006c02c83c90312002c00885ad19ee48fc0b4816b20d201347f2401b807616640378100801732d40a180ed0012081c0138bf10312016400283c900c64d342e08cf7008a01bc991804e8013050c076801b0012009c1cc814301da006c0048027042a018c0dc801d0015009e002803b010a0d7420381bf0849007602c800507925f2414c400b804a4d343b6806f0119002633a814301da06e4012801b0012052c17c808d00b25ff409283e9080609ac302892e801300140a180ed004a01b400a81b900160be400d83c12f5615e41a78399006608341b78009059e1f9c06f401b828603b40dc84652f564b7400a806d004a0b7c9a680050076081c2d185ab05f2002c1ca80f5129a0504c2f95512a06086c4ac81d3044a3b8416783d5226a003c1a780331e7e0b6c7908217095a07947b2889d114a0c644cd82fd1e4e016c0ba80291f4209b4aa58f1a801f488405f82fb2515002e17c934d2da65f54bbb94bb27960e241cd83ad06ae13a44974005801e007400780050286002c00d81250379006e00580198b56009a005c00f028615342ef8749001e4d34002803b2f760b7c20488d324c65f04043807f129a0db4005802529860cc400b824900e20c62007c005003653e400780310676020400c8023007600b401e806d002a060402381ab2e0a3e4c02990f1015610ac048830a806300140d6801b800a6044002800f0a920e8485c800f0742152401190d10b3a16ac865814f210500663cc87970a920e846da400f804600140078dd30b3a16ac7a8400f80321b4c00294f50102003c0d187570046006c103859d0b56530c89286ef00c2090200dc01929ea02040d180230076023c00a803102e6017a00cd4f50102003c00c81b9004500663cb8905073e261c103400f804600140078433073e06e2007c00f062200141d982b529ea020416b82e90416099410f803b00320f44c798309197e56447bf81e30556212c42c9273203e05d46cf8538803300141d994f50102068c011848b073a5c22007c005076653d400c800f2a91006615a8de10135003e10582d5004600140268939002a3d42002c043004601b4b8280430046006c01b8207005a003c0dc82b504ca00542d185ab0b4e0b5400c808105ae0ba401d8267006a00147d98f7f02b240fc1569590800b008c147800501620c641bf9708806b006c0218023006e16ac01d801504ce081c016800f03720c4415a85a7086200640409907006a02dc058958d065e090a007c01b006e081c0218023005a00542d185ab0b4e01b416a8019010200ec1d082fb2e0a563479887af023e003c0dc4037803600640a1803700360064011806d005a00fcb8285a907e6012201fc03b0046005401840378036006401d8037002a010c01f80319ba600c201fc01b00320204bfe805905ae010415b94790776006c00c80810eae0164bfe8041056e057c0218037007e5c140b981b900be012601d83a12f92526a020c01b003200dc2d4803f2e0a5ff4021803b00ba0124aba8041074244dca4d405d920a10aca5640498036006404094a100ce010e00d801d8032) (q (ReplayFast.packedGroup 3 0xc0038143269a00141cc9225130e02fa004c003000e050c9a68005007600240dd9703001a00940e782c1000a000c003814305be4d340dd80570a0208e4259800f069e005a004c14b000f000c002803b004601b400a80070b52169c2d08011298a53d405f833d2f5a002a003c023002a01b40018007001200f419f80110f3253d44a68005058200ec0098f7f2da63bf2009c00500760c1cd21871d34050046002803b05a2044c89296d300175c140d24009800e015c001400780460064001c0050006008c00385ab0b5204cc0bf97ef00e600241de8089266603b401340098006008c00385ab0b52007409997ef00e6) (ReplayFast.packedGroup 1 0x40028003000e4d340a182df001224eccad81bb2b5e0cc43a597ab069e0e6418c87472add0026001895d000e002c33a80088017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38796 : (runProg 6 (evenMask 217) (s38796,get4 s38796 0) p38796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h32 h64 h74 h78 h79 h91 h96 h106 h109 h112 h123
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s38796 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,(R Z7181 u13 13),(R u1 Z5 1)⟩,⟨(R u53 Z1027 53),(R (R Z4746 u78 78) u79 79),Z7843,(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2645,Z6358,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z213 65),Z3642,(R Z7297 u13 13),(R u65 Z213 65)⟩,⟨Z1161,(R Z4874 u78 78),Z1161,Z1161⟩,⟨Z2013,Z5657,Z2013,Z2013⟩,⟨Z2753,Z6562,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z430 65),Z3859,Z7425,(R u65 Z430 65)⟩,⟨(R u74 Z1331 74),(R Z5001 u79 79),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2191,(R Z5829 u109 109),Z2191,Z2191⟩,⟨Z2907,(R Z6769 u13 13),Z2907,Z2907⟩⟩,⟨⟨(R u1 Z814 1),Z4220,Z7664,(R u1 Z814 1)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5227 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2415,Z6190,Z2415,Z2415⟩,⟨(R Z3099 u123 123),(R Z6921 u13 13),(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3470,Z7198,(R u65 Z31 65)⟩,⟨Z1077,(R Z4779 u78 78),Z1077,Z1077⟩,⟨(R u117 Z1900 117),Z5583,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2684,Z6412,Z2684,Z2684⟩⟩,⟨⟨(R Z277 u66 66),Z3691,(R Z7333 u13 13),(R Z277 u66 66)⟩,⟨Z1185,(R Z4898 u78 78),Z1185,Z1185⟩,⟨Z2040,Z5694,Z2040,Z2040⟩,⟨(R u117 Z2785 117),(R Z6628 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3883,Z7449,(R u4 Z554 4)⟩,⟨Z1409,(R (R Z5034 u79 79) u109 109),Z1409,Z1409⟩,⟨(R Z2238 u123 123),Z5872,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 Z2931 121),Z6791,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z892,(R (R Z4456 u32 32) u96 96),Z7715,Z892⟩,⟨(R (R Z1603 u79 79) u96 96),Z5257,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u112 Z2485 112),(R Z6238 u13 13),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R Z3181 u64 64),Z6941,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3531,Z7244,(R u4 Z144 4)⟩,⟨Z1108,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1108,Z1108⟩,⟨Z1949,(R (R Z5605 u32 32) u96 96),Z1949,Z1949⟩,⟨Z2713,Z6486,Z2713,Z2713⟩⟩,⟨⟨(R Z332 u79 79),Z3741,(R Z7358 u13 13),(R Z332 u79 79)⟩,⟨(R Z1230 u96 96),(R (R Z4929 u79 79) u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2067 112),Z5724,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2833 117),Z6674,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4016 u78 78),Z7475,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1469,(R Z5065 u109 109),Z1469,Z1469⟩,⟨(R u106 Z2272 106),Z6010,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z2953 57),Z6844,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z942 u27 27),Z4507,(R Z7768 u64 64),(R Z942 u27 27)⟩,⟨(R u106 Z1749 106),Z5298,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u112 Z2501 112),(R Z6274 u13 13),(R u112 Z2501 112),(R u112 Z2501 112)⟩,⟨Z3245,(R Z6991 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3589,Z7274,(R u68 Z162 68)⟩,⟨Z1127,(R Z4846 u78 78),Z1127,Z1127⟩,⟨Z1975,(R (R Z5639 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u53 Z2736 53),Z6533,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3803,(R Z7385 u13 13),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2163 106),(R Z5792 u109 109),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2883 u64 64),Z6716,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z714,(R Z4100 u79 79),Z7536,Z714⟩,⟨Z1499,(R (R Z5126 u32 32) u96 96),Z1499,Z1499⟩,⟨(R Z2319 u13 13),Z6062,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u57 Z3011 57),(R Z6901 u13 13),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z986 4),Z4676,Z7812,(R u4 Z986 4)⟩,⟨Z1814,(R (R Z5341 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2581,Z6314,Z2581,Z2581⟩,⟨(R u112 Z3304 112),(R Z7021 u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3385,(R Z7185 u13 13),(R u1 Z12 1)⟩,⟨(R u53 Z1039 53),(R (R Z4750 u78 78) u79 79),(R Z7852 u64 64),(R u53 Z1039 53)⟩,⟨(R u68 Z1859 68),(R (R Z5518 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2660 u123 123),Z6374,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z225,Z3651,(R Z7301 u13 13),Z225⟩,⟨Z1165,(R (R Z4879 u78 78) u109 109),Z1165,Z1165⟩,⟨Z2020,Z5661,Z2020,Z2020⟩,⟨(R u53 Z2757 53),(R Z6567 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z3866,Z7431,(R u106 (R u74 Z482 74) 106)⟩,⟨(R u91 Z1372 91),(R Z5009 u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2207,Z5854,Z2207,Z2207⟩,⟨Z2911,(R Z6775 u13 13),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4372 u32 32) u96 96),(R Z7677 u64 64),(R u65 Z849 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5234,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2419,Z6206,Z2419,Z2419⟩,⟨(R Z3103 u123 123),(R Z6925 u13 13),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3488,Z7206,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1913 117),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2694,Z6430,Z2694,Z2694⟩⟩,⟨⟨Z289,Z3721,(R Z7340 u13 13),Z289⟩,⟨(R Z1203 u32 32),(R Z4902 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2052 u48 48),Z5699,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2789 117),Z6642,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3930,Z7455,(R u4 Z566 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5044 u79 79),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2242,(R Z5966 u13 13),Z2242,Z2242⟩,⟨(R u121 Z2939 121),Z6803,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z901,(R (R Z4464 u32 32) u96 96),Z7724,Z901⟩,⟨(R u65 Z1698 65),Z5266,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2489 112),(R Z6250 u13 13),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3199,(R Z6945 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3546,Z7252,(R u4 Z148 4)⟩,⟨Z1115,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1115,Z1115⟩,⟨Z1961,(R (R Z5619 u32 32) u96 96),Z1961,Z1961⟩,⟨Z2717,Z6494,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z339 4),Z3776,(R Z7364 u13 13),(R u4 Z339 4)⟩,⟨(R Z1234 u96 96),(R Z4936 u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2073 112),(R Z5729 u109 109),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u117 Z2843 117),Z6682,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4032 u78 78),Z7481,(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1473 u13 13),Z5072,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2278,(R Z6026 u64 64),Z2278,Z2278⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6852,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u91 Z952 91),(R Z4592 u109 109),Z7788,(R u91 Z952 91)⟩,⟨Z1779,Z5302,Z1779,Z1779⟩,⟨(R u112 Z2505 112),(R Z6281 u13 13),(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨(R Z3258 u123 123),Z6997,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3595,(R Z7282 u64 64),(R u68 Z170 68)⟩,⟨Z1132,(R (R Z4851 u78 78) u109 109),Z1132,Z1132⟩,⟨Z1984,(R (R Z5643 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2740 117),Z6542,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3823,(R Z7390 u13 13),(R u68 Z377 68)⟩,⟨Z1288,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1288,Z1288⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5802,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z2895,Z6725,Z2895,Z2895⟩⟩,⟨⟨Z724,(R Z4117 u79 79),Z7576,Z724⟩,⟨Z1507,Z5139,Z1507,Z1507⟩,⟨Z2356,Z6078,Z2356,Z2356⟩,⟨Z3072,Z6906,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z999 68),Z4683,Z7821,(R u68 Z999 68)⟩,⟨Z1818,(R (R Z5348 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2599,Z6326,Z2599,Z2599⟩,⟨Z3331,(R Z7030 u64 64),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,Z7190,(R u1 Z16 1)⟩,⟨(R u117 Z1059 117),(R Z4763 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),Z5526,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2667,Z6390,Z2667,Z2667⟩⟩,⟨⟨Z250,Z3677,(R Z7305 u13 13),Z250⟩,⟨Z1174,(R Z4889 u78 78),Z1174,Z1174⟩,⟨Z2024,Z5678,Z2024,Z2024⟩,⟨(R u53 Z2761 53),(R Z6600 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z515,Z3875,Z7437,Z515⟩,⟨(R u91 Z1381 91),(R Z5023 u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2220,Z5860,Z2220,Z2220⟩,⟨(R u57 Z2918 57),Z6779,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z869,(R (R Z4436 u32 32) u96 96),(R Z7686 u64 64),Z869⟩,⟨Z1569,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1569,Z1569⟩,⟨(R u112 Z2433 112),Z6220,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6930 u13 13),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3496,Z7229,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R Z4814 u78 78),Z1098,Z1098⟩,⟨Z1935,(R (R Z5595 u32 32) u96 96),Z1935,Z1935⟩,⟨Z2701,(R Z6448 u64 64),Z2701,Z2701⟩⟩,⟨⟨Z304,Z3729,(R Z7348 u13 13),Z304⟩,⟨Z1209,(R Z4912 u79 79),Z1209,Z1209⟩,⟨(R u112 Z2058 112),Z5706,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u53 Z2809 53),(R Z6652 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3984 u78 78),(R Z7460 u64 64),(R u68 Z581 68)⟩,⟨(R u91 Z1424 91),(R Z5050 u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2264 u42 42) u48 48),Z5978,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z2943 121),Z6823,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z913 u66 66),Z4472,(R Z7753 u64 64),(R Z913 u66 66)⟩,⟨Z1718,Z5282,Z1718,Z1718⟩,⟨(R u112 Z2493 112),(R Z6256 u13 13),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3207,Z6973,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3566,Z7259,(R u4 Z153 4)⟩,⟨Z1119,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1119,Z1119⟩,⟨Z1966,(R (R Z5624 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u53 Z2723 53),Z6510,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3783,(R (R Z7369 u13 13) u64 64),(R u4 Z346 4)⟩,⟨(R u57 Z1245 57),(R Z4949 u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2095 57),Z5739,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2847 117),Z6694,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z672,(R Z4056 u79 79),Z7486,Z672⟩,⟨Z1479,(R (R Z5102 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u106 Z2282 106),(R Z6040 u13 13),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2979 121),Z6870,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z966,Z4612,(R Z7795 u64 64),Z966⟩,⟨Z1789,Z5306,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6290 u13 13) u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3263 u123 123),Z7002,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3613,(R Z7289 u64 64),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1138,(R Z4856 u78 78),Z1138,Z1138⟩,⟨Z2001,(R (R Z5647 u32 32) u96 96),Z2001,Z2001⟩,⟨(R u117 Z2744 117),Z6549,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z387,Z3829,(R (R Z7394 u13 13) u64 64),Z387⟩,⟨(R Z1314 u10 10),(R (R (R Z4989 u32 32) u79 79) u96 96),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u106 Z2176 106),Z5809,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2899,Z6754,Z2899,Z2899⟩⟩,⟨⟨(R Z731 u13 13),Z4153,(R Z7604 u64 64),(R Z731 u13 13)⟩,⟨Z1517,Z5191,Z1517,Z1517⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6094,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3089,Z6911,Z3089,Z3089⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4734 u78 78) u79 79),Z7825,(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),Z5368,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2608,Z6336,Z2608,Z2608⟩,⟨Z3352,(R Z7035 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,Z7194,(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),Z5538,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2675,Z6402,Z2675,Z2675⟩⟩,⟨⟨Z264,Z3684,(R Z7317 u13 13),Z264⟩,⟨Z1179,(R Z4893 u78 78),Z1179,Z1179⟩,⟨Z2028,(R Z5684 u109 109),Z2028,Z2028⟩,⟨(R u117 Z2781 117),Z6614,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3879,Z7441,(R u91 Z535 91)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5028 u79 79),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2228,Z5866,Z2228,Z2228⟩,⟨(R u57 Z2926 57),Z6787,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z885,(R (R Z4451 u32 32) u96 96),Z7708,Z885⟩,⟨(R u91 Z1590 91),(R (R Z5244 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2481 112),(R Z6230 u64 64),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6936,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3503,Z7238,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,(R Z4822 u78 78),Z1103,Z1103⟩,⟨Z1944,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1944,Z1944⟩,⟨Z2706,Z6470,Z2706,Z2706⟩⟩,⟨⟨Z323,Z3735,(R Z7353 u13 13),Z323⟩,⟨Z1218,(R Z4920 u79 79),Z1218,Z1218⟩,⟨Z2062,Z5720,Z2062,Z2062⟩,⟨(R u53 Z2819 53),Z6662,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4004 u78 78),Z7470,(R u68 Z589 68)⟩,⟨Z1436,(R Z5055 u79 79),Z1436,Z1436⟩,⟨(R (R Z2268 u42 42) u48 48),Z5990,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 Z2947 57),Z6835,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z917,Z4496,Z7763,Z917⟩,⟨(R Z1736 u42 42),(R Z5288 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u112 Z2497 112),(R Z6264 u13 13),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨(R Z3233 u64 64),Z6982,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3583,Z7263,(R u4 Z157 4)⟩,⟨Z1123,(R (R Z4841 u78 78) u109 109),Z1123,Z1123⟩,⟨Z1971,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1971,Z1971⟩,⟨(R u53 Z2729 53),Z6524,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3789,(R Z7379 u13 13),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),(R Z4970 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5746,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2878,(R Z6708 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z710,(R (R (R Z4072 u32 32) u79 79) u96 96),(R Z7511 u64 64),Z710⟩,⟨Z1495,(R (R Z5121 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2297,Z6050,Z2297,Z2297⟩,⟨(R u57 Z3000 57),Z6879,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4628 u109 109),Z7805,(R u4 Z978 4)⟩,⟨Z1803,Z5311,Z1803,Z1803⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6302,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u112 Z3296 112),Z7007,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3635,(R Z7293 u13 13),(R u65 Z206 65)⟩,⟨Z1155,(R Z4870 u78 78),Z1155,Z1155⟩,⟨Z2008,(R (R Z5651 u32 32) u96 96),Z2008,Z2008⟩,⟨(R u117 Z2749 117),Z6557,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3837,Z7409,(R u74 (R u65 Z422 65) 74)⟩,⟨(R u74 Z1322 74),(R (R Z4994 u79 79) u109 109),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z5816,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z2903,(R Z6764 u13 13),Z2903,Z2903⟩⟩,⟨⟨(R Z780 u48 48),Z4187,Z7649,(R Z780 u48 48)⟩,⟨Z1531,Z5206,Z1531,Z1531⟩,⟨Z2401,(R Z6172 u13 13),Z2401,Z2401⟩,⟨Z3095,Z6915,Z3095,Z3095⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z4740 u78 78) u79 79),Z7835,(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),Z5417,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,(R Z6346 u64 64),Z2623,Z2623⟩,⟨Z3359,(R Z7177 u13 13),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3380,(R Z7182 u13 13),(R u1 Z7 1)⟩,⟨(R u53 Z1032 53),(R (R Z4747 u78 78) u79 79),(R Z7847 u64 64),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R (R Z5515 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2646,Z6361,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z214 65),Z3645,(R Z7298 u13 13),(R u65 Z214 65)⟩,⟨Z1162,(R Z4875 u78 78),Z1162,Z1162⟩,⟨Z2014,Z5658,Z2014,Z2014⟩,⟨(R u53 Z2754 53),Z6564,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3860,Z7428,(R u65 Z431 65)⟩,⟨Z1336,(R Z5003 u79 79),Z1336,Z1336⟩,⟨Z2194,(R Z5835 u109 109),Z2194,Z2194⟩,⟨Z2908,(R Z6770 u13 13),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z823 1),(R Z4224 u109 109),(R Z7666 u64 64),(R u1 Z823 1)⟩,⟨(R Z1548 u96 96),Z5229,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2416,Z6193,Z2416,Z2416⟩,⟨(R Z3100 u123 123),(R Z6922 u13 13),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3471,Z7199,(R u65 Z32 65)⟩,⟨Z1079,(R Z4780 u78 78),Z1079,Z1079⟩,⟨(R u117 Z1903 117),Z5584,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2690,Z6418,Z2690,Z2690⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z3692,(R Z7334 u13 13),(R (R Z279 u66 66) u78 78)⟩,⟨Z1186,(R Z4899 u78 78),Z1186,Z1186⟩,⟨Z2042,Z5695,Z2042,Z2042⟩,⟨(R u117 Z2786 117),Z6630,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3884,Z7450,(R u4 Z555 4)⟩,⟨Z1410,(R (R Z5035 u79 79) u109 109),Z1410,Z1410⟩,⟨(R Z2239 u123 123),Z5914,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2932 121),(R Z6792 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z895,(R (R Z4457 u32 32) u96 96),Z7719,Z895⟩,⟨(R u1 Z1663 1),(R Z5260 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2486 112),(R Z6242 u13 13),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨(R Z3182 u64 64),Z6942,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3534,Z7245,(R u4 Z145 4)⟩,⟨Z1110,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1110,Z1110⟩,⟨Z1954,(R (R Z5606 u32 32) u96 96),Z1954,Z1954⟩,⟨Z2714,(R Z6490 u64 64),Z2714,Z2714⟩⟩,⟨⟨(R Z333 u79 79),Z3756,(R Z7359 u13 13),(R Z333 u79 79)⟩,⟨Z1231,(R Z4931 u79 79),Z1231,Z1231⟩,⟨(R u112 Z2070 112),(R Z5726 u109 109),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 Z2834 117),Z6676,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4027 u78 78),Z7477,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1470 u13 13),Z5069,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u112 Z2274 112),Z6014,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z2955 57),Z6845,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z943 u27 27),Z4520,(R Z7781 u64 64),(R Z943 u27 27)⟩,⟨(R u106 Z1755 106),Z5299,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u112 Z2502 112),(R Z6276 u13 13),(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3246,Z6992,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3591,Z7275,(R u68 Z163 68)⟩,⟨Z1128,(R Z4847 u78 78),Z1128,Z1128⟩,⟨Z1976,(R (R Z5640 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u117 Z2737 117),Z6537,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3806,(R (R Z7387 u13 13) u64 64),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2164 106),(R Z5793 u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2890,Z6719,Z2890,Z2890⟩⟩,⟨⟨Z715,(R Z4104 u79 79),(R Z7565 u64 64),Z715⟩,⟨Z1500,Z5134,Z1500,Z1500⟩,⟨(R Z2320 u13 13),Z6066,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u57 Z3013 57),Z6902,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z987 4),Z4679,(R Z7814 u64 64),(R u4 Z987 4)⟩,⟨Z1815,(R (R Z5343 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2582,Z6318,Z2582,Z2582⟩,⟨(R u112 Z3307 112),Z7023,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3388,(R Z7186 u13 13),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R Z4751 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),(R (R Z5519 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2661 u123 123),Z6378,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z228,Z3671,(R Z7302 u13 13),Z228⟩,⟨Z1167,(R (R Z4880 u78 78) u109 109),Z1167,Z1167⟩,⟨Z2021,Z5662,Z2021,Z2021⟩,⟨(R u53 Z2758 53),(R Z6568 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),Z3868,(R Z7433 u64 64),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R u91 Z1373 91),(R Z5010 u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2215,Z5855,Z2215,Z2215⟩,⟨(R u57 Z2914 57),(R Z6776 u13 13),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4421 u32 32) u96 96),(R Z7681 u64 64),(R u65 Z851 65)⟩,⟨Z1553,(R (R Z5235 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2420,Z6210,Z2420,Z2420⟩,⟨Z3105,(R Z6926 u13 13),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3489,Z7212,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R Z4787 u78 78),Z1090,Z1090⟩,⟨(R Z1919 u109 109),(R (R Z5592 u32 32) u96 96),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2697,Z6434,Z2697,Z2697⟩⟩,⟨⟨Z301,Z3725,(R (R Z7342 u13 13) u64 64),Z301⟩,⟨(R Z1204 u32 32),(R Z4903 u78 78),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2054 u48 48),Z5700,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2806,Z6644,Z2806,Z2806⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z3950,Z7457,(R u74 (R u68 Z574 68) 74)⟩,⟨(R Z1420 u32 32),(R Z5047 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2250,(R Z5968 u13 13),Z2250,Z2250⟩,⟨(R u121 Z2940 121),(R Z6805 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z903,(R (R Z4465 u32 32) u96 96),(R Z7731 u64 64),Z903⟩,⟨(R u65 Z1700 65),Z5267,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2490 112),(R Z6252 u13 13),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3200,(R Z6958 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3547,Z7253,(R u4 Z150 4)⟩,⟨Z1116,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1116,Z1116⟩,⟨Z1962,(R (R Z5621 u32 32) u96 96),Z1962,Z1962⟩,⟨Z2718,Z6498,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z340 4),Z3778,(R Z7366 u13 13),(R u4 Z340 4)⟩,⟨Z1235,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1235,Z1235⟩,⟨(R u112 Z2076 112),(R Z5730 u109 109),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u117 Z2844 117),(R Z6686 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z666,(R Z4035 u78 78),Z7483,Z666⟩,⟨Z1474,(R (R Z5075 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6028 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u121 Z2976 121),Z6853,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z954 91),Z4600,(R Z7790 u64 64),(R u91 Z954 91)⟩,⟨Z1782,Z5303,Z1782,Z1782⟩,⟨(R u112 Z2506 112),(R Z6282 u13 13),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨(R Z3259 u123 123),Z6998,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3596,Z7283,(R u68 Z171 68)⟩,⟨Z1134,(R Z4853 u78 78),Z1134,Z1134⟩,⟨Z1986,(R (R Z5644 u32 32) u96 96),Z1986,Z1986⟩,⟨(R u117 Z2741 117),Z6544,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3826,(R (R Z7391 u13 13) u64 64),(R u68 Z378 68)⟩,⟨Z1290,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1290,Z1290⟩,⟨(R u106 Z2173 106),Z5806,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2896,Z6727,Z2896,Z2896⟩⟩,⟨⟨Z725,(R Z4120 u79 79),(R Z7577 u64 64),Z725⟩,⟨Z1508,Z5163,Z1508,Z1508⟩,⟨Z2357,Z6082,Z2357,Z2357⟩,⟨(R Z3073 u64 64),Z6907,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z1002 68),Z4696,(R Z7822 u64 64),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R (R Z5349 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2601,Z6328,Z2601,Z2601⟩,⟨Z3337,Z7031,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,Z7191,(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R Z4764 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1865,Z5528,Z1865,Z1865⟩,⟨Z2668,Z6392,Z2668,Z2668⟩⟩,⟨⟨Z251,Z3680,(R (R Z7306 u13 13) u64 64),Z251⟩,⟨Z1175,(R Z4890 u78 78),Z1175,Z1175⟩,⟨Z2025,Z5679,Z2025,Z2025⟩,⟨(R u53 Z2762 53),Z6602,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3876,Z7438,(R Z517 u27 27)⟩,⟨(R u91 Z1384 91),(R Z5025 u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2222,Z5861,Z2222,Z2222⟩,⟨(R u57 Z2920 57),Z6781,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z877,(R (R (R Z4437 u32 32) u96 96) u109 109),(R Z7696 u64 64),Z877⟩,⟨Z1573,(R (R Z5241 u32 32) u96 96),Z1573,Z1573⟩,⟨(R u112 Z2435 112),Z6222,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6931 u13 13) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3498,Z7234,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,(R Z4815 u78 78),Z1100,Z1100⟩,⟨Z1937,(R (R Z5596 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2703,Z6450,Z2703,Z2703⟩⟩,⟨⟨Z306,Z3730,(R Z7349 u13 13),Z306⟩,⟨Z1211,(R (R Z4913 u79 79) u109 109),Z1211,Z1211⟩,⟨Z2059,Z5707,Z2059,Z2059⟩,⟨(R u53 Z2810 53),Z6654,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R (R (R Z3997 u32 32) u78 78) u96 96),Z7462,(R u74 (R u68 Z583 68) 74)⟩,⟨(R u91 Z1429 91),(R Z5052 u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2265 u42 42) u48 48),Z5982,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u121 Z2944 121),Z6825,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z914 u66 66),Z4480,Z7755,(R Z914 u66 66)⟩,⟨Z1724,Z5283,Z1724,Z1724⟩,⟨(R u112 Z2494 112),(R Z6258 u13 13),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3209,Z6976,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3570,Z7260,(R u4 Z154 4)⟩,⟨Z1120,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1120,Z1120⟩,⟨Z1968,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1968,Z1968⟩,⟨(R u53 Z2724 53),Z6514,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3784,(R Z7373 u13 13),(R u4 Z347 4)⟩,⟨(R u57 Z1253 57),(R Z4951 u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2100 57),Z5740,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2848 117),(R Z6698 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z676 u13 13),(R Z4068 u79 79),(R Z7487 u64 64),(R Z676 u13 13)⟩,⟨Z1481,(R (R Z5115 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u106 Z2284 106),Z6042,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6871,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z970,Z4613,(R Z7796 u64 64),Z970⟩,⟨Z1796,Z5308,Z1796,Z1796⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6292 u13 13) u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3291,Z7003,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z175,Z3620,Z7290,Z175⟩,⟨Z1146,(R Z4857 u78 78),Z1146,Z1146⟩,⟨Z2003,(R (R Z5648 u32 32) u96 96),Z2003,Z2003⟩,⟨(R u117 Z2745 117),Z6550,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3830,(R Z7395 u13 13),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1316,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1316,Z1316⟩,⟨(R u106 (R u74 Z2177 74) 106),Z5812,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z2900,Z6755,Z2900,Z2900⟩⟩,⟨⟨Z758,Z4167,Z7639,Z758⟩,⟨Z1518,Z5192,Z1518,Z1518⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z6098 u64 64),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3091,Z6912,Z3091,Z3091⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4737 u78 78) u79 79),Z7827,(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5388,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2610,Z6338,Z2610,Z2610⟩,⟨Z3353,(R Z7036 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,Z7195,(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R Z4773 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),Z5555,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2677,Z6406,Z2677,Z2677⟩⟩,⟨⟨Z270,Z3686,(R Z7328 u13 13),Z270⟩,⟨Z1181,(R Z4894 u78 78),Z1181,Z1181⟩,⟨Z2029,(R Z5685 u109 109),Z2029,Z2029⟩,⟨(R u117 Z2782 117),Z6618,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3880,Z7444,(R Z541 u79 79)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5030 u79 79) u109 109),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2230,Z5867,Z2230,Z2230⟩,⟨(R u57 Z2927 57),Z6788,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z887,(R (R Z4452 u32 32) u96 96),Z7709,Z887⟩,⟨(R u91 Z1592 91),(R (R Z5245 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 Z2482 112),(R Z6232 u64 64),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3158,Z6937,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3505,Z7239,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1104,(R Z4823 u78 78),Z1104,Z1104⟩,⟨Z1945,(R (R Z5602 u32 32) u96 96),Z1945,Z1945⟩,⟨Z2707,Z6474,Z2707,Z2707⟩⟩,⟨⟨(R Z328 u79 79),Z3737,(R Z7354 u13 13),(R Z328 u79 79)⟩,⟨Z1221,(R Z4923 u79 79),Z1221,Z1221⟩,⟨(R u112 Z2064 112),Z5721,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u53 Z2820 53),Z6666,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4005 u78 78),Z7472,(R u68 Z590 68)⟩,⟨(R Z1446 u96 96),(R Z5056 u79 79),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z5998,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u57 Z2948 57),Z6836,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z938 u27 27),Z4499,Z7764,(R Z938 u27 27)⟩,⟨(R Z1738 u42 42),(R Z5289 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u112 Z2498 112),(R Z6266 u13 13),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R Z3234 u64 64),Z6983,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3585,(R Z7264 u64 64),(R u4 Z158 4)⟩,⟨Z1124,(R Z4843 u78 78),Z1124,Z1124⟩,⟨Z1972,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1972,Z1972⟩,⟨(R u53 Z2731 53),Z6526,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3794,(R Z7380 u13 13),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),(R Z4975 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5748,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2880 u64 64),(R Z6710 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z711,(R Z4080 u79 79),Z7528,Z711⟩,⟨Z1496,(R (R Z5123 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2306,Z6054,Z2306,Z2306⟩,⟨(R u57 Z3001 57),(R Z6880 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4632 u109 109),Z7806,(R u4 Z980 4)⟩,⟨Z1805,Z5312,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6306,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u112 Z3298 112),(R Z7008 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3637,(R Z7294 u13 13),(R u65 Z207 65)⟩,⟨Z1157,(R Z4871 u78 78),Z1157,Z1157⟩,⟨Z2009,(R (R Z5652 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u117 Z2750 117),Z6558,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3839,Z7418,(R u65 Z424 65)⟩,⟨(R u74 Z1326 74),(R Z4998 u79 79),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z5823 u109 109),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z2904,(R Z6766 u13 13),Z2904,Z2904⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z4201 u32 32) u96 96),(R Z7651 u64 64),(R (R Z783 u32 32) u48 48)⟩,⟨Z1533,Z5207,Z1533,Z1533⟩,⟨Z2412,Z6174,Z2412,Z2412⟩,⟨Z3096,(R Z6916 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z4742 u78 78) u79 79),Z7837,(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),(R (R Z5509 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2634,(R Z6348 u64 64),Z2634,Z2634⟩,⟨Z3372,(R Z7178 u13 13),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3382,(R Z7183 u13 13),(R u1 Z8 1)⟩,⟨(R u53 Z1033 53),(R (R Z4748 u78 78) u79 79),Z7849,(R u53 Z1033 53)⟩,⟨(R u68 Z1854 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2649,Z6362,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z218 65),Z3647,(R Z7299 u13 13),(R u65 Z218 65)⟩,⟨Z1163,(R (R Z4877 u78 78) u109 109),Z1163,Z1163⟩,⟨Z2016,Z5659,Z2016,Z2016⟩,⟨(R u53 Z2755 53),(R Z6565 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z3861,Z7429,(R u106 (R u74 Z470 74) 106)⟩,⟨(R u91 Z1368 91),(R (R Z5004 u79 79) u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2196,(R Z5836 u109 109),Z2196,Z2196⟩,⟨Z2909,(R Z6773 u13 13),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4264 u32 32) u96 96),(R Z7672 u64 64),(R u65 Z840 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5231,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2417,Z6194,Z2417,Z2417⟩,⟨(R Z3101 u123 123),(R Z6923 u13 13),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3472,Z7200,(R u65 Z33 65)⟩,⟨Z1081,(R Z4782 u78 78),Z1081,Z1081⟩,⟨(R u117 Z1907 117),(R (R Z5587 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2692,Z6422,Z2692,Z2692⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z3696,(R Z7338 u13 13),(R (R Z280 u66 66) u78 78)⟩,⟨Z1195,(R Z4900 u78 78),Z1195,Z1195⟩,⟨Z2046,Z5696,Z2046,Z2046⟩,⟨(R u117 Z2787 117),Z6634,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3885,Z7451,(R u4 Z563 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5042 u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2240 u123 123),Z5954,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 Z2933 121),Z6796,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z897,(R (R Z4459 u32 32) u96 96),Z7720,Z897⟩,⟨(R u65 Z1689 65),Z5263,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2487 112),(R Z6244 u13 13),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3183,Z6943,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3536,Z7248,(R u4 Z146 4)⟩,⟨Z1113,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨Z1957,(R (R Z5607 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2715,(R Z6492 u64 64),Z2715,Z2715⟩⟩,⟨⟨Z334,Z3763,(R Z7360 u13 13),Z334⟩,⟨(R Z1232 u96 96),(R Z4933 u79 79),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2071 112),(R Z5727 u109 109),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u117 Z2835 117),Z6678,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4028 u78 78),Z7479,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1471 u13 13),Z5070,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u112 Z2275 112),Z6018,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z2973 121),Z6846,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z945 91),(R Z4524 u109 109),Z7784,(R u91 Z945 91)⟩,⟨(R Z1761 u66 66),Z5300,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2503 112),(R Z6278 u13 13),(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3247,Z6995,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3593,Z7279,(R u68 Z168 68)⟩,⟨Z1129,(R Z4848 u78 78),Z1129,Z1129⟩,⟨Z1977,(R (R Z5641 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2738 117),Z6538,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3808,(R Z7388 u13 13),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z5794 u109 109),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨Z2893,Z6721,Z2893,Z2893⟩⟩,⟨⟨Z722,(R Z4112 u79 79),Z7567,Z722⟩,⟨Z1505,Z5135,Z1505,Z1505⟩,⟨(R Z2321 u13 13),Z6070,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3052,Z6904,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z989 4),Z4680,Z7818,(R u4 Z989 4)⟩,⟨Z1816,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1816,Z1816⟩,⟨Z2585,Z6322,Z2585,Z2585⟩,⟨(R Z3312 u96 96),(R Z7026 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3390,(R (R Z7187 u13 13) u64 64),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2665 u123 123),Z6382,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z248,Z3672,(R Z7303 u13 13),Z248⟩,⟨Z1169,(R (R Z4881 u78 78) u109 109),Z1169,Z1169⟩,⟨Z2022,Z5675,Z2022,Z2022⟩,⟨(R u53 Z2759 53),Z6582,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z493,Z3873,Z7434,Z493⟩,⟨(R u91 Z1375 91),(R Z5011 u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2217,Z5856,Z2217,Z2217⟩,⟨(R u57 Z2916 57),(R Z6777 u13 13),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z859,(R (R Z4423 u32 32) u96 96),Z7682,Z859⟩,⟨Z1567,(R (R Z5236 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2421,Z6214,Z2421,Z2421⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6928 u13 13),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3491,Z7223,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R Z4798 u78 78),Z1093,Z1093⟩,⟨Z1924,(R (R Z5593 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2699,Z6442,Z2699,Z2699⟩⟩,⟨⟨Z302,Z3726,(R Z7344 u13 13),Z302⟩,⟨(R Z1207 u32 32),(R Z4904 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2055 u48 48),Z5704,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2807 53),Z6646,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3954,Z7458,(R u68 Z577 68)⟩,⟨(R u91 Z1422 91),(R Z5048 u79 79),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2252,Z5970,Z2252,Z2252⟩,⟨(R u121 Z2941 121),Z6818,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z908,(R (R Z4467 u32 32) u96 96),Z7742,Z908⟩,⟨Z1706,(R Z5277 u109 109),Z1706,Z1706⟩,⟨(R u112 Z2491 112),(R Z6253 u13 13),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3205,Z6966,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3548,Z7254,(R u4 Z151 4)⟩,⟨Z1117,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1117,Z1117⟩,⟨Z1963,(R (R Z5622 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u53 Z2721 53),Z6502,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3780,(R Z7367 u13 13),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R (R Z4944 u79 79) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2079,(R Z5731 u109 109),Z2079,Z2079⟩,⟨(R u117 Z2845 117),(R Z6688 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z667,(R Z4039 u78 78),Z7484,Z667⟩,⟨Z1475,Z5079,Z1475,Z1475⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6034,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u121 Z2977 121),Z6860,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z958 91),Z4604,(R Z7793 u64 64),(R u91 Z958 91)⟩,⟨Z1787,Z5304,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6284 u13 13),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3260 u123 123),(R Z7000 u64 64),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3606,Z7284,(R u68 Z172 68)⟩,⟨Z1135,(R Z4854 u78 78),Z1135,Z1135⟩,⟨Z1995,(R (R Z5645 u32 32) u96 96),Z1995,Z1995⟩,⟨(R u117 Z2742 117),Z6545,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3827,(R Z7392 u13 13),(R u68 Z379 68)⟩,⟨Z1293,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1293,Z1293⟩,⟨(R u106 Z2174 106),Z5807,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2897,(R Z6748 u13 13),Z2897,Z2897⟩⟩,⟨⟨(R Z728 u13 13),(R (R Z4140 u32 32) u96 96),Z7586,(R Z728 u13 13)⟩,⟨Z1509,(R Z5170 u109 109),Z1509,Z1509⟩,⟨Z2358,Z6086,Z2358,Z2358⟩,⟨(R Z3074 u64 64),Z6908,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z1004 68),Z4697,Z7823,(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),(R (R Z5350 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2602,Z6330,Z2602,Z2602⟩,⟨Z3341,(R Z7033 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3428,Z7192,(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),(R Z4765 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,Z5529,Z1871,Z1871⟩,⟨Z2671,Z6394,Z2671,Z2671⟩⟩,⟨⟨Z254,Z3682,(R Z7315 u13 13),Z254⟩,⟨Z1177,(R Z4891 u78 78),Z1177,Z1177⟩,⟨Z2026,(R Z5681 u109 109),Z2026,Z2026⟩,⟨(R u53 Z2763 53),Z6606,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z518 u27 27),Z3877,Z7439,(R Z518 u27 27)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5026 u79 79),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2224,Z5862,Z2224,Z2224⟩,⟨(R u57 Z2921 57),Z6784,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z879,(R (R (R Z4439 u32 32) u96 96) u109 109),Z7702,Z879⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5242 u32 32) u96 96),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2444,Z6224,Z2444,Z2444⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6934,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3500,Z7235,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R (R Z4818 u78 78) u109 109),Z1101,Z1101⟩,⟨Z1939,(R (R Z5597 u32 32) u96 96),Z1939,Z1939⟩,⟨Z2704,Z6453,Z2704,Z2704⟩⟩,⟨⟨Z310,Z3732,(R Z7350 u13 13),Z310⟩,⟨Z1212,(R Z4917 u79 79),Z1212,Z1212⟩,⟨Z2060,(R Z5717 u109 109),Z2060,Z2060⟩,⟨(R u53 Z2817 53),Z6658,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R (R Z3999 u32 32) u78 78) u96 96),Z7463,(R u74 (R u68 Z586 68) 74)⟩,⟨(R u91 Z1430 91),(R Z5053 u79 79),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2266 u42 42),Z5986,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6826,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R Z915 u66 66),Z4491,(R Z7758 u64 64),(R Z915 u66 66)⟩,⟨(R Z1734 u42 42),Z5284,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u112 Z2495 112),(R Z6260 u13 13),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3211,Z6979,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3581,Z7261,(R u4 Z155 4)⟩,⟨Z1121,(R Z4838 u78 78),Z1121,Z1121⟩,⟨Z1969,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1969,Z1969⟩,⟨(R u53 Z2725 53),Z6518,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3786,(R Z7374 u13 13),(R u4 Z351 4)⟩,⟨(R u57 Z1254 57),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2102 57),Z5742,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2859,Z6702,Z2859,Z2859⟩⟩,⟨⟨(R (R Z677 u10 10) u13 13),(R (R (R Z4069 u32 32) u79 79) u96 96),Z7509,(R (R Z677 u10 10) u13 13)⟩,⟨Z1485,(R (R Z5118 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u112 Z2285 112),Z6044,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u121 Z2981 121),(R Z6873 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z973 4),Z4616,Z7797,(R u4 Z973 4)⟩,⟨Z1797,Z5309,Z1797,Z1797⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6294,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u112 Z3293 112),Z7005,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3632,(R Z7291 u64 64),(R u1 Z176 1)⟩,⟨Z1151,(R Z4858 u78 78),Z1151,Z1151⟩,⟨Z2004,(R (R Z5649 u32 32) u96 96),Z2004,Z2004⟩,⟨(R u117 Z2747 117),Z6553,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3831,(R (R Z7396 u13 13) u64 64),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u74 Z1317 74),(R Z4991 u79 79),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u106 (R u74 Z2178 74) 106),Z5814,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨Z2901,Z6760,Z2901,Z2901⟩⟩,⟨⟨Z759,Z4171,Z7641,Z759⟩,⟨Z1519,(R (R Z5195 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u112 Z2388 112),(R Z6100 u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3092,Z6913,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R Z7831 u64 64),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R Z5394 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,Z6340,Z2611,Z2611⟩,⟨Z3355,(R Z7173 u13 13),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3465,Z7196,(R u65 Z29 65)⟩,⟨Z1070,(R (R Z4776 u78 78) u109 109),Z1070,Z1070⟩,⟨(R u53 Z1888 53),(R Z5562 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2679,Z6409,Z2679,Z2679⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3689,(R Z7329 u13 13),(R (R Z275 u66 66) u78 78)⟩,⟨Z1182,(R Z4895 u78 78),Z1182,Z1182⟩,⟨Z2030,(R Z5686 u109 109),Z2030,Z2030⟩,⟨(R u117 Z2783 117),Z6622,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z546,Z3881,Z7447,Z546⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5032 u79 79) u109 109),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2233,Z5868,Z2233,Z2233⟩,⟨(R u57 Z2928 57),Z6789,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z888,(R (R Z4453 u32 32) u96 96),Z7713,Z888⟩,⟨Z1594,(R (R Z5246 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u112 Z2483 112),(R Z6234 u13 13),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨(R Z3179 u64 64),Z6939,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3527,Z7241,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R Z4824 u78 78),Z1105,Z1105⟩,⟨Z1947,(R (R Z5603 u32 32) u96 96),Z1947,Z1947⟩,⟨Z2709,Z6478,Z2709,Z2709⟩⟩,⟨⟨(R Z329 u79 79),Z3738,(R Z7356 u13 13),(R Z329 u79 79)⟩,⟨Z1224,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1224,Z1224⟩,⟨(R u112 Z2065 112),Z5722,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u53 Z2821 53),(R Z6670 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4008 u78 78),(R Z7473 u64 64),(R u68 Z592 68)⟩,⟨Z1447,Z5059,Z1447,Z1447⟩,⟨(R u106 Z2270 106),Z6002,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2950 57),Z6840,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z940,Z4504,(R Z7765 u64 64),Z940⟩,⟨(R u106 Z1743 106),(R Z5290 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u112 Z2499 112),(R Z6270 u13 13),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R Z3235 u64 64),Z6988,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3586,Z7268,(R u68 Z160 68)⟩,⟨Z1125,(R Z4844 u78 78),Z1125,Z1125⟩,⟨Z1973,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1973,Z1973⟩,⟨(R u53 Z2732 53),(R Z6530 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3799,(R (R Z7382 u13 13) u64 64),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),(R Z4977 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z5751,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2881 u64 64),(R Z6712 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z712,(R Z4088 u79 79),(R Z7530 u64 64),Z712⟩,⟨Z1497,(R (R Z5124 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2316,Z6058,Z2316,Z2316⟩,⟨(R u57 Z3002 57),(R Z6882 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4644 u109 109),(R Z7807 u64 64),(R u4 Z982 4)⟩,⟨Z1808,(R (R Z5327 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2560,Z6309,Z2560,Z2560⟩,⟨Z3301,(R Z7015 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3639,(R Z7295 u13 13),(R u65 Z208 65)⟩,⟨Z1158,(R Z4872 u78 78),Z1158,Z1158⟩,⟨Z2010,Z5654,Z2010,Z2010⟩,⟨(R u117 Z2751 117),Z6560,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3854,Z7423,(R u65 Z427 65)⟩,⟨(R u74 Z1328 74),(R Z4999 u79 79),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u106 Z2183 106),(R Z5826 u109 109),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2905,(R Z6767 u13 13),Z2905,Z2905⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4203 u32 32) u96 96),Z7657,(R (R Z784 u32 32) u48 48)⟩,⟨Z1535,(R (R Z5222 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2413,Z6178,Z2413,Z2413⟩,⟨Z3097,(R Z6917 u13 13),Z3097,Z3097⟩⟩,⟨⟨Z1018,(R (R (R Z4743 u78 78) u79 79) u109 109),(R Z7839 u64 64),Z1018⟩,⟨(R u4 Z1838 4),(R (R Z5510 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2635,Z6350,Z2635,Z2635⟩,⟨Z3373,(R Z7179 u13 13),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3384,(R Z7184 u13 13),(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),(R (R Z4749 u78 78) u79 79),(R Z7851 u64 64),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),(R (R Z5517 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2658,Z6370,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z219 65),Z3649,(R Z7300 u13 13),(R u65 Z219 65)⟩,⟨Z1164,(R (R Z4878 u78 78) u109 109),Z1164,Z1164⟩,⟨Z2018,Z5660,Z2018,Z2018⟩,⟨(R u53 Z2756 53),(R Z6566 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z3862,Z7430,(R u106 (R u74 Z476 74) 106)⟩,⟨(R u91 Z1370 91),(R Z5008 u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2198,(R Z5837 u109 109),Z2198,Z2198⟩,⟨Z2910,(R Z6774 u13 13),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z845 65),(R Z4284 u109 109),Z7674,(R u65 Z845 65)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5233,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2418,Z6202,Z2418,Z2418⟩,⟨(R Z3102 u123 123),(R Z6924 u13 13),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3475,(R Z7201 u64 64),(R (R u65 Z34 65) u66 66)⟩,⟨Z1087,(R Z4783 u78 78),Z1087,Z1087⟩,⟨(R u117 Z1909 117),(R (R Z5589 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2693,Z6426,Z2693,Z2693⟩⟩,⟨⟨Z281,Z3719,(R Z7339 u13 13),Z281⟩,⟨Z1198,(R Z4901 u78 78),Z1198,Z1198⟩,⟨(R Z2051 u48 48),Z5698,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u117 Z2788 117),Z6638,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3886,(R Z7452 u64 64),(R u4 Z564 4)⟩,⟨(R Z1418 u27 27),(R Z5043 u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2241 u123 123),Z5962,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 Z2934 121),Z6798,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z899,(R (R Z4461 u32 32) u96 96),Z7723,Z899⟩,⟨(R u65 Z1692 65),Z5264,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2488 112),(R Z6246 u13 13),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3197,Z6944,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3540,Z7251,(R u4 Z147 4)⟩,⟨Z1114,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z1114,Z1114⟩,⟨Z1959,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1959,Z1959⟩,⟨Z2716,Z6493,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z335 4),Z3775,(R (R Z7361 u13 13) u64 64),(R u4 Z335 4)⟩,⟨(R Z1233 u96 96),(R Z4935 u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2072,(R Z5728 u109 109),Z2072,Z2072⟩,⟨(R u117 Z2836 117),Z6680,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4031 u78 78),Z7480,(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1472 u13 13),Z5071,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2276,Z6022,Z2276,Z2276⟩,⟨(R u121 Z2974 121),(R Z6847 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z948 91),Z4548,(R Z7786 u64 64),(R u91 Z948 91)⟩,⟨Z1765,Z5301,Z1765,Z1765⟩,⟨(R u112 Z2504 112),(R Z6280 u13 13),(R u112 Z2504 112),(R u112 Z2504 112)⟩,⟨Z3257,Z6996,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3594,Z7280,(R u68 Z169 68)⟩,⟨Z1130,(R Z4850 u78 78),Z1130,Z1130⟩,⟨Z1982,(R (R Z5642 u32 32) u96 96),Z1982,Z1982⟩,⟨(R u117 Z2739 117),Z6541,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3809,(R Z7389 u13 13),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5795 u109 109),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z2894,Z6722,Z2894,Z2894⟩⟩,⟨⟨Z723,(R Z4116 u79 79),Z7575,Z723⟩,⟨Z1506,Z5137,Z1506,Z1506⟩,⟨Z2348,Z6074,Z2348,Z2348⟩,⟨Z3062,Z6905,Z3062,Z3062⟩⟩,⟨⟨(R u4 Z990 4),Z4681,Z7819,(R u4 Z990 4)⟩,⟨Z1817,(R (R Z5346 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2598,Z6324,Z2598,Z2598⟩,⟨Z3317,Z7028,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,Z7188,(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),(R Z4756 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),Z5521,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z6386,Z2666,Z2666⟩⟩,⟨⟨Z249,Z3675,(R Z7304 u13 13),Z249⟩,⟨Z1172,(R (R Z4882 u78 78) u109 109),Z1172,Z1172⟩,⟨Z2023,Z5676,Z2023,Z2023⟩,⟨(R u53 Z2760 53),Z6594,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3874,Z7435,(R Z514 u27 27)⟩,⟨(R u91 Z1379 91),(R (R Z5021 u79 79) u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2219,Z5858,Z2219,Z2219⟩,⟨(R u57 Z2917 57),(R (R Z6778 u13 13) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z864,(R (R Z4424 u32 32) u96 96),(R Z7684 u64 64),Z864⟩,⟨Z1568,(R (R Z5238 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u112 Z2432 112),Z6218,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6929 u13 13),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7224,Z88⟩,⟨Z1097,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1097,Z1097⟩,⟨Z1928,(R (R Z5594 u32 32) u96 96),Z1928,Z1928⟩,⟨Z2700,(R Z6446 u64 64),Z2700,Z2700⟩⟩,⟨⟨Z303,Z3727,(R Z7347 u13 13),Z303⟩,⟨(R Z1208 u32 32),(R (R (R Z4908 u32 32) u79 79) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2056 u48 48),Z5705,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2808 53),(R Z6650 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3958,Z7459,(R u68 Z580 68)⟩,⟨(R u91 Z1423 91),(R Z5049 u79 79),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2263 u42 42) u48 48),Z5974,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u121 Z2942 121),Z6819,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z911 u66 66),(R (R Z4468 u32 32) u96 96),(R Z7747 u64 64),(R Z911 u66 66)⟩,⟨Z1712,Z5280,Z1712,Z1712⟩,⟨(R u112 Z2492 112),(R Z6254 u13 13),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3206,(R Z6970 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3550,(R Z7256 u64 64),(R u4 Z152 4)⟩,⟨Z1118,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1118,Z1118⟩,⟨Z1965,(R (R Z5623 u32 32) u96 96),Z1965,Z1965⟩,⟨(R u53 Z2722 53),Z6506,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3782,(R Z7368 u13 13),(R u4 Z345 4)⟩,⟨(R u57 Z1244 57),(R Z4948 u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,⟨(R u117 Z2846 117),Z6690,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z668,(R Z4052 u79 79),(R Z7485 u64 64),Z668⟩,⟨Z1476,Z5087,Z1476,Z1476⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6038 u13 13),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6862 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u91 Z961 91),Z4608,Z7794,(R u91 Z961 91)⟩,⟨Z1788,Z5305,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6286 u13 13),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3261,Z7001,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3611,Z7287,(R u68 Z173 68)⟩,⟨Z1137,(R Z4855 u78 78),Z1137,Z1137⟩,⟨Z1998,(R (R Z5646 u32 32) u96 96),Z1998,Z1998⟩,⟨(R u117 Z2743 117),Z6546,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z384,Z3828,(R Z7393 u13 13),Z384⟩,⟨(R Z1313 u10 10),(R (R (R Z4988 u32 32) u79 79) u96 96),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z5808,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨Z2898,Z6749,Z2898,Z2898⟩⟩,⟨⟨(R Z729 u13 13),Z4143,(R Z7596 u64 64),(R Z729 u13 13)⟩,⟨Z1510,Z5179,Z1510,Z1510⟩,⟨Z2368,Z6090,Z2368,Z2368⟩,⟨(R Z3075 u64 64),Z6910,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z1006 68),Z4704,Z7824,(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),(R (R Z5351 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2607,Z6334,Z2607,Z2607⟩,⟨Z3351,Z7034,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,Z7193,(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),(R Z4766 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),Z5531,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2673,(R Z6398 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z257,Z3683,(R Z7316 u13 13),Z257⟩,⟨Z1178,(R Z4892 u78 78),Z1178,Z1178⟩,⟨Z2027,(R Z5683 u109 109),Z2027,Z2027⟩,⟨(R u117 Z2780 117),Z6610,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3878,Z7440,(R u91 Z529 91)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5027 u79 79),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2226,Z5864,Z2226,Z2226⟩,⟨(R u57 Z2922 57),Z6786,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z882,(R (R (R Z4440 u32 32) u96 96) u109 109),(R Z7704 u64 64),Z882⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R Z5243 u32 32) u96 96),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6226,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6935,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3501,(R Z7237 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1102,(R Z4820 u78 78),Z1102,Z1102⟩,⟨Z1942,(R (R Z5599 u32 32) u96 96),Z1942,Z1942⟩,⟨Z2705,Z6466,Z2705,Z2705⟩⟩,⟨⟨Z317,Z3733,(R (R Z7352 u13 13) u64 64),Z317⟩,⟨Z1215,(R Z4918 u79 79),Z1215,Z1215⟩,⟨(R u112 Z2061 112),Z5719,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u53 Z2818 53),Z6660,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7464,(R u74 (R u68 Z587 68) 74)⟩,⟨Z1435,(R Z5054 u79 79),Z1435,Z1435⟩,⟨(R Z2267 u48 48),Z5989,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z2946,(R Z6828 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z916 u66 66),Z4492,(R Z7762 u64 64),(R Z916 u66 66)⟩,⟨Z1735,(R Z5286 u109 109),Z1735,Z1735⟩,⟨(R u112 Z2496 112),(R Z6262 u13 13),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R Z3232 u64 64),(R Z6981 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3582,Z7262,(R u4 Z156 4)⟩,⟨Z1122,(R Z4840 u78 78),Z1122,Z1122⟩,⟨Z1970,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1970,Z1970⟩,⟨(R u53 Z2728 53),Z6522,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3787,(R (R Z7376 u13 13) u64 64),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4967 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5743,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2869,(R Z6706 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z678 u10 10),(R (R (R Z4071 u32 32) u79 79) u96 96),Z7510,(R Z678 u10 10)⟩,⟨Z1487,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1487,Z1487⟩,⟨(R u112 Z2287 112),Z6046,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6878,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z976 4),Z4620,Z7803,(R u4 Z976 4)⟩,⟨Z1802,Z5310,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6298,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3295,Z7006,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3633,(R Z7292 u64 64),(R u65 Z202 65)⟩,⟨Z1153,(R (R Z4868 u78 78) u109 109),Z1153,Z1153⟩,⟨Z2007,(R (R Z5650 u32 32) u96 96),Z2007,Z2007⟩,⟨(R u117 Z2748 117),Z6554,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3835,(R (R Z7397 u13 13) u64 64),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u74 Z1320 74),(R Z4993 u79 79),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5815,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z2902,Z6761,Z2902,Z2902⟩⟩,⟨⟨Z760,Z4175,Z7648,Z760⟩,⟨Z1520,(R Z5200 u109 109),Z1520,Z1520⟩,⟨(R u106 Z2391 106),(R Z6170 u13 13),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3093,Z6914,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4739 u78 78) u79 79),Z7834,(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5416,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,Z6342,Z2613,Z2613⟩,⟨Z3357,(R Z7176 u13 13),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3469,Z7197,(R u65 Z30 65)⟩,⟨Z1076,(R Z4778 u78 78),Z1076,Z1076⟩,⟨(R u53 Z1891 53),Z5573,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2681,Z6410,Z2681,Z2681⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z3690,(R Z7332 u13 13),(R (R Z276 u66 66) u78 78)⟩,⟨Z1183,(R Z4896 u78 78),Z1183,Z1183⟩,⟨Z2033,Z5693,Z2033,Z2033⟩,⟨(R u117 Z2784 117),(R Z6626 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3882,Z7448,(R u4 Z551 4)⟩,⟨Z1394,(R (R Z5033 u79 79) u109 109),Z1394,Z1394⟩,⟨(R Z2236 u123 123),Z5869,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2929 57),Z6790,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z890,(R (R Z4455 u32 32) u96 96),Z7714,Z890⟩,⟨(R u91 Z1597 91),(R Z5250 u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 Z2484 112),(R Z6236 u13 13),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨(R Z3180 u64 64),Z6940,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3530,Z7243,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,(R Z4825 u78 78),Z1107,Z1107⟩,⟨Z1948,(R (R Z5604 u32 32) u96 96),Z1948,Z1948⟩,⟨Z2710,Z6482,Z2710,Z2710⟩⟩,⟨⟨Z330,Z3739,(R Z7357 u13 13),Z330⟩,⟨(R Z1229 u96 96),(R Z4928 u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2066,Z5723,Z2066,Z2066⟩,⟨(R u53 Z2822 53),(R Z6672 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4013 u78 78),Z7474,(R (R Z646 u78 78) u79 79)⟩,⟨Z1448,(R (R Z5060 u32 32) u96 96),Z1448,Z1448⟩,⟨(R u106 Z2271 106),Z6006,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z2951 57),Z6842,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z941 u27 27),Z4505,(R Z7767 u64 64),(R Z941 u27 27)⟩,⟨(R u106 Z1746 106),(R Z5291 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u112 Z2500 112),(R Z6272 u13 13),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3237,Z6989,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3587,Z7269,(R u68 Z161 68)⟩,⟨Z1126,(R Z4845 u78 78),Z1126,Z1126⟩,⟨Z1974,(R (R Z5638 u32 32) u96 96),Z1974,Z1974⟩,⟨(R u53 Z2735 53),(R Z6532 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3801,(R Z7384 u13 13),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4978 u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2125 121),Z5752,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2882,(R Z6715 u13 13),Z2882,Z2882⟩⟩,⟨⟨Z713,(R (R Z4092 u79 79) u109 109),Z7534,Z713⟩,⟨Z1498,(R (R Z5125 u32 32) u96 96),Z1498,Z1498⟩,⟨(R Z2318 u13 13),Z6061,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u57 Z3010 57),(R Z6883 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4648 u109 109),Z7810,(R u4 Z984 4)⟩,⟨Z1813,(R (R Z5340 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2576,Z6310,Z2576,Z2576⟩,⟨(R u112 Z3302 112),Z7018,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3641,(R Z7296 u13 13),(R u65 Z212 65)⟩,⟨Z1160,(R Z4873 u78 78),Z1160,Z1160⟩,⟨Z2012,(R Z5655 u109 109),Z2012,Z2012⟩,⟨(R u117 Z2752 117),Z6561,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3858,Z7424,(R u65 Z428 65)⟩,⟨(R u74 Z1330 74),(R Z5000 u79 79),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2189,(R Z5828 u109 109),Z2189,Z2189⟩,⟨Z2906,(R Z6768 u13 13),Z2906,Z2906⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4204 u32 32) u96 96),(R Z7659 u64 64),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1544,Z5226,Z1544,Z1544⟩,⟨Z2414,Z6182,Z2414,Z2414⟩,⟨Z3098,(R Z6920 u13 13),Z3098,Z3098⟩⟩,⟨⟨Z1023,(R (R Z4745 u78 78) u79 79),(R Z7841 u64 64),Z1023⟩,⟨(R u68 Z1848 68),(R (R Z5512 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2639,Z6354,Z2639,Z2639⟩,⟨Z3375,(R Z7180 u13 13),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38796 ok38796)
