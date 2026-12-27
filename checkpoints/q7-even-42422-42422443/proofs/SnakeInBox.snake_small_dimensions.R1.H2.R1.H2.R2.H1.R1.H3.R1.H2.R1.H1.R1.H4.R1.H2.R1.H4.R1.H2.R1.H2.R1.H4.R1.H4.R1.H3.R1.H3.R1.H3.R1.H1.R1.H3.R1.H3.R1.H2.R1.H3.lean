import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s22465 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1135020364117164060) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 8117288045344570212364) (lf 3959791659) (lf 3959791659)) (node (lf 120960038027404) (lf 7010591507102250238000) (lf 120960038027404) (lf 120960038027404)) (lf 1024123)) (node (node (lf 1155085) (lf 9371954891426951331886) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 7010555459613533536270) (lf 132503030849709) (lf 132503030849709)) (lf 14832853195) (lf 3277089)) (node (node (lf 1677910037) (lf 117661569302606) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 7010456384819777716246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15571132580) (lf 3318163)) (node (node (lf 855771900466610318) (lf 8855464099248444571744) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13758963909) (lf 7969732118148251156512) (lf 13758963909) (lf 13758963909)) (lf 8523735143) (lf 963872583899070522))) (node (node (node (lf 1597603) (lf 98967589650476) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 8117360102938608271372) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192783) (lf 1044931877553176624) (lf 62128917192783) (lf 62128917192783)) (lf 2089151)) (node (node (lf 9961593105863934074886) (lf 8264979114614571089974) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3959840787) (lf 675621313334919188) (lf 3959840787) (lf 3959840787)) (lf 15101305051) (lf 3309873)) (node (node (lf 14563942553) (lf 139652339056726) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860085) (lf 846759198686937110) (lf 68723570860085) (lf 68723570860085)) (lf 62129454227529) (lf 3539307)) (node (node (lf 29140078370853) (lf 5534662810227242549260) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436416071) (lf 7010609512704666730528) (lf 5436416071) (lf 5436416071)) (lf 7584210993) (lf 16107217008))) (node (node (node (lf 1368199) (lf 8855446056262632734764) (lf 1368199) (lf 1368199)) (node (lf 846773498580123812) (lf 8117423153333391573004) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1761367) (lf 8117423179721670639676) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 9731956877) (lf 9298167919530025418806) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 6936696429023057936404) (lf 1499191) (lf 1499191)) (lf 2089185) (lf 3506491)) (node (node (lf 51129505521691) (lf 136354743648356) (lf 51129505521691) (lf 51129505521691)) (node (lf 138551150149804) (lf 8117288053041151606810) (lf 138551150149804) (lf 138551150149804)) (lf 9150634525732254580904) (lf 3416479)) (node (node (lf 88858040197222780681601030) (lf 7010429357724455305228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302231115) (lf 1044923081460154400) (lf 5302231115) (lf 5302231115)) (lf 811091) (lf 1035951068658057312))) (node (node (node (lf 1646745) (lf 125356003328046) (lf 1646745) (lf 1646745)) (node (lf 105015240155303) (lf 5903651735997144842254) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101272279) (lf 8560280146579838173246) (lf 15101272279) (lf 15101272279)) (lf 3178773)) (node (node (lf 29139004465171) (lf 9371927876426256826426) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511025036863824265240) (lf 8560081965106489327636) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 53332287299617) (lf 3408207)) (node (node (lf 51131384569869) (lf 9298167931624653324364) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325167) (lf 828746999200677914) (lf 17114325167) (lf 17114325167)) (lf 15973564586) (lf 113258757996572)) (node (node (lf 3825606697) (lf 6789095450437302304780) (lf 3825606697) (lf 3825606697)) (node (lf 51132458688581) (lf 6789194543922755797030) (lf 51132458688581) (lf 51132458688581)) (lf 2089143) (lf 13825064988)))) (node (node (node (node (lf 1138821) (lf 1035951066443415580) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 7231862344203410636812) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 8560118009296671146032) (lf 44535523106831) (lf 44535523106831)) (lf 2072701)) (node (node (lf 81000833945388945089052676) (lf 112162266251316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030833297) (lf 7010609502809062080526) (lf 132503030833297) (lf 132503030833297)) (lf 120960977551514) (lf 3260711)) (node (node (lf 2214797333) (lf 126457662455886) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559979) (lf 7010483406417541988374) (lf 105016045559979) (lf 105016045559979)) (lf 13208364209916567371814) (lf 3424613)) (node (node (lf 1297054836503805968) (lf 9372026976508780085344) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8412634141899923931268) (lf 747685504442744864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8523735087) (lf 14362386518))) (node (node (node (lf 303109) (lf 113261241024556) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651596) (lf 7305739392490930634764) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901350691461164236816) (lf 7969840217733447778360) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8523817073)) (node (node (lf 7600842263877932630150) (lf 119858981978166) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 6125012668180596998164) (lf 64324987297813) (lf 64324987297813)) (lf 16980353243) (lf 3408183)) (node (node (lf 50031738724379) (lf 131956025983066) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661785629) (lf 7969849206241004863510) (lf 33538661785629) (lf 33538661785629)) (lf 108807751488355205353373736) (lf 3482023)) (node (node (lf 88253503491431971867082756) (lf 6789041407241773760524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 8117414157129253093408) (lf 5973286981) (lf 5973286981)) (lf 62129454063665) (lf 16912449541))) (node (node (node (lf 1187975) (lf 7527091332868290822190) (lf 1187975) (lf 1187975)) (node (lf 846773498580074636) (lf 990868890010124300) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1540279456911474710) (lf 8117459208518689669180) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 3211529)) (node (node (lf 11879456909) (lf 113262180548666) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 8117288049742616723476) (lf 30239992635415) (lf 30239992635415)) (lf 1761487) (lf 3277119)) (node (node (lf 33537051025421) (lf 136354877866086) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216705583) (lf 7010510430214329516058) (lf 69823216705583) (lf 69823216705583)) (lf 893003) (lf 3539325)) (node (node (lf 6715398561535624495238) (lf 8117234002149041668108) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6107521035) (lf 7010510435711887654948) (lf 6107521035) (lf 6107521035)) (lf 8389599349) (lf 11677319196))) (node (node (node (lf 1812045835) (lf 138550143057966) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 693632413309550606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101272217) (lf 1044942872669454404) (lf 15101272217) (lf 15101272217)) (lf 3326229)) (node (node (lf 12147925139) (lf 9371972912422530613306) (lf 12147925139) (lf 12147925139)) (node (lf 101717107974297) (lf 7010609506107596963860) (lf 101717107974297) (lf 101717107974297)) (lf 15101304993) (lf 3244369)) (node (node (lf 12819112091) (lf 8855446074954330406990) (lf 12819112091) (lf 12819112091)) (node (lf 13624713411) (lf 7969840201240773361690) (lf 13624713411) (lf 13624713411)) (lf 7584194605) (lf 11543814188)) (node (node (lf 11879653543) (lf 7969687071156861091852) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 7010591501604692099110) (lf 44535388872717) (lf 44535388872717)) (lf 1144050660230742198) (lf 15301640220)))) (node (node (node (node (lf 1204359) (lf 1035953265466703900) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 747674509326467084) (lf 12550791339) (lf 12550791339)) (node (lf 13893198023) (lf 8117414165925346115632) (lf 13893198023) (lf 13893198023)) (lf 114852565098911132447113276)) (node (node (lf 918813498284261508) (lf 123157382692916) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1080961229026295952) (lf 8117414147233648443406) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 53332555816989) (lf 3506477)) (node (node (lf 5972959257) (lf 139651802185806) (lf 5972959257) (lf 5972959257)) (node (lf 104466222637226) (lf 6936714444521079078934) (lf 104466222637226) (lf 104466222637226)) (lf 1071984270166769830) (lf 3408231)) (node (node (lf 15100813457) (lf 9372026978707803340900) (lf 15100813457) (lf 15100813457)) (node (lf 113812943986883) (lf 792721500716531744) (lf 113812943986883) (lf 113812943986883)) (lf 16175194319) (lf 14630838362))) (node (node (node (lf 1351813) (lf 125355869110316) (lf 1351813) (lf 1351813)) (node (lf 103915728511147) (lf 7010609501709550452748) (lf 103915728511147) (lf 103915728511147)) (node (lf 14832836757) (lf 8117423177522647384120) (lf 14832836757) (lf 14832836757)) (lf 8389599329)) (node (node (lf 3288473615) (lf 136351656640566) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447573) (lf 7010456383720266088468) (lf 103916265447573) (lf 103916265447573)) (lf 16980353229) (lf 3211577)) (node (node (lf 12550627467) (lf 125359358771296) (lf 12550627467) (lf 12550627467)) (node (lf 103916399665325) (lf 1044917583902015510) (lf 103916399665325) (lf 103916399665325)) (lf 132506789404873) (lf 3506547)) (node (node (lf 99517413531813) (lf 8117206980551277395980) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159881) (lf 7969849211738563002400) (lf 7047159881) (lf 7047159881)) (lf 16175186152) (lf 17046683653))) (node (node (node (lf 1187973) (lf 102266258800686) (lf 1187973) (lf 1187973)) (node (lf 34637904994319) (lf 6789068429939049660430) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564384967) (lf 8117540273311982485564) (lf 14564384967) (lf 14564384967)) (lf 3326217)) (node (node (lf 1812111379) (lf 125356808634426) (lf 1812111379) (lf 1812111379)) (node (lf 11437260579116744491030) (lf 7231862348601457147924) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1843297) (lf 3260741)) (node (node (lf 33537319477269) (lf 138554572243056) (lf 33537319477269) (lf 33537319477269)) (node (lf 1432213954964668462) (lf 7010555466210603302938) (lf 1432213954964668462) (lf 1432213954964668462)) (lf 909355) (lf 3441023)) (node (node (lf 8486322024707295297670) (lf 6124994649384040972300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 6936804524210208047140) (lf 13758980235) (lf 13758980235)) (lf 8389566517) (lf 963870381587218460))) (node (node (node (lf 11476770955) (lf 8265069182209072152622) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 6789122473134578204686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136904298930329) (lf 1044953867785797712) (lf 136904298930329) (lf 136904298930329)) (lf 3293463)) (node (node (lf 10256632912558071889926) (lf 119860458373196) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 833265998702641304) (lf 855765298430066708) (lf 833265998702641304) (lf 833265998702641304)) (lf 843875) (lf 3178841)) (node (node (lf 1319055) (lf 9298167937122211463254) (lf 1319055) (lf 1319055)) (node (lf 55530505150531) (lf 8117423161029972967450) (lf 55530505150531) (lf 55530505150531)) (lf 8389501005) (lf 837769595309211702)) (node (node (lf 12416524453) (lf 6125039685380314759180) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 7010609516003201613862) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8120901689) (lf 16912449564)))) (node (node (node (node (lf 1335435) (lf 1117024657037197340) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 7010555458514021908492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523156041) (lf 8117423173124600873008) (lf 44535523156041) (lf 44535523156041)) (lf 2089087)) (node (node (lf 43433863553039) (lf 138550545711156) (lf 43433863553039) (lf 43433863553039)) (node (lf 3557187603) (lf 990869989521752078) (lf 3557187603) (lf 3557187603)) (lf 68725987057741) (lf 3522863)) (node (node (lf 10805780629) (lf 126458199326806) (lf 10805780629) (lf 10805780629)) (node (lf 104466155389082) (lf 828744800177422358) (lf 104466155389082) (lf 104466155389082)) (lf 66528037642343) (lf 3359083)) (node (node (lf 11476967587) (lf 846777891659677752) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 7010591498306157215776) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16040911023) (lf 15033491552))) (node (node (node (lf 319495) (lf 138550008840236) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 8117414146134136815628) (lf 103915728511141) (lf 103915728511141)) (node (lf 14765719700) (lf 8117540271112959230008) (lf 14765719700) (lf 14765719700)) (lf 3162371)) (node (node (lf 5435957261) (lf 9371873831031705026614) (lf 5435957261) (lf 5435957261)) (node (lf 103366442524820) (lf 8559982885914686996500) (lf 103366442524820) (lf 103366442524820)) (lf 1843419) (lf 3359035)) (node (node (lf 981886983751221386) (lf 138553498501216) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916332548268) (lf 6936696432321592819738) (lf 103916332548268) (lf 103916332548268)) (lf 136905372803241) (lf 3187075)) (node (node (lf 8412526037914533249156) (lf 6124985642184786214924) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 7969876233336327274528) (lf 14564270277) (lf 14564270277)) (lf 16175136944) (lf 1008919575289135182))) (node (node (node (lf 1253521) (lf 113261375242286) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 5903633721598635327502) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332287348809) (lf 972881979022901310) (lf 53332287348809) (lf 53332287348809)) (lf 3211535)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 8117315071340380995604) (lf 31339772813337) (lf 31339772813337)) (lf 6510321745) (lf 3391821)) (node (node (lf 51131384602653) (lf 139654889193596) (lf 51131384602653) (lf 51131384602653)) (node (lf 140200551866543) (lf 8560081968405024210970) (lf 140200551866543) (lf 140200551866543)) (lf 109412288176133264657432618) (lf 3342721)) (node (node (lf 7046766631) (lf 8117243009348296425484) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 8117414159328276348964) (lf 14698504387) (lf 14698504387)) (lf 2040023) (lf 1080963973643681820))) (node (node (node (lf 13624270987) (lf 8412724199592309817390) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 720654011073822734) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 12765696388745191374874) (lf 3522845)) (node (node (lf 12282175639) (lf 131955086458956) (lf 12282175639) (lf 12282175639)) (node (lf 1116994424494424216) (lf 990873288056635412) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 107598678076773038304280612) (lf 3440987)) (node (node (lf 1564827) (lf 9371954915616207143002) (lf 1564827) (lf 1564827)) (node (lf 13490495683) (lf 8117540254620284813338) (lf 13490495683) (lf 13490495683)) (lf 7584211047) (lf 1144014369970962486)) (node (node (lf 15637881001) (lf 7010483400919983849484) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 855775194034716710) (lf 121509793849485) (lf 121509793849485)) (lf 16712016057) (lf 1008918473160097820))))) (node (node (node (node (node (lf 286731) (lf 1135024762163740700) (lf 286731) (lf 286731)) (node (lf 3020251147) (lf 8560009903114404757516) (lf 3020251147) (lf 3020251147)) (node (lf 990904631520952460) (lf 828759093828583472) (lf 990904631520952460) (lf 990904631520952460)) (lf 1040507)) (node (node (lf 42333143932939) (lf 9371981913024715604014) (lf 42333143932939) (lf 42333143932939)) (node (lf 132503030849705) (lf 792711605111881742) (lf 132503030849705) (lf 132503030849705)) (lf 14832853147) (lf 3326241)) (node (node (lf 2214797335) (lf 119860592590926) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 8117261029244364079126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15369535652) (lf 3514795)) (node (node (lf 1318945) (lf 9298185957018279116896) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 8117306070738196004896) (lf 125907840344261) (lf 125907840344261)) (lf 7449927759) (lf 1144016568994218042))) (node (node (node (lf 7158066364012550996100) (lf 100067101294636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 8560081960708442816524) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192781) (lf 8560280138883256778800) (lf 62128917192781) (lf 62128917192781)) (lf 8523849849)) (node (node (lf 11745239183) (lf 112162400469046) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 7969669061156398088212) (lf 1482805) (lf 1482805)) (lf 123709890977997) (lf 3375413)) (node (node (lf 14564139161) (lf 123159932829786) (lf 14564139161) (lf 14564139161)) (node (lf 33539064438813) (lf 7969840199041750106134) (lf 33539064438813) (lf 33539064438813)) (lf 62129454227497) (lf 3285391)) (node (node (lf 55528357437477) (lf 5682236762817187397644) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286983) (lf 7305757417884556427296) (lf 5973286983) (lf 5973286983)) (lf 7584194609) (lf 16107233392))) (node (node (node (lf 1630343) (lf 9371954890327439704108) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 882782498147827724) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 8560145037491505184828) (lf 48934106488855) (lf 48934106488855)) (lf 3547567)) (node (node (lf 10805715087) (lf 9371954895824997842998) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930791) (lf 7010483405318030360596) (lf 34638441930791) (lf 34638441930791)) (lf 1794263) (lf 3522875)) (node (node (lf 15944730714125) (lf 138553766936676) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8560009910810986151962) (lf 1564735) (lf 1564735)) (lf 9150666052579047833768) (lf 3441021)) (node (node (lf 100617059360931) (lf 7231790286609372577804) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107537483) (lf 8117540257918819696672) (lf 6107537483) (lf 6107537483)) (lf 811059) (lf 1144037459715145824))) (node (node (node (lf 1646761) (lf 126455514972206) (lf 1646761) (lf 1646761)) (node (lf 97318524477583) (lf 6493947546356924235790) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564384969) (lf 8117459212916736180292) (lf 14564384969) (lf 14564384969)) (lf 3195157)) (node (node (lf 29139004497941) (lf 8855446063959214129210) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511308765289750364184) (lf 6936804515414115024916) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 6510288929) (lf 3440975)) (node (node (lf 85837127663781805736280076) (lf 9371954907919625748556) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1144019321196298414) (lf 8117396139432208695322) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 7584194661) (lf 117656804573212)) (node (node (lf 7046832169) (lf 6936669403027247153164) (lf 7046832169) (lf 7046832169)) (node (lf 42336231399437) (lf 7010555472807673069606) (lf 42336231399437) (lf 42336231399437)) (lf 1892567) (lf 14362001436)))) (node (node (node (node (lf 1204357) (lf 1080987063388209180) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 7305649320498383061004) (lf 12550774955) (lf 12550774955)) (node (lf 12322920481182758551622) (lf 7010609521500759752752) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8389566557)) (node (node (lf 81000834017446539126980612) (lf 113261777895476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 797232803100295312) (lf 7305757407988951777294) (lf 797232803100295312) (lf 797232803100295312)) (lf 1810525) (lf 3375405)) (node (node (lf 3825410069) (lf 131955220676686) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559963) (lf 720658409120333846) (lf 105016045559963) (lf 105016045559963)) (lf 13208364209366475784230) (lf 3457381)) (node (node (lf 1297089471455625232) (lf 9372081019704308629600) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 8117315077937450762272) (lf 1630279) (lf 1630279)) (lf 7449731119) (lf 14362001415))) (node (node (node (lf 565253) (lf 117659287601196) (lf 565253) (lf 565253)) (node (lf 90673421238057828838834188) (lf 828739302619283468) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107619411) (lf 8117414170323392626744) (lf 6107619411) (lf 6107619411)) (lf 8523817057)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 6493947549655459119124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15101305037) (lf 3424567)) (node (node (lf 10404224881745549475850) (lf 136354072559706) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 68723570810925) (lf 8117423158830949711894) (lf 68723570810925) (lf 68723570810925)) (lf 132506789404901) (lf 3359091)) (node (node (lf 99517413499043) (lf 6936615359831718608908) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 7231979448788838760480) (lf 7047028805) (lf 7047028805)) (lf 7583965233) (lf 16912523388))) (node (node (node (lf 1253511) (lf 8264961095818015064110) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 1044912086343876620) (lf 1433647) (lf 1433647)) (node (lf 1540278906820018198) (lf 972880879511273532) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3227913)) (node (node (lf 11879587985) (lf 117660227125306) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 8560009907512451268628) (lf 34638307581975) (lf 34638307581975)) (lf 2089175) (lf 3309887)) (node (node (lf 51129237069837) (lf 138553901154406) (lf 51129237069837) (lf 51129237069837)) (node (lf 69823216672815) (lf 8117315074638915878938) (lf 69823216672815) (lf 69823216672815)) (lf 892971) (lf 3359103)) (node (node (lf 8486285992611741450374) (lf 8559955859918876213260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 792723699739787300) (lf 13893214411) (lf 13893214411)) (lf 8121131109) (lf 12080021532))) (node (node (node (lf 1812062219) (lf 139649654702126) (lf 1812062219) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 7969687072256372719630) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16711885001) (lf 8560262135479863541828) (lf 16711885001) (lf 16711885001)) (lf 3162391)) (node (node (lf 12147957909) (lf 9372062984415078187066) (lf 12147957909) (lf 12147957909)) (node (lf 136901614297269) (lf 846758099175309332) (lf 136901614297269) (lf 136901614297269)) (lf 15101272225) (lf 3260753)) (node (node (lf 1319067) (lf 9371981930616901648462) (lf 1319067) (lf 1319067)) (node (lf 13624729795) (lf 8117414153830718210074) (lf 13624729795) (lf 13624729795)) (lf 8389501029) (lf 11678031918)) (node (node (lf 12416524455) (lf 8117261023746805940236) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 828753596270444582) (lf 51132727140365) (lf 51132727140365)) (lf 2039929) (lf 15435874332)))) (node (node (node (node (lf 1335431) (lf 1117018059967332380) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 8117315066942334484492) (lf 11745452171) (lf 11745452171)) (node (lf 13893197967) (lf 7305766433879904206896) (lf 13893197967) (lf 13893197967)) (lf 2072796)) (node (node (lf 918828891447050372) (lf 126455917625396) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961228892078224) (lf 7969849201842958352398) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 68725718605901) (lf 3522861)) (node (node (lf 5973155865) (lf 119861129461846) (lf 5973155865) (lf 5973155865)) (node (lf 104466222637210) (lf 747680006884605974) (lf 104466222637210) (lf 104466222637210)) (lf 1908841) (lf 3424615)) (node (node (lf 123156108083344) (lf 9372063007504822370404) (lf 123156108083344) (lf 123156108083344)) (node (lf 127007486173379) (lf 8117360113933724549152) (lf 127007486173379) (lf 127007486173379)) (lf 16175194287) (lf 15033171973))) (node (node (node (lf 1613957) (lf 126455380754476) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 7305757406889440149516) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564237461) (lf 972878680488017976) (lf 14564237461) (lf 14564237461)) (lf 8389533793)) (node (node (lf 5435957263) (lf 138550679928886) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 693635711844433940) (lf 101716973625493) (lf 101716973625493)) (lf 1135030266232520908) (lf 3227961)) (node (node (lf 14698111115) (lf 126458870415456) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021045) (lf 6125039693076896153626) (lf 139100906021045) (lf 139100906021045)) (lf 136905372803301) (lf 3252619)) (node (node (lf 125906229502117) (lf 5682263784414951669772) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 8117423164328507850784) (lf 13490512069) (lf 13490512069)) (lf 132507124957360) (lf 17046741118))) (node (node (node (lf 1253509) (lf 8264979110216524578862) (lf 1253509) (lf 1253509)) (node (lf 25841409253391) (lf 666610815545278478) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761479) (lf 8560280145480326545468) (lf 1761479) (lf 1761479)) (lf 3195149)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (node (lf 12282290327) (lf 8117306064141126238228) (lf 12282290327) (lf 12282290327)) (lf 53332555800657) (lf 3293509)) (node (node (lf 51129505521685) (lf 139654083887216) (lf 51129505521685) (lf 51129505521685)) (node (lf 105015911309487) (lf 7231916395095520575514) (lf 105015911309487) (lf 105015911309487)) (lf 811083) (lf 3473791)) (node (node (lf 2751782949) (lf 6789077436038792790028) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 8117396144929766834212) (lf 13893198019) (lf 13893198019)) (lf 7852564533) (lf 981884780365135900))) (node (node (node (lf 13624254603) (lf 9298086850338686091310) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 7010483402019495477262) (lf 1450033) (lf 1450033)) (node (lf 9150593986187843141784) (lf 1044956066809086032) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3162395)) (node (node (lf 10256777027746147745798) (lf 123158993305676) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1116994424628740264) (lf 7969849205141493235732) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1876069) (lf 3277145)) (node (node (lf 1564833) (lf 9371954913417183887446) (lf 1564833) (lf 1564833)) (node (lf 55530505183301) (lf 972862187813601306) (lf 55530505183301) (lf 55530505183301)) (lf 8389500973) (lf 12214902838)) (node (node (lf 15637749925) (lf 6493974566855176880140) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939107644646129676) (lf 846767994779959334) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 66527500640313) (lf 17046683676)))) (node (node (node (node (lf 1597579) (lf 1144052852273938460) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 7231916387398939181068) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 8560145030894435418160) (lf 53331750412365) (lf 53331750412365)) (lf 8523735103)) (node (node (lf 9961448974183116652550) (lf 139650057355316) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959873587) (lf 8117540248023215046670) (lf 3959873587) (lf 3959873587)) (lf 53332555702301) (lf 3178801)) (node (node (lf 12416393365) (lf 131955757547606) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 7969822184643240591382) (lf 1548349) (lf 1548349)) (lf 62129454243913) (lf 3391851)) (node (node (lf 11476983971) (lf 972878681226281016) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 828750297735561248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114718383) (lf 15301910628))) (node (node (node (lf 581639) (lf 139649520484396) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 7231979437793722482700) (lf 97318390243469) (lf 97318390243469)) (node (lf 14497120404) (lf 7231979464182001549372) (lf 14497120404) (lf 14497120404)) (lf 3195139)) (node (node (lf 3288604689) (lf 9371927874227233570870) (lf 3288604689) (lf 3288604689)) (node (lf 101167217803412) (lf 6125039689778361270292) (lf 101167217803412) (lf 101167217803412)) (lf 15101255887) (lf 3391803)) (node (node (lf 18143888236565) (lf 139653010145376) (lf 18143888236565) (lf 18143888236565)) (node (lf 1135011022429913260) (lf 7010483408616565243930) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 9150666052579048063176) (lf 3219847)) (node (node (lf 8412526040113757855876) (lf 6493920523659648335884) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638012101) (lf 8117450185926272122912) (lf 15638012101) (lf 15638012101)) (lf 958563) (lf 1008923973335646294))) (node (node (node (lf 1384593) (lf 117659421818926) (lf 1384593) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 6936651389728249266190) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769431) (lf 990896377800818750) (lf 66526963769431) (lf 66526963769431)) (lf 3244303)) (node (node (lf 10403111059) (lf 139650460008506) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 7010555462912068419604) (lf 66524279136309) (lf 66524279136309)) (lf 53332555735073) (lf 3440973)) (node (node (lf 33537050976269) (lf 8265123241897275113548) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325179) (lf 6936804518712649908250) (lf 17114325179) (lf 17114325179)) (lf 1958091) (lf 100064618266652)) (node (node (lf 3288670245) (lf 5903651734897633214476) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 8117423166527531106340) (lf 14698504331) (lf 14698504331)) (lf 2039991) (lf 1135007169977434140))) (node (node (node (lf 11476885643) (lf 8486511175887282241582) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 7969714093854136991758) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 12765696388745191309338) (lf 3178785)) (node (node (lf 12282159251) (lf 136353133035596) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 1044916484390387732) (lf 1531963) (lf 1531963)) (lf 107598678076771388835266596) (lf 3473755)) (node (node (lf 1237135) (lf 9371981937213971415130) (lf 1237135) (lf 1237135)) (node (lf 13758931139) (lf 6125057710773940551712) (lf 13758931139) (lf 13758931139)) (lf 8523751535) (lf 12483338298)) (node (node (lf 1400875) (lf 7231844329804901122060) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 7969849215037097885734) (lf 121509793800333) (lf 121509793800333)) (lf 16711884985) (lf 1135019264605519900))))) (node (node (node (node (node (lf 286739) (lf 1008926169741606940) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 6125057699778824273932) (lf 3959808043) (lf 3959808043)) (node (lf 120960037978252) (lf 7969822198936891752496) (lf 120960037978252) (lf 120960037978252)) (lf 1007707)) (node (node (lf 42333143965709) (lf 8264961099116549947444) (lf 42333143965709) (lf 42333143965709)) (node (lf 132503030849681) (lf 8560081961807954444302) (lf 132503030849681) (lf 132503030849681)) (lf 121510733373595) (lf 3195173)) (node (node (lf 3825410071) (lf 123159127523406) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 6125039690877872898070) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1892455) (lf 3375461)) (node (node (lf 53328528777241) (lf 9371981940512506298464) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369576645) (lf 6789149504627947126816) (lf 15369576645) (lf 15369576645)) (lf 7449927727) (lf 13691297868))) (node (node (node (lf 106501) (lf 102266124582956) (lf 106501) (lf 106501)) (node (lf 90671650296583557193433100) (lf 6936804511016068513804) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 101553901283135817486237712) (lf 7010609525898806263864) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8523849841)) (node (node (lf 113811198697611) (lf 113261912113206) (lf 113811198697611) (lf 113811198697611)) (node (lf 29140480991253) (lf 8117243013746342936596) (lf 29140480991253) (lf 29140480991253)) (lf 139103322218715) (lf 3424565)) (node (node (lf 7969822190145161576596) (lf 125358956118106) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860077) (lf 8117414151631694954518) (lf 68723570860077) (lf 68723570860077)) (lf 66528037642313) (lf 3408241)) (node (node (lf 55528894308389) (lf 5903597691702104670220) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028807) (lf 846764696245076000) (lf 7047028807) (lf 7047028807)) (lf 7584161873) (lf 16644087928))) (node (node (node (lf 79791760605869320014184452) (lf 98967723868206) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 846773498580123788) (lf 8560172032700990390284) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 47834326425623) (lf 8117450201319434911804) (lf 47834326425623) (lf 47834326425623)) (lf 3383707)) (node (node (lf 11879456911) (lf 9371972910223507357750) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930775) (lf 720657309608706068) (lf 34638441930775) (lf 34638441930775)) (lf 1794255) (lf 3162431)) (node (node (lf 33537051025429) (lf 139653278580836) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576148527) (lf 6125057707475405668378) (lf 34638576148527) (lf 34638576148527)) (lf 9150666052578913616040) (lf 3473789)) (node (node (lf 127005338427555) (lf 666609716033650700) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107553867) (lf 6494001601647080685604) (lf 6107553867) (lf 6107553867)) (lf 679987) (lf 11543085084))) (node (node (node (lf 7379454317793767374980) (lf 131953073193006) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403384938639) (lf 6789095451536813932558) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711885015) (lf 8560181070686570725444) (lf 16711885015) (lf 16711885015)) (lf 3227925)) (node (node (lf 10182728842672787832836) (lf 9298167921729048674362) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94300641405253634983526424) (lf 7010591491709087449108) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 6510223393) (lf 3457359)) (node (node (lf 85837127663780156267462668) (lf 9372026965513663807564) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4765294659) (lf 7010609509406131847194) (lf 4765294659) (lf 4765294659)) (lf 8389533805) (lf 126452897726492)) (node (node (lf 7046897705) (lf 7010456379322219577356) (lf 7046897705) (lf 7046897705)) (node (lf 51132458688525) (lf 8560081975002093977638) (lf 51132458688525) (lf 51132458688525)) (lf 1892535) (lf 14630469660)))) (node (node (node (node (lf 1335429) (lf 1135030259721961500) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 7969732107153134878732) (lf 11611234443) (lf 11611234443)) (node (lf 12322920481182758551566) (lf 846773492338098224) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8389566525)) (node (node (lf 112711552868493) (lf 117659824472116) (lf 112711552868493) (lf 112711552868493)) (node (lf 1080961229026328744) (lf 846754800640425998) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 53332555817037) (lf 3440941)) (node (node (lf 5972893717) (lf 136353267253326) (lf 5972893717) (lf 5972893717)) (node (lf 103916399583387) (lf 7969714098252183502870) (lf 103916399583387) (lf 103916399583387)) (lf 15638257863) (lf 3539301)) (node (node (lf 10625756950164750401552) (lf 9150621013826612281444) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630151012419) (lf 6936768493214165762080) (lf 56630151012419) (lf 56630151012419)) (lf 16175194343) (lf 14362402902))) (node (node (node (lf 1155205) (lf 119858310889516) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307602444) (lf 7969822179145682452492) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107586627) (lf 855785089639366712) (lf 6107586627) (lf 6107586627)) (lf 8523751521)) (node (node (lf 1140973581) (lf 126456051843126) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 6789095454835348815892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16980386013) (lf 3522871)) (node (node (lf 12550627475) (lf 138553095848026) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 972859988790345750) (lf 68723570810909) (lf 68723570810909)) (lf 136904835916005) (lf 3391859)) (node (node (lf 125905692565667) (lf 7010402336126691033100) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352521) (lf 7305766425083811184672) (lf 5973352521) (lf 5973352521)) (lf 111225344864161882050265136) (lf 16912449543))) (node (node (node (lf 1384583) (lf 9297978763947629002798) (lf 1384583) (lf 1384583)) (node (lf 34637904994343) (lf 8117540246923703418892) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564384967) (lf 990895278289190972) (lf 14564384967) (lf 14564384967)) (lf 3260681)) (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (node (lf 11437260579666835947558) (lf 6125057704176870785044) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 2089167) (lf 3350935)) (node (node (lf 51131384569883) (lf 139653412798566) (lf 51131384569883) (lf 51131384569883)) (node (lf 1432179320012849198) (lf 6789194537325686030362) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 909411) (lf 3383707)) (node (node (lf 8486322021408760414342) (lf 5682272791614206427148) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980291) (lf 8117360116132747804708) (lf 13758980291) (lf 13758980291)) (lf 8121131061) (lf 12214255644))) (node (node (node (lf 9597722763) (lf 7600977388355065577518) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 6051252710184853962766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16711884953) (lf 1044943972181082182) (lf 16711884953) (lf 16711884953)) (lf 3227927)) (node (node (lf 810731505810817156) (lf 113263388508236) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136901614280873) (lf 8117414150532183326740) (lf 136901614280873) (lf 136901614280873)) (lf 123709823844512) (lf 3293521)) (node (node (lf 12819112087) (lf 9298140915524447191126) (lf 12819112087) (lf 12819112087)) (node (lf 111063963566275) (lf 855768596964950042) (lf 111063963566275) (lf 111063963566275)) (lf 7315693645) (lf 1008901983103090734)) (node (node (lf 15637749927) (lf 8559982881516640485388) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 8117396146029278461990) (lf 51132458639373) (lf 51132458639373)) (lf 8121032793) (lf 16107044892)))) (node (node (node (node (lf 1597575) (lf 1117019159478976540) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 6789194529629104635916) (lf 12550758563) (lf 12550758563)) (node (lf 16040714383) (lf 855780691592855600) (lf 16040714383) (lf 16040714383)) (lf 2072764)) (node (node (lf 918828891648401540) (lf 131953475846196) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691421747) (lf 8117423154432903200782) (lf 3691421747) (lf 3691421747)) (lf 51133398229021) (lf 3359023)) (node (node (lf 10268893333) (lf 123159664394326) (lf 10268893333) (lf 10268893333)) (node (lf 855787295844155546) (lf 7010555464011580047382) (lf 855787295844155546) (lf 855787295844155546)) (lf 62129454243941) (lf 3457383)) (node (node (lf 2885984291) (lf 9372063008604333998182) (lf 2885984291) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 8560081971703559094304) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 17114718439) (lf 15033475168))) (node (node (node (lf 122887) (lf 131952938975276) (lf 122887) (lf 122887)) (node (lf 95119232770189) (lf 846753701128798220) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832672917) (lf 990893079265935416) (lf 14832672917) (lf 14832672917)) (lf 8121098337)) (node (node (lf 2214731789) (lf 139650191573046) (lf 2214731789) (lf 2214731789)) (node (lf 103915996881045) (lf 7969687075554907602964) (lf 103915996881045) (lf 103915996881045)) (lf 15101288663) (lf 3277113)) (node (node (lf 14698373275) (lf 131956428636256) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021037) (lf 6493974574551758274586) (lf 139100906021037) (lf 139100906021037)) (lf 132506789388489) (lf 3424633)) (node (node (lf 6641602578041397330052) (lf 5903624713299868942348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270279) (lf 8560145022098342395936) (lf 14564270279) (lf 14564270279)) (lf 132507124957360) (lf 17046683655))) (node (node (node (lf 1384581) (lf 9371783754641110941742) (lf 1384581) (lf 1384581)) (node (lf 34637770743823) (lf 8117234003248553295886) (lf 34637770743823) (lf 34637770743823)) (node (lf 1761431) (lf 8117450202418946539582) (lf 1761431) (lf 1761431)) (lf 3244301)) (node (node (lf 5570224147) (lf 131953878499386) (lf 5570224147) (lf 5570224147)) (node (lf 855785096552431766) (lf 7010510426915794632724) (lf 855785096552431766) (lf 855785096552431766)) (lf 6510321753) (lf 3342661)) (node (node (lf 33537319477261) (lf 138555109113976) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325111) (lf 792718202181648410) (lf 12819325111) (lf 12819325111)) (lf 811051) (lf 3506559)) (node (node (lf 3288670247) (lf 6936651388628737638412) (lf 3288670247) (lf 3288670247)) (node (lf 14698537163) (lf 8560118002699601379364) (lf 14698537163) (lf 14698537163)) (lf 2089209) (lf 1008906378532012060))) (node (node (node (lf 10403045515) (lf 9298140893534214635566) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688749) (lf 7231844330904412749838) (lf 62125695688749) (lf 62125695688749)) (lf 1794139) (lf 3375389)) (node (node (lf 84023517546404981246148614) (lf 125358016593996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1116994424628740248) (lf 8117423157731438084116) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 57731139018789) (lf 3359067)) (node (node (lf 1269911) (lf 8855446081551400173658) (lf 1269911) (lf 1269911)) (node (lf 11953940559313576148996) (lf 990876586591518746) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7315497005) (lf 981884783385329718)) (node (node (lf 12416589993) (lf 6789122472035066576908) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849541) (lf 7969840207837843128358) (lf 121509793849541) (lf 121509793849541)) (lf 13872496542763149099064) (lf 927853678659469340)))) (node (node (node (node (lf 1335443) (lf 6715398563727063498796) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 792710505600253964) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 972874282441506864) (lf 62127843434573) (lf 62127843434573)) (lf 1720444884832075838)) (node (node (lf 9961593089371192508422) (lf 8855446060660679245876) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3691405331) (lf 5903633724897170210836) (lf 3691405331) (lf 3691405331)) (lf 68725987057693) (lf 3244337)) (node (node (lf 14563877013) (lf 136353804124246) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504365) (lf 8117396137233185439766) (lf 33539064504365) (lf 33539064504365)) (lf 62129454243881) (lf 3457387)) (node (node (lf 93469629776035) (lf 990893079735795768) (lf 93469629776035) (lf 93469629776035)) (node (lf 1646665) (lf 7969822190140798730272) (lf 1646665) (lf 1646665)) (lf 16040714415) (lf 15436128358))) (node (node (node (lf 1171591) (lf 8265069181109560524844) (lf 1171591) (lf 1171591)) (node (lf 103915728511117) (lf 855760900383555596) (lf 103915728511117) (lf 103915728511117)) (node (lf 14765555860) (lf 7305766440476973973564) (lf 14765555860) (lf 14765555860)) (lf 3227907)) (node (node (lf 5436088337) (lf 8412724203990356328502) (lf 5436088337) (lf 5436088337)) (node (lf 103366241058964) (lf 6493974571253223391252) (lf 103366241058964) (lf 103366241058964)) (lf 1843415) (lf 3440955)) (node (node (lf 18143888236557) (lf 126459138850916) (lf 18143888236557) (lf 18143888236557)) (node (lf 138551150198964) (lf 720660608143589402) (lf 138551150198964) (lf 138551150198964)) (lf 9150666052579048063144) (lf 3375485)) (node (node (lf 1368103) (lf 6789068428839538032652) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 972865486348484640) (lf 15638143177) (lf 15638143177)) (lf 958547) (lf 1144031962157006934))) (node (node (node (lf 1646737) (lf 119858445107246) (lf 1646737) (lf 1646737)) (node (lf 97318524510375) (lf 7305586271203111387150) (lf 97318524510375) (lf 97318524510375)) (node (lf 66526963769417) (lf 1044939574134571070) (lf 66526963769417) (lf 66526963769417)) (lf 3260687)) (node (node (lf 84672462880915) (lf 9371873833230728282170) (lf 84672462880915) (lf 84672462880915)) (node (lf 66524279136281) (lf 792714903646765076) (lf 66524279136281) (lf 66524279136281)) (lf 6510321697) (lf 3457357)) (node (node (lf 51129237020685) (lf 9298140910026889052236) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819292335) (lf 7010591495007622332442) (lf 12819292335) (lf 12819292335)) (lf 1958059) (lf 1089564)) (node (node (lf 3825541157) (lf 6125012663782550487052) (lf 3825541157) (lf 3825541157)) (node (lf 8043708269824413548682) (lf 972867685371740196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2089191) (lf 12482723868))) (node (node (node (lf 13624369291) (lf 8855446057362144362542) (lf 13624369291) (lf 13624369291)) (node (lf 97318524526761) (lf 8117288046444081840142) (lf 97318524526761) (lf 97318524526761)) (lf 104576584816600607743361050) (lf 3211553)) (node (node (lf 7896026202252887867526) (lf 138552156323916) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638710399003) (lf 5903651740395191353366) (lf 34638710399003) (lf 34638710399003)) (lf 128108474179749) (lf 3490139)) (node (node (lf 1564823) (lf 9372081016405773746266) (lf 1564823) (lf 1564823)) (node (lf 125907840311491) (lf 7305649331493499338784) (lf 125907840311491) (lf 125907840311491)) (lf 7584211023) (lf 12483354682)) (node (node (lf 3154485291) (lf 720652911562194956) (lf 3154485291) (lf 3154485291)) (node (lf 120960038027460) (lf 8117423167627042734118) (lf 120960038027460) (lf 120960038027460)) (lf 136904835801273) (lf 1008919572671741980))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135026961187029020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 6936714439023520940044) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 8117396151526836600880) (lf 1695823) (lf 1695823)) (lf 1007675)) (node (node (lf 42334217805837) (lf 9150404814656219037748) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030833321) (lf 6936804512115580141582) (lf 132503030833321) (lf 132503030833321)) (lf 14698504347) (lf 3227943)) (node (node (lf 5972893719) (lf 125358150811726) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 6789122477532624715798) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 13208364209916567371846) (lf 3391845)) (node (node (lf 53328528777233) (lf 9298240000213807661152) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369609413) (lf 7010510433512864399392) (lf 15369609413) (lf 15369609413)) (lf 8523735119) (lf 13825531982))) (node (node (node (lf 172037) (lf 112161729380396) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651620) (lf 7010591487311040937996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901350691461298454544) (lf 846777890384609336) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8523849825)) (node (node (lf 13892968591) (lf 117659958689846) (lf 13892968591) (lf 13892968591)) (node (lf 31339638464533) (lf 5903651739295679725588) (lf 31339638464533) (lf 31339638464533)) (lf 14832853197) (lf 3473717)) (node (node (lf 1269787) (lf 126458467762266) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 855766397941694486) (lf 68723570860061) (lf 68723570860061)) (lf 66528037642281) (lf 3457393)) (node (node (lf 55528894341157) (lf 6493893502061884063756) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 7969840204539308245024) (lf 5436416069) (lf 5436416069)) (lf 7584161841) (lf 16643981319))) (node (node (node (lf 1106053) (lf 100067235512366) (lf 1106053) (lf 1106053)) (node (lf 846771849111306380) (lf 972854491232206860) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1540279456911474758) (lf 891816085681651772) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 3178761)) (node (node (lf 10805715085) (lf 112162668904506) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 7969714097152671875092) (lf 31339772698647) (lf 31339772698647)) (lf 2089179) (lf 3244351)) (node (node (lf 51129237069845) (lf 131956831289446) (lf 51129237069845) (lf 51129237069845)) (node (lf 69823216705591) (lf 8117306067439661121562) (lf 69823216705591) (lf 69823216705591)) (lf 909421) (lf 3506557)) (node (node (lf 127005875364007) (lf 7969660049559096819724) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107521091) (lf 6936723459416915230756) (lf 6107521091) (lf 6107521091)) (lf 13651140117477859147826) (lf 1116987273641295900))) (node (node (node (lf 1006739467) (lf 136351119769646) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 7010456380421731205134) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16711950553) (lf 972885277557784644) (lf 16711950553) (lf 16711950553)) (lf 3277077)) (node (node (lf 10182836929063844724740) (lf 9371954898024021098554) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308765289616048152) (lf 828743700665794580) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 15101305049) (lf 3211601)) (node (node (lf 85837127663781805736230924) (lf 8265123242996786741326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13356277955) (lf 846761397710192666) (lf 13356277955) (lf 13356277955)) (lf 7584194637) (lf 139647037456412)) (node (node (lf 11342766245) (lf 693631313797922828) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 6936804525309719674918) (lf 51132727140421) (lf 51132727140421)) (lf 1761463) (lf 15033171996)))) (node (node (node (node (lf 1138823) (lf 1144037459110920220) (lf 1138823) (lf 1138823)) (node (lf 11745452195) (lf 7010510422517748121612) (lf 11745452195) (lf 11745452195)) (node (lf 12322920480632667160590) (lf 7969840213335401267248) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8389369917)) (node (node (lf 774698310208405636) (lf 119858847760436) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080961229026328720) (lf 7969840194643703595022) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 68725987057755) (lf 3457325)) (node (node (lf 3825475609) (lf 138552290541646) (lf 3825475609) (lf 3825475609)) (node (lf 105015911211163) (lf 8117288050842128351254) (lf 105015911211163) (lf 105015911211163)) (lf 15503777959) (lf 3359079)) (node (node (lf 15100813465) (lf 9371981942711529554020) (lf 15100813465) (lf 15100813465)) (node (lf 56630687948871) (lf 7010555469509138186272) (lf 56630687948871) (lf 56630687948871)) (lf 17114734831) (lf 14630821978))) (node (node (node (lf 1220741) (lf 123156845821996) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 8117396131735627300876) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832836805) (lf 7969849224932702535736) (lf 14832836805) (lf 14832836805)) (lf 8389599345)) (node (node (lf 2214731791) (lf 131953610063926) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447589) (lf 6936669407425293664276) (lf 103916265447589) (lf 103916265447589)) (lf 139103322218701) (lf 3178809)) (node (node (lf 14698111123) (lf 139652607492186) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 990874387568263190) (lf 68723570745373) (lf 68723570745373)) (lf 136905372803303) (lf 3424627)) (node (node (lf 125906229436579) (lf 639588118269378572) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 855771895499833376) (lf 7047094345) (lf 7047094345)) (lf 132507192074417) (lf 16912539772))) (node (node (node (lf 1646727) (lf 9371765740242601426990) (lf 1646727) (lf 1646727)) (node (lf 26941189316623) (lf 5903624714399380570126) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777879) (lf 1044938474622943292) (lf 1777879) (lf 1777879)) (lf 3293449)) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (node (lf 11437233557518980268054) (lf 6936714443421567451156) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1144037465285902542) (lf 3547567)) (node (node (lf 18143888187405) (lf 136355548954736) (lf 18143888187405) (lf 18143888187405)) (node (lf 1432213954964701230) (lf 6936768489915630878746) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 909387) (lf 3408255)) (node (node (lf 8486322024707362447494) (lf 5903633720499123699724) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14698520779) (lf 8560081973902582349860) (lf 14698520779) (lf 14698520779)) (lf 8389566565) (lf 927841584031383580))) (node (node (node (lf 10403029131) (lf 8265060175009817395246) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 6493974567954688507918) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136904298930377) (lf 990910671452045392) (lf 136904298930377) (lf 136904298930377)) (lf 3277079)) (node (node (lf 1237015) (lf 117661435084876) (lf 1237015) (lf 1237015)) (node (lf 136901614280857) (lf 7231979442191768993812) (lf 136901614280857) (lf 136901614280857)) (lf 827491) (lf 3424599)) (node (node (lf 1319063) (lf 8855446079352376918102) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 7969849208440028119066) (lf 1613893) (lf 1613893)) (lf 7315693613) (lf 12080685108)) (node (node (lf 11879653541) (lf 6051252709085342334988) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947140) (lf 8560118003799113007142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8121032761) (lf 16643981340)))) (node (node (node (node (lf 1204363) (lf 1135033558256893980) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 6936768482219049484300) (lf 12550758539) (lf 12550758539)) (node (lf 1071970524325265550) (lf 7969849220534656024624) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980345020)) (node (node (lf 1171471) (lf 136351522422836) (lf 1171471) (lf 1171471)) (node (lf 3959857203) (lf 972855590743834638) (lf 3959857203) (lf 3959857203)) (lf 68725718605853) (lf 3457327)) (node (node (lf 14563877015) (lf 125358687682646) (lf 14563877015) (lf 14563877015)) (node (lf 103366643761306) (lf 8117360108436166410262) (lf 103366643761306) (lf 103366643761306)) (lf 66527500755045) (lf 3309929)) (node (node (lf 11208532131) (lf 846773493613166640) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 6936804522011184791584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911055) (lf 15033171975))) (node (node (node (lf 188423) (lf 136350985551916) (lf 188423) (lf 188423)) (node (lf 103915460059277) (lf 7969840193544191967244) (lf 103915460059277) (lf 103915460059277)) (node (lf 14765719748) (lf 1044936275599687736) (lf 14765719748) (lf 14765719748)) (lf 1729450434685173856)) (node (node (lf 3288473613) (lf 9298077847537477845046) (lf 3288473613) (lf 3288473613)) (node (lf 103366442524836) (lf 8117261028144852451348) (lf 103366442524836) (lf 103366442524836)) (lf 15101288655) (lf 3309881)) (node (node (lf 120409073868947) (lf 136354475212896) (lf 120409073868947) (lf 120409073868947)) (node (lf 139100905971885) (lf 6789122479731647971354) (lf 139100905971885) (lf 139100905971885)) (lf 136905372803273) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 6051198665889813790732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012103) (lf 882793493264105504) (lf 15638012103) (lf 15638012103)) (lf 16175186096) (lf 17046757502))) (node (node (node (lf 1646725) (lf 112161863598126) (lf 1646725) (lf 1646725)) (node (lf 34637770711055) (lf 5682272792713718054926) (lf 34637770711055) (lf 34637770711055)) (node (lf 1777753) (lf 8117459209618201296958) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 10134659219) (lf 136351925076026) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 747678907372978196) (lf 1515577) (lf 1515577)) (lf 53332555800609) (lf 3375437)) (node (node (lf 51129505521677) (lf 139654620758136) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325103) (lf 8117360110635189665818) (lf 12819325103) (lf 12819325103)) (lf 614443) (lf 3539327)) (node (node (lf 3825541159) (lf 7010438364923710062604) (lf 3825541159) (lf 3825541159)) (node (lf 13893197963) (lf 7010609514903689986084) (lf 13893197963) (lf 13893197963)) (lf 2040039) (lf 1035927976698888220))) (node (node (node (lf 11476787339) (lf 9371927869829187059758) (lf 11476787339) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 7305631307199385174030) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12765696388745191374922) (lf 3490077)) (node (node (lf 10256777044238889312262) (lf 126457528238156) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1116994424628641944) (lf 972858889278717972) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 107598678076773038304280644) (lf 3391835)) (node (node (lf 1269903) (lf 9298167939321234718810) (lf 1269903) (lf 1269903)) (node (lf 11953940561512800755716) (lf 1044919782925271066) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1957999) (lf 1008906381149601846)) (node (node (lf 15637815465) (lf 6936696424625011425292) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 8117414160427787976742) (lf 112713566560397) (lf 112713566560397)) (lf 16712016089) (lf 981896874993221660)))) (node (node (node (node (lf 1597587) (lf 95669054717996) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 7969786150348663422988) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523155985) (lf 990888681219424304) (lf 44535523155985) (lf 44535523155985)) (lf 2089199)) (node (node (lf 81605370723237347941498886) (lf 102266795671606) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959840803) (lf 6789077440436839301140) (lf 3959840803) (lf 3959840803)) (lf 68725718491165) (lf 3260721)) (node (node (lf 12416458905) (lf 138552827412566) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504349) (lf 7010609507207108591638) (lf 33539064504349) (lf 33539064504349)) (lf 66528037642341) (lf 3506539)) (node (node (lf 1351717) (lf 5460875833932270125068) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 8117396142730743578656) (lf 4899528773) (lf 4899528773)) (lf 1974385) (lf 15436144742))) (node (node (node (lf 1237127) (lf 8486511174787770613804) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 7969849200743446724620) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960776175764) (lf 7969849227131725791292) (lf 120960776175764) (lf 120960776175764)) (lf 3416479)) (node (node (lf 5436219409) (lf 8855446061760190873654) (lf 5436219409) (lf 5436219409)) (node (lf 846777897163456660) (lf 6789122476433113088020) (lf 846777897163456660) (lf 846777897163456660)) (lf 1843407) (lf 3473723)) (node (node (lf 33537319477275) (lf 131956697071716) (lf 33537319477275) (lf 33537319477275)) (node (lf 138551150198956) (lf 7969714100451206758426) (lf 138551150198956) (lf 138551150198956)) (lf 8855486620552901755048) (lf 3391869)) (node (node (lf 56628540203047) (lf 6936642381429482881036) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 990879885126402080) (lf 1663051) (lf 1663051)) (lf 958515) (lf 1144034161180262490))) (node (node (node (lf 1384601) (lf 123156980039726) (lf 1384601) (lf 1384601)) (node (lf 97318524510351) (lf 8117243010447808053262) (lf 97318524510351) (lf 97318524510351)) (node (lf 12691792317210438467608) (lf 8117540274411494113342) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3293455)) (node (node (lf 1220629) (lf 9371909862027747311674) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 8117360107336654782484) (lf 66524279119913) (lf 66524279119913)) (lf 6510288977) (lf 3359055)) (node (node (lf 51131384569877) (lf 8855446073854818779212) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114325175) (lf 7231952423892539605018) (lf 17114325175) (lf 17114325175)) (lf 1663147) (lf 1105948)) (node (node (lf 7046766629) (lf 6493947545257412608012) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 1044925280483409956) (lf 1679437) (lf 1679437)) (lf 2089175) (lf 13690830876))) (node (node (node (lf 7453250302387237781643) (lf 9298167915131978907694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524526737) (lf 7305658328797149446158) (lf 97318524526737) (lf 97318524526737)) (lf 12765696388194831515674) (lf 3244321)) (node (node (lf 1253401) (lf 139651667968076) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 6125012669280108625942) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15571132612) (lf 3539291)) (node (node (lf 1564815) (lf 8486529217773582450784) (lf 1564815) (lf 1564815)) (node (lf 15369543875) (lf 738678305187987488) (lf 15369543875) (lf 15369543875)) (lf 7584210991) (lf 918836587625283642)) (node (node (lf 3020251171) (lf 7969714092754625363980) (lf 3020251171) (lf 3020251171)) (node (lf 112713499443340) (lf 990883183661285414) (lf 112713499443340) (lf 112713499443340)) (lf 136904768684216) (lf 1080977167783411740))))))
set_option maxRecDepth 524288 in
private def p22465 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ac276467394c226940a18a4e86771644689412b89e216140df850880ab00bc0198672801b1eac30080331a7200bc0068d4100aa1e6c3b787690ad6173c69d877302561dec10083250baa1ecc66886b90e9a1cf4308848b087904ae0198d390f36173c2b58601042204ac18d875d1a96184439e874d0dea0d5c18c8127026a1e3c61d85d90f1101560068d410b261eac30080331a7200bc0168031054617443cd87690ad60cac0d3805506761dec5678a07052e0804502874d0d720c140a1875c940b13bc382868b09f2089c289869984e616ca02ac2a3001a35043d58769065600cc69c879b034e084434c877300a601541788a05068200c45e8831517ae0b140ba8b10940b0d5c0064699842235046a1468f8e521a3a339c467087d00363d5800d157618040198d390f361dac3b7856b0b9e162469d812b0ee60c6c1a58698831b16442d9412b805e00c415e4047966a2af40a189f2801b1eac0198d3900a600bc023800d0062015415185db03920bc42eb8abb0ce604ac3b587730f3a0d2c0df8173031919ce30c8053054601541788047001a0724017803106c61dac3bd87730f3a0d240df818c8257014c151805505e2011c00681c9005e00c43cd876b0ee61e741a581bf025606365f48ad5054e2f22095c7730ed61e740df856b05f6011c02a800d03921744028802f005a00c4599828b0ed20cac0d38bc5159a2dec5028bc70c4e02ec084814f061606345a2867b00d20344339812a96670d2c2c48601005a00c4105824706361a6238dc2050e352aee2ea87b293e32ccc4f881431575354e11885609aa314bc6a7c58d0b6135362c885b6988716342d94c3b885611e2577caef18851b9639486e495df13d461d4a3b95de2eac0a78a3a8d331d7434c8d4b805a00cc245849f080a1e126a4cd4713ee050c59c4d478276053c4f14d458c0e08141a282fe8e170aac38587290d4d350e1a983410621350601680310502081c121468d8e121cdc3464d3f8aba16da69ec6970d7d34ee01780311a751a563a686949a770bac15d47138e261cdc3714d398a6613fa69bc6270f2934d6394870a9a67119c21d4d31857234be11c82ba9a5b1604283464b8e66192c0224d2b884e344668880448de31bc4335c7390cd511c623880649a531c5437d4d17823e345a693c36f091610da396c7410e5a171a331c73b0cc53496359869c9a4725641a488689a4334744ac46ab8e6e1aaa68fc5d30e5f1cdc39785c68caf1ce432b4d1d91b20d1c4594d1b8e2a1afa373c6e70ca71cec3294d198242345e06580649a2b14cc2d84d138a6e16c2379c9450c4e24c234cc6110d321872354c6bb0d511936022864d0de5344632587330dd1343e09180648dfb10ac23c86fd0e061b043aa83030aa21872646c5891919343611e833e9a170a04684c59304d9341e181847f1a0b1b0c36786fe8ddf1cdc3774c8b8c0e04a424a8c8a9a071b3c36147158e521c52668c607068e3342680cc930e7933fe03182928dbf1d3436f4cd789e2335a67ec38f0a0d323e24d8575010e323a67dc14102a62ac267ccaf502a22eca67bc3bb00c933d61e784a709113396672831699e710ac23b46738e7219ca678c64d008933962af84888d671ccc35946b78e021ada224c42b08911cfe2c985b68e3b1c742ac43d587aa339231fc63f0e7d33be108856099db0e1c1fe4ceb8e9a1bd2674c5910b61339e1aa8312851f07dc145428d851e016c1464ce58b2215821e9c3d707a6008a285c4f10a15338e1e58cae8e330fc466486d70b82191632287190ab1190632086fc99c31d0437b413780fa04dc1ec802299bf0f441e680229923324437b4cdd99b61d4236ec7290db933062b4841d0782021c1f8474b814e08441ab826c8d3333043a546438c861a6266dc7370e253366102825885eb0bd42ac4cd7871e142a65fc61d197e096266ac5590df61ca438e4cd386aa0c42646c605040a0d240948c8d0c39334614d82fe999f081414d8306999b12a43094ccb895a184a664c47707e2331e37a874d0dad331609182f899871bd4660c74d0e791a5e3948696997f1a5c39487528b3307242cc81cc997b01040e4859919351936391864c837300c40f38197037132ee0658192997301040f482610391023e016823d011d19f6331873b0cf932de2c9808f00e6084c2b04cb5832e06da659c04306d60f2c1ca4cb1882231dc1cb836707f931de1d983fc8823104463b4caf84161582656c59719570f2c2b04c9f8082327a654c0d901d9329e0f082e0994b036408d80ec9947081c650c3cf0ac1327e0e68021072d2f062d385ab17813276016808e8d0b1cec3424c9b83ce01040cb81cc942b031c0658a149933098464bc04103d2073a2a4c6010d721b0432286410e7a1bf423c847b0b7a152430846758c0e0f0c09486750c8a1ae437a8c8b860a171423e46758cea1b5c6458162992b31f42ab83f2825f04bc099802299271d3435c4c918c7e1d3a647c41b07820fc263ec57518f9323663f830289f713bc2e9856f09f5322e27283f09913067c1398226990f0f3c2444c8586fa008a641c1b319030e1c2814c7f8e9e1aee3a086ba98fb021c115471b852e0bfa27dc1a709f50bd63a0871a85e70bd402f82f298f70a6c1824c798e9a1d2a63bc36b073531d61e0838f081514f602c805f052514ee29d80630a79) (q (ReplayFast.packedGroup 6 0x38b60f581cc9c57065c0da4e29819232726e7c42b1b9d389e10a83109c4b140c0f984fe90db108c210886c9c4704745a24e2181920ffa70fc0cb1575387629584fe9c3705e418b4e1988760fec21c4cd19916124c6684cfd89e233f270bc5a508150486090805d15750c5603783149c2b0dbc27b4e1383de0a2a708c52b1a9d383e322868a9c1b0a543284e0b87760e22704c6e50815381e0cf85029c0b080417f4e03870e34e2700c197039137fe1e783d9071110fe15a843e9bfb06cc1204dfb826a33d26fcc539001a01922cbc397072a32cc2cb4df7879616746ca4df58ab60ffa1fcc3f90ac137ce1328d949be319ac0784def804a02e431e44518a1a11441cb4ded8abe10026f5c0d1027603926f4c5431bcf017c2394de580b211ca6ddc05f1b75378e07880050381378608f81929bbf156c2004121824211ca6eec0c715750a4603182909bb7157c1204dd983ba00a401b810519e12ed62eb8472889b11345d883ad175d2eb62f889368cb301bc048444d889a2ebc1d38bab07422eb450383af0a1a2ed2329c6530cb1375e311862b127111365d783a10899375631889589ba72434482862b122111362268bac9ba3124c24b87f899ef00cc67b4dcf88b6111a6e6c0b1015e2e426e5c11b05620be26e4c06b01391c0605e80b314dd1bb638086ec9b8f046c15e4dc58c921c042944a078766281a6e1c32d0f89370631389509b7f082c18a4dbd818e02522cbc5970ac11cd62c4861c8dbf106c64787350dbe1b5a6dbc3591b6d36ee02c82909b730d4c6dbc211063136d61e183f29b6713bc56a4db1866a1852373c6e7011536be17582b89b5b157418c4dab866622526d4c3330c291d362c4874c9b4f021c1f94da5834e174c27c4da3852a1cba6d0c557060d367e277872e9b3b0c8438d4d9b8a960c126ccc2070489365e103826c9b2b081c2b04d93834e0aaa6c8c1b30579363e0f082e69b1b0f142c5840e9b1718c44a74d8987a615826c3c69d0d660b9a6b8c327025235c26c2c55308ed35f62e885731af9360e09486fc9aab17446aa4d81852a17446bd4cd18ae233426bfc1b30a0135f619586109af713c43974ad58b162b526bcc6510e7935de325865a9aeb341423d4d7385360c026b8c549060135be0f581ce9adb144c2804d6b823e0bda6b4c37b086d359e10083029acb16742b04d119a2210926b1c20b062135860388c9c9abf06ac1204d5d8a5a32da6adc64108f133b61e78cec86cf0d9c1ca44af895e184a6acc1ed0391355e18d86149aab0cb43084383870613fa6a5c21104e1171e32085c69a8f07d41784d4384da09bc10781cc9a77111c696c6ef0df1345e35086489a1708441884d0799a211ea679c4ab09d933466618610999f19ac31e4cc9870e118421b4cbf88ce17fa65ec48d07861c8265bc38709fd32d620d8734996333546454ca98dca1bea652c4b10c25322e2158493078611da63dc1f70a7d31d61e2847698771924350827a97d315ac3084bd1840a0c1a371c6e30dde111a56ac1fd0e39281e1b383968e33181438c4675892a19d23acc6071a0d1d363018cbe8e831814664473b8786322a37ec6070df91ce60168cb68e6f010c65847358b0631d2399c60315a91cc60a98a068e5705446a3471b8c0e1c6a394c4f11a591c9e0fa8d168e47180c61d47218c0a33ca387c345199d0c0e303830289ef13bc27b450789e2141a0d4c02903510dd60158374811700940454089804a022207ac03701e903ce01b80f281ef00dc07b40f1806e03c2073c02701cd026e01a809a813f00d404f409d806a0272050c0350141070601c81c086ef00ac1bb40e5804e0392383c60718f5142627885088db31d0436c47038e821c1a328c74d0ca11bae3a6870e8da31c8c36846898e461a2234fc7230d3d1976391865c8d9f1c8c37540078e66001a343c7330d0d19b6399866c8ccb1ccc33246ad8d9e1ab2349c6cf0d2519e636786788cef1c0c33b471d8e521c7238fc7290e4d1c2639b87348d4b1cdc35246d58e6e1c22366c6cd0da91c5e36687588e031c0438b46cb8e021b2a350c7010d4118ee39d863a8c731ce431c46c58e721b122e3c7310b8d194639585c68ab31c842ac464f8e3e1562022c6510089192632780448c8f1924022463d8c8e0112003c63d000d18ee31d80068d871b0c36787570c391bde3a787410dee11fa17fc60705fd0c1e30383068603181c18043058c0e0c12308c6010c211876301861c88f7181423d447f8c0a11fa23bc60508ed11e6302847888fb181423e44f989de13e25e4c2071a152f1e0f38cbc8b3301042cc408f8192023a3a5c59d0e9510460218410978b079c65a4b7b805e32925a2c02f1951072602081c8839701040e541cd808207320e8c04103a10e5e02183968737010c1cd439580860e521ccc0430731073e02081ce836f00c40db4093805a024a048c02d012103b601780ec815300f405440fd807e03f204ac02d012906d601881b4837700c40dd438980660e224bec60112f918e631c800680f301e42b04afd92a221a413a8838939f273c54e814315f92cce5998ba509be2e9a599c4e509c6312a588c56f034e089a4bec6050c0625f256ac5850c392b3e1448d4c959b290457a814f17652aee090819288e311bc2384a078276053c4f54a0592960e3c48f46f593f22b0c0ae8bb28d73) (ReplayFast.packedGroup 6 0x28945cb813d16b53d6e103826a9eb319a41354f57845e1582439c58710e53d5638a812a8d3b1a7413b4f53958605645744115822a03f27a8c32903fa09d47714f4f926238444994f4d84160a2a7a5c2730b6d3d2614085b69e8f375c49d4d0185fe34043084f118b1a3c427a2c57b0b0e25a27a1c03f007a06026ccc3231b313d060df86bd0d560b3279fc7510c39028e02d80a31a8536163a1873d0e5e33ac6c24f3d8d860c1a79dc1bf025617bc1664edb84ce07b46a142238c0e08041e08eda843b0874111871c9dcb3a0409c4b11864608042b48ee48d1b1a345884f398672185279bc62912753c361aa8f0c9e6b1cbc37c84769e67157c1364f31812e09c2797c3270fcd3bce1e28ef29e5b107c61d4f2b8aba0912794c37d06d9330e6618d7c9e4f081418245638ac61c72729c1e91ca53c960498eab00e61222791cec10b6d3c8605382669e3f144c2d84eb9840e0a0475c4f1d826a3ac2285c1bf0a153bf677e8ee683cf079c0e54f198b123c62651c593194532466488c749e37341423f4f198b0e21c2677c59319dd3c5e2c98d949e2b07a41454eeb89e20f14775429180ba0a423acc1290eb13c4e18685609e2314ac2da4f0f87960ffa6b6c19f1ad93c3619a8d629e17333c0794f0982b6276a783cecf1bc13c167718f038d261bfa1acc3591a153c0601980310a053bfe2da8c899912140277ece41082d3bee72d80929dcb3b941824ef9875e192a77bc14314013bd61e0871c9de7162c38e46898abe090a0e0c1c10d1219ba778c1970395379620e8de49ddf15bc27b4eed810e28e2775c5830c893a961048ea49dd3083c0e2819c9dcf0f2c2004ee58b861c72771c0870aea08a2770c05f00b20a2a76fcadb16a2050c50c4edd95da28e40a78ba89db715d438e4ed983ea0a2a76bc15b02ba2ea21b4c36907b93b561058331062d3b4e1988d629da30f1423f4ecf80b6016417b43f787ee1582766cb63173e04f45174ecb878611f2764ce5b01213b1e727806f048d3b0606480949d7f07d417b4c8596ba051c5724acd9d7e3b040a98acc971b13fc6428500969f2d3c5c64ec586ae342a761cb35029227ca5a7ca17027a2d3a296c52d0a012b36760814716691bd656686f502a6055c4e04ec19556050455e4ebf97262b7c09d8b569d7b335423e4ebb80ba33fa75cc2450cd2365a75bc271018a0a4a642c1af190938962818e2503693ad61aa83189d670a043a54eb184220d5c18c4eaf8786156438e8d030df61cea756c64108f53aae03780929abf08246af4ea9841e070c0ce4ea78ad6173c27c4ea583560672751cea1033e13e428985b49d43082c1204e9f8ada13bc0d381fd065219143458c7c9d3b145c0954d078786124c6834e0f84ea07f470782289d3700641048e4e862b024c03883149c0b0a5c18e8e049bf314dc6fc471987861c62172c10505c91d061e187409caf040c72b4de9877a37a2676c4ab19d935c624b8d709b330a6c6cc40f5820e03d2729c0c51ca537063168dc09ba3123c6e84dc38656370a72cc3330c2d38f6074843a87130eec1c44cfd8b0633f2228c3bd08a137360598dcc8e0302fc380470f8c0e1c3a34dc0b104f238f434d4e4180da3962700c1e71c0101de062807687670304720436787660d9a5e3c197178d2f160188bc49d33167405382709b3308041a382fe8a6b0a046cc43838a6a0e0a74bc12908f53a5619b86149d2734141824e9199221872687c1f51a1d03d622180d301e93a3e00e80fc9d1b018c02e828b0b260a4a745c0c5015201dc03c4e898426099403c4e878b3a105a742c0c91ce93a0e2ae82409d0301f403d85609cff00840db4cab8b2232aa73ec5710786124c1f746a985360b4435482fe9cf7155c2a886e50e2a102c2d285069bcb0f041f74d799aaa0a546bc426f80ba3792133c26f0aba099a73cc1ad033939de18f83009ceb01bc64e4cf783ee33dc1fe4e7382d61222172c2e51be337c4357408980ce0222738c05f00b6064a044c0ad011139be1da80649aef35dc6e44e6d858a1f32735c2a705cd39a600e81c91ccf17940e54e6582460bda1dbc3b7072d398e0638c9c9cc31adc338409d80ce02b404e4e5f8a6616ca1cac3b5072919a603680c10121033e06781010cd2039a005c00b00220192004c009001e019272ec1f90a8137ae0848dea96f70ac45bd4e5b80e201cc2b0438989fa0e22715c1e71c55039601380e49cb3030464e46e7805a031c0324425874e02cc1f480670dce1092333c3370c2d08b60eb8666844b08942a5822c8c93192435b82e09caf077416282e09cab0e641cd805d003602a212fc465087501de03b825f0151394e13181cb003202a2728c06b01351cae39589b3027e26fa727c241048e03240484e4d919e392e1a388aa8ccf0b0c17041a98a3224f2002c00503510396678866701c917ce67885f30d6a0b9a724c12911ad391e08c81929c8b05c41384dc785e6371c17b4e43801e01240484e4180da02a2378c06100c60be222fc0f30de2117a71fc5151291204628c851f102138ee08a8e3a9c7b195c04d4e3b81ae03b271cc6d10cdd38de21584789c6b0a242db4819871210ea40ac1f90b65204e40988190a2a2052022c0450d9a0dda68bcd1704ed38ce14085b28533038414c82ac9c631bfc68183009c5f0f1423d464d8c9a117a0dcc4ff0371))) (q (ReplayFast.packedGroup 6 0x144c11285070a120e340ea837504f21a8436941d3885631d20d2c1a50b9217ac2f788db03a6353a123c1fd1d3a04ac4a285131dfd074e41d832f0ae6180416081d30aba15dc2c885930b1a2444435894d03fa13c40df8247053216e4289812b0e220bd41e2892f096a17a214cc08103fa09cc742822906321a2c1a1869504b1091e6ef8247094618444978eeb0e79074e41d832f0ae616c42db851303a60a1439c82470c221d1469a84ab080a0dbc1c3829883a707dc289883b065e15cc300886b0516032412386110e8a34d438a81d30256157c4a68e210a560dbc14cceef1289091e245849708020f3c49741d38a261c54095894d195a14ac2b08911128a0efc6d941a5810617bc46d81959da605e476a408580c2064a041cd4f0e9217bc46d8609048e0d0444d832d052a3e0416085eb05e617240d288ff0ae218443a287430dba1a9415682ab01c6194449783c3032a2484041808507e2107c25d8910832b172466840839f0217bc46d85c9058217ac179889b048e18241a081a511fe0cb42b886110e8a1b743a18709052a1a9415682ab01c61944497899905321aac26887b50f62248423080830c9a074c22f82ce81073e042f788db0b920b042f582f31136091c3048341034a23fc19685710c221d1436e87430e120a5435282ad0556038c328892f13320a6410d859f0c021ed43d885f51336144c0ef8d7919d2191c61d842d12223014140823d10d628b47798083032a18ea4ccc5c9133217d41d783ab1cf926661d483ad1cf91946105859f0f6a1ec425084b71222194411e8a2f028604d45b146518782067c10d8c070486076c04083f307e20e9c79641a59ef6134419682950c021ed43d884ab133a30d432882ad0556038c0cf8c81128a15ac0d28d79085624842308c39075a193405c80bf145e08f460346518956180435186a50ca21d0c2158d55124215ac6648944848f226c19682951f020b042f582f30b9217bc46d8d4f0e9233b4615883b048e12ac47f424784160cb461589990c021edc3d983df0ae218443a287430d4a0aac0cf84a11d42393c1238e9b125e0a04143801700da396c2cc886b1b122a1c5f382531de624426a7c631127533b62b9832d052a1d246be8c2b0e8a1d0c36e86a50556067c0d384ab0942251447f892f0a06021c1b78db48e93125c7bd45ef8bd60b0417d829b06021fcc7c189590b920c9c7c2893b0c5e254c2f782f31f02226c19e8d4f107638543a48513092e127c385892f11fe33b44a24d4f8fe60c9c7ac85931f2a353a7acc2fb05820d8c43583451849353e3f98327053630ac25584a111fe24bc2b881290c222d6c3a1873d0d4a324c1558707033e07ec76345ef86023e0c4ac862f12a63e1449d85c90bde144c70a8d7f128a145c6a7894c9c2b1fcc41d87490916125c24f892f11fe33d41e784011d0a16e23a4c2010ae60c9c70a45ef86023e0c4ac8f8512761fcc19385c90bde20ec2b982010e9223fc24f8e158c221cf47ac8f908e9315cc19384ab1f121afc6818d350e92184424b892f19da0f3c4a28e1507f917be1808f8312b218bc4a987f3064e17247a4886b068a35142f78d03129a1d242c68f950c2215ac2b88f929f2b122c24b849f125e23fc65085b7046637b27c9c945190623fa7c2c3011baa3e0e18087f305361824665893b1efe32947c188ff199a24bc0948f850102021c41d8e951f02226c2e68f930df21bfc3528d0305563514383819f10d607ec14082429f270c0465288ff0fe6332c49d8ccd125e0f0c094849b08f53e161e1812909363e1436b8ceb08f53e161e18129093611ec37f86791a06058c38384e50a963e127c8cc930e0d3e3e0948f8d892238ba7c5c3c3078224bc25b89109b6b12546da443f99020e1c21f4f8984020c8c3838f5982523dea788c593040e0a047ac824499133c442958c889f0f0f0c38e4eeb8c0a3baa76bc14f1dad36962b78da49af317446bc4f85878612341f8470b8ade36940d3870a996f14ac65b4f558c5e254a6b6c6a50e120aac6b685f48bdf35147a086bf0bde3d527a0c29b1e8235127c1c31f0646226c4ac8e9510753e0616d889a9eff18d44a94f7d8df21bfc3978d030aaa0c127bdc4b9125d3de668183049a8b0a6c6a24f7785020d8a6d0c6bb19c23682722c1731c8938ce2c98e329eeb164c2d94f738b22105a6c4c5911b11117e083845e9ee300e401b82d09ec310dc21c83811ec139de0948e769b43368423f4ef58ae23bd27b7c4ef0ada181c2c482050e393db630382010ad21c727b2cf6502c205644fc4f659766055452043018602188c7b6892d0c5624e41a38f691ede340c7b58757123e12ec7b24f6f8602188c7b68f690fe218a44a88d990e1e20e44348f498b263d227b6c623060218ac25c89389ecf0ee421e4c9199223d727b0c0eb00c90c0618086149ae716746cb4269840e164c140826886030c046eb862306020c6c1a38f67096e35cc7b38623060212dc49683470fe204a47b08f6b9a061d5c3608641085618742a7847e9ecf188c180831b068e12e47b38d739ae63da649681290fe13d9e3118d030eae3d967ae890e9aeb164c13545198a3233f2180c62b06360d1c14d8ccd1996248c65288f30c260f0c24587e7025235d41804f6382523b2e24a8eca9ec312ec48f4f5f8aa218727aec5870c3921ce2c48872972f) (q (ReplayFast.packedGroup 6 0xfb473b855887cb0cac2b887050e1a1b5432286930e8608ac1f28d7c87c70f8c115405386923672006c6090c46359400687a480a30a543d94031868e0c94680402d80ae00cc788802f04be00c402a8d1f1e021e6c65289ef00a601443b987890f0a1e543c7862d197a1e8437f8d411a061da40c9875d005a36640d3877b1b521dba018cf11006600bc02b8d33006134de2e78cd093df176c78840319a6e1eaa016c02d00621e243c2878f0eba10ac043841909ca27ba02ac4ad00a93c4602b87a50c461eac6658f10838f08440e38e989e231e9402b862b0f29347e01780331e211ece2778d1e80af1ecc26080569e2312a421e40578baa014c017803300ae3c4278acac713fe050c59f4f118bbe3c42683c5711a0d3c46239843a9c6338c423c4ef795923bdc5a0468d937e2b0409e8aae863b369418e868c9dff010401e855f0ab609c2779c12d1d613bbe1198d6099e32264311889698730a6c61c41c1838203c2072c3a519e1034609d80d101c93bae309833e9db3012c0c94ed180ce1a6a274c4e90325374665d85b6901b12443f847fb9ba21fec248849512c11fee6e8880d091a1fea6b3c4310c25201e6e08d668fef201c24c87f692bb126c24e895c9d8f122c3094ea78232031c0c9436b815a0daa751c23f1c813a8649281a710593a764a0862b126126462b2856b1321340614d82011a013a6e0f681cc9c9f393c4a942f182360bc2737c9531cde24ea041c08312ad1a8646d86a112b13a4614285b69d07032c6f04e7d91b60d1445a4e778d2608aa4b5c0c9001232722bec0a71d0d15e62bc857d12d539be31989588a7f017402d853e9c9f21ac13a883a81f703ec06e4cdb8c6a336a70bc1ef036d385625383cf07f931be70a84e509c631ba70acbc309be2efa706c2851ee938162ae85b29baf25644a9862f12ad145e31185169bab37547a389369bab37544aa862712ad37566eb8dd49bc7085c0988eb49b670f0c1e288ec9b43032c76c4d9b97062e4c10f8a009af3189c4964d6d90ba09d44164d67926a189449c45018a6614026b2c6250f410bc615882f09a9f32d43898cfc9a7b14dc29c80649a57209404387dc80871644021803d0796105a676c0431cdd336e316895699af0a5c73b4cc98646359a65cc1bd1e6109662c28258995b366c6aa4ca18ae60cbc3084c95878a074c654840e987310ac7b58da1060e1d3c7af4c0588563b425f3c52b0a012bbe2898cfc950f381463f8f5c8ac713bc2b145bf864a15cc10086c10e8e125c09486110b7e0c12327c4ef0ada0f043274259868a35140df8d3d04b107ae70081c903d60ada517c1f3036d267610a83189337396c0474999944e04f45cc4749879a33ba385c2bd057207c46b546eb8b06335a374c49f0ae2355236dc5c506921b0c5e846d39c2e33f2041c08311691a9e2c785b08ca313bc32846a3846638a2350c3270fe51a5606282631e291a1e1a4834b113d19462b78ad48c9b15042dc46479d0616da31dcaef17ad145e312894e8a23049c23f45098c6624da283c2730e9912ee2c98ca0896b021c51344a39d221c8a230c3b5072d10b606582928833125420c42af855e17fa20cc575010e1d021f8c49703a5007600c801d02710e360f4819b04ba07221b9c66d0d0e378a1b5c06701350bd611c8e2a85bb08f474242cf878615d404383f1074e36d20d1c0c90525020e04189590346333449741a3810625642f788db034636a444d41a581263aac10b83168347020c4ac8ca5010625640d18ccb1275068e7bf808312b217bc46d824711fe173416d82950fe617bc46d8329010e068c0cf82ab0d4e1b743478c8f18fa089448881fd04e61d2c43541a391fe15d43f980870652086c16085eb05460bcc2e682db052a068c4a285010a06144c295836f129a36d436d8cdb1ada04ac43584df0b263c8c51541a38c0a1fcc04189590bde236c27785cb03463e0444d82951b6220ec19481a7034a0aac28b86a3129a383421585e312410a663028cbd0856171a123cdb110750696194870a8347020c4ac85ef1b52236a041c7f301063d5209bc2111ac9020e2e486010bde236c16080831a9e069447f8571093e068c4a6813710760cbc30887450dba1a3c0d9894509de178c4908f8b048e24446688ad5125e3c744354247865e12dc668892e8367021c29584ff0a020dbc0cf8c94826f163447f85710f6e1ecc1988ed31daa082c65781271d8e3a040cf81b30356251409b892f0bc624842158ecb0df634d47538ea30a2632e42888ce906d60f720d1c1a5010617bc46d82c10a0a068c41d83311daa082c763819f0366326c4a28f110a2e3a9c43587050dd63a720d1c1a511fe127c2b88d4f09a217bc46d80830b3e17243db87b30f6a1ec419780870c221d143a187471a6a1b7434787150e1219dc14c89110b22091c43582cf128a145c75381a31dde0dcc25b892f07860fc416e8d2b017a0ab40b142dd85ba17d4088810d02cd0b3e10880870b3e33bc1df83f307e20dbc1d3850309fe067c0d78513044a31f46c480bf0aa2080c0ff80cd084e141c3748365000d0a660d288ff093e17242b8832f0c221d1436e808707820fc420f841907e60dbc30084f115aa21ac3a386770e2a1a3c6a785ef11b6167c14c89450a2e33f449084610876037c0b282ad824e3ac214cc36f0b0613cc28184ff033e) (ReplayFast.packedGroup 6 0x10843714e6186da008a69dc42b1a76074a710cbe9195d06d60cc81b49c1f01d403d826c871313f473f83889bcb120c0c04b778b3a2dda6e7c129060a34143914dcb95622cec0a789e48e8310ac4a386fb0dba1a3c04385690e8236d42d5836f1c0e08926cecbb315ea04ec5b84967825238c21f6cbb707da27f2404c201078610ac23b86fb12ce13c42e18d9d1011370e0c080a7099d36ae5b984e5167d368e21184189b3b04a47498f629b27291c27289fe9b17050c09e8ac292cf08042ba8223136e259a6c4c3470a590316062806497bb138c2728bdc986730cc5ce84df173530ce27284e318652dde0538d428a5b04a418f8ead0a5921c621584188fff21f420e88708ffb108c20d87fe8ff3202c3fc841d0ff92d661a587c8941328242d585a716ed28265aa85a516b122860158029004a2822429c85311ce230c1a2888090a73624429834b114136261a483471095361664b819c9aff04a4717483d871e20f26b7c1290005356e6a584e309ca31626a5cbb109be2eba005cbfb09c62e1a004c009001604e2699c7511a79340635d8ce102521a1c23c85571a01335e1ec83db0045333e10283490605142e2c2850a8c73181475e429d853a18e2664cf67087121461048e7883e307d40f8824881eb00dc07a83a3199d1a1e2488e968a9b369442241c18a9e153479a409b8d0e211c1a388508007356c0e3400183aa0dcc32d809b0002000c0e0444b8596112a644c3490e69251e1e1849508ed1a460f782b6838f189c0e345778bae252a0e3c5770bae071c6b74577838e3612183c29b02520c1a0e3c1c70c2514b60948c88838f071c2968d510a5a35fc699831b038e1d5469e86910c0612c447b87eb128e36c46d48833112617642ed861d123222b42a88577085632f414a8ee30df21ecc1398e5f1279251e3aa8d3d11a6352c644452d9afe18b436087ed0a5a20d46d88e9511aa335c44a452d9afe1d5431687ed096223e469e89471a660c6c0e386910d8215d40438cc90c3a35942a8822b033e069c296893e9a6718546bf4cc982523322644c7550d8234ca0e3c7550c5634f44a481c70c56178c48e41c79afe1d54315862d129e122c69e86910d82134430c842b1eba18742a885470a9e162439086f91292374c43386150fde0c6c0e38d8911ad071e30a831b0c0636a40e38db1112e22c441b829519121ecc74e4d89825234ca6bfcd7f1b0b134430c8dd49aff175c3138d6f8eaa34f44a54d659b5623526a5c8d302521faa6a0c3350b220f2c6748d4d03ee0a2c0628ad108a6105a69ec5810c3934ce7af83028c93044c3244d1f8b1a158268cccbd02523a4a568c3cb1c4203145038416936f18147c343fb804a00a4015802715a626dc1fd8ad09a1f14cc6bf495d8a0214cc11c85b8831f063c0c880648c1714cc67442c988560e3c3008f5d12ba32443a8860b0dde35ec164844a971f0d2c5c74d018b8a0c12676c68f0449337e08282c50f42398465346e3871e160c1e2842b0dc6102a66ec7fb101e25da006c00d1a7932a60068cec98cb00347b04c57801a3622097c00d025d2e360068b8c987700346874471801a11c260dc00d1a311c9e006872687a700341e94be9801a337a011c00d00450196006806497771624251449389261f925c7c1bf12b92c461108c3a95ef04146c3827a950b01f41ee49ef8b9e2fa24aec6eb19ba3d720f6c1cf1ade07b42ff472d89de174c14a872c8f430414078457f8afe1e82018c57300610cae300832a8f3716443cd431d84020c72407c49112b91b6e2c486da859f125416743d7868a3d021a9c62b1efd02961eb80a4838f0d4c0e347ab818e37823d2c60716211e862b48e0e8f3b18146c2479b87963bf23cac6011de91e3e2e68da28f13159c6f242f5856a0bd23c2c23b1d091da63b4832f065a20823bdc087083213940b1477394022efc1f48bba8edf0eec1c385408ed732f46548cb48d3b33a46a681f70b220f2c77380c919c633bc1454413882a104c2b0424d8176093434e824d03aa0dca3b4cdc30f951d761b2839f06e918f601280ad0c791d662f285e7076b281c1cc83b5086d1cce1c78dce8e3b017402d85428e271c4c205470d814e16741ab8d4a8813315c54a840918b51c161d383af18c91b5636a898b0936206a36ac499093e203a113c56903fa09d41134033852a0b6c019401f8036007c09c469386620ada178cdcb0bb60bc2079c10701e5029610980a500fd19160598409014115b662d8a4107d23152298c58d0a6216c202bc12b1a363512006c00d00ad15665428c1b04ae2f9227dc55f07fd12963198d8a890b121426f84e31589121657b84e5158d097e2c785b684b3053c09d89de80ab081412c40338ba6364a017c1bf0dd500b605e818a801b00343d5802d194a1e12016cf010f3601543b4856f005a1dac0fe84ef0b12180c017803319961e5431587a50c26122c68f825f0f1e1e241e18cd50e41015602a87951e021e6c65287850ada13bc016876b0b12180c30a8db10c260c6c3bd84a50eba0814757878e80ab015474a876f0f4200b43b5862b0f4a18546d8831b1aa21dec3ce83490e36340c3ab873287cb0d24102875880ab003402a87aa87c72b6c50c814f171d015631686290f4a01543ca43e1890a04e2195c32b0ae213bc0d383e509f60f846be87450d1e0f8c38e43e187c2)))) (q (q (ReplayFast.packedGroup 6 0x3140bf817b0bba394c2ee8beb199a2e4422b859f037206a419b85e1198a1b8c0e589cb13da361a0e5cf011dfa050c77c40c58b3e03120c4c04f009611ca062cb9103720a4411885e10b360d8413885dd0302073408b8e8e807314845fc85d509ce167c217848b099a00ec5048b9509fe00e4334851b15be177421087f903122bea01cc59f0baa2fe401c803b89ce17746f44039899a14845fc8be10baa139c5c8842f04de122c5048b9509fe1c042ac80950122396c19b801b003216542cd8cc5072a072c1cf80c5007200ea2accb950b3e2b7c3e9452197f21754273812081a314842cd85e101a114862f08d4301a3073c2908b13110a270c2d380d08a4316ac2ac403b8a4200ec33e4bf98c262f82570cae10b4e39aa5f0c4c10fff175428445a997c216a208ac7ff022a2b125f5c23d1d812f862d58bea8fff2f8457c45598ab21ffa5f5c5a5184516a660f85a718e51486290803b15c216a4735468d8d1a3bda57ccb7515f204ec5df4be182a6050455945598b4a15625e0c319067d2e565e08b9482b3054c0ac8141155d2f7e51e814f15e12d0e1f589d4965f2cbc61a8bff15320006082800096632cc45a18a39027a2daa5ecc14d02c2276a598c13f02b22cc25e7cc9b05752b7e12c8adf0b522ae252ec15902ae28d24ddc8c70646209a402ca5d100a055c0a989ba9573272c4f68ab884b32f3c12c813d137527b60a789ec95bf2b7c57389c5027a2aca573c13b029e279a56fcb3d13fa050c5f04a55842e02a24d8c9b114a92016510814f15bd0dee5f4837b1cc11fee5df8c4d02aa2922185c30b067d1fde3fd87f71009256e24184b2901f203c66e849f092e256a50dc145168104560a38b3c81af035c08a44f598a613d45ec4001858e000228fc0370a3d00ae015802514352726573814f14551cae08b8e788d1b1cc455b813d1391093e395824f0d1a3c245534bcf84b22aaa5e5c9e1029e2ab25c8c0631bcd272e09d813d13952d0e0ab814113c500f60fb803c966305544f54b27940205245a049d993b2053c55246f182461bc42394add863e0cb446c4abd95ba05145aa4a5d9726297455e4b19856a090a371c59f0dc52b2e11985608dc7108458986e2948b0ff40484a0395d604ec5b348118bc23b3a3feca030ffa20444da81611591280e501815502a205644e44a039dba054c0ab89be9023057c76b8a008ffb27dc76b8ac08ff3167c408451d948a14723fac4c71dc910862cf87f90ffa10843fa48139596280c0a18b42902320444094a7f828627f2148cdbb052211ca4d8c14f02a626c252ec15d13e515e62bd8578910f297462e4885910e18d44424a5d986e0b14598448d891a24b2521ca05121d19f60d48afa8313062433e8dea938730dc5ef82a715f5034656e8c03054e2f2a01dc10901a100e601d8039006a29fa4c6c1ef1d6e0a322a1c4ff077a150a382c027005600944e1451b963226321cfc51b0a4231b41cf8c688a772e6c0ee8b7e8a3f00ec52e451d8a3a2a740828abe8353147c0d48940837314f438240c58b3e14ec0dc80c5181206e45e74a1b9486286a58cc0bb172126365c880bf016e27f2382c26f19fe11ca292c421084623b2290c3a10e09146e29085250a362632589cb13185a2c9c1638bf896272fac58c82c316252fae16282cb17d52e1616282cb1709373626683b28a3f147c71f45438a8614ec0f985028e0302ec3804bd585862c12522c1091b99078e05f8eae8373078c0ed81e103722f52521ca450b52290a5f0cac508622efa5e7cbcf037306e45f04bcf83ba07945e74045805213d41d580448be700dc2f94a5f806a297a2f9c03514b1149e0f285f28a4714242ea8e768a3b042c0848101160d0dd61d38374818b149c291851d131900f601e80c49e0327f42d28a029b0f2acc2d28ab885cb034c1724a83815a02e45414a2383de07d415f4a1d9446169450e4b91972202d405e8a1c972327cc05c8b9094df361c53780ad13e502be0578f011e2302e405989a49e0327f40568a78815f02d405e80af135d3bf65a185a516793be656285a5159537360878103153d1c066e6870115052e565c885a517292b8657085a515b93bd60f781f50575361e05a80af134d18be1de84728a13361c31785089d7b167c75e4e979d2e1e6275ecdd70a2e18a44aa4e778b3e201e4038e6e9b0f24e431a8954821b04240864079842601e4135486f883a241213bcd8704ed21b65738e7715411ffe2cf886d0ffe21ba757c0b114f13ab664d82bc831304240c44e978c661eba10fc21f1061297601a8a5c9d2702c405b89a4821b04340808b0c9547040c0888aa281cb00ec0724e7f905e09d442f4e7981b603f273bcab319be2bc22f9c3b10be5292e2d58a4a99bf034c66f4e6b8b562bea72bc09b10d52fbe08b847285cb0b141724be593fe052459f4bcd979a301c0ed8bd2979b07740f08bcc97c32f945f081e303aa2fba5f0cbe517c207646044be583ae07940f08be49a93079477c4a6183ba39aa342c1e9039100160ee82c51cae1abc358866b0d0a0014078472b849e0554395437f86fe008a346c145029226d2127cd490d190006127800080d301a40338a608fb31f8c65e87e48faf1f7c24687e486f70dec01147d58fce18cc3f847d38fda1f3e3e787ee8fa32fa41ff47cf8c6a1f9a371c7cf0faa1f643e887d30fae) (q (ReplayFast.packedGroup 6 0x66470b40ad980602c405689de9807298c05b89a297ff184c6ea435399b60d4a5fccf2b0b692c2e26f8b0a97c3137c53c498b89be2cf24c1c481098a01dc2b047a1858a1e824bbc4e516e525c63a78f5c8a8701bc2a148e581b2008a460c8c1131512ee25d8c50918325dc4b888e5118204a461c496193ee052c59c487f91ca258443f8f6f13051b5636a896297a3057c7a94b1b820e044c5834a9b821e040c58d4a9995362a642708a7c836b38ac0da8e9897970d245e84baf99ea3c92346c0e90d192cbe5e58b2f09a6135c5d7449989322802293c1130a4d2f7e0828b0c97972cbc62c84db17612cbe62f8c5b09c22eca593ce0b0b692bee0ab8ba0800710ac0014af98c5a246a3ebc7d7093612444784ae78c5a225256fcae715bd1bde48d862d1241070630b81c1100d0c861908c6e83c724e43f3832f105d07060e086f703c5271649c87e7065a224227ac1ad0a0112ee624844316490e6e10784ba83c7078c0e0893915f227146ea8915098a241457d85d712660e3c624836707360e646228d390042018c29b8931036e13d257dc93b119e31442628afb0692217c2c9834319463ae257dc905122a31047ae817d0e9e2c9431f844313de312449883671a712be60e081e3138a24e449d88cf122a13144828623126e1f9c24f88f3079e0ff467a836702f2175c499838f0bb6392c61e49c592723cbc46741e383c61bdc0e0476985de2712192c7690fe220e4194889883c70c840f18adf01a30c940688825065e2362192c7dd0f8a0c943f84af186c606020f1c1c103c61bde09a8ce48c1f16d42978c9a83c7078c63744d588b6235a24cc4e11491078e0f18ae68643136426e84d51779078e0f18321093a126c47e43218fbe12643f841e3838233d40e081790d42375465185db013613746a541c1900e183c19081c11baa2454491893b127223cc64586410eaa176c2eb88ab126634f41a1834b1a16217a04ec09d0cae078a307cc6f0c1e2ada34ec6f71eb9183e573860f12b23704246832183821a7426741c18642070446c480d8c82071a0e0c1c10642203456f892d123e1a846ea8f690bb61832406c1c106422032573c4d509ba2e9a406c80d1259183668e8c3911650c860e083210c4e236a190c3210c1a2b7e62884e31751183619386270fe50c862478627125d07066ea81c1122a248c467893b156e176c1b58d830fcd07066ea85db156e39dc190897d122a248c467893b127224d4455836b08561834192829b038220bc30e8d0f0ea2367c3794ab7956e1f9a190c939119e0c8444845ef915617bc4674ad9896610bc78749d993b22c3a560c8d5025224a255bc923092e24e24d8c9b114f90c0604188cd11520c044954a1394262b640a78b8a954f2bd45b8814314812a8e4b1849512f12a0e4c488e3060222fa53fc82f112224cc479893110be161474f435386a6253a246c48d091e12644784a6f8d12090c1068e6094c3164c76d85b294bb0ef42da43a187420e9c63144a5894a2542527ca4b06810a16141828500c9292e143828900c928761a388ae943723cc3f3890510be2244417893107823a7a4fdc36f1a7224c24f6c55b0b6d279e313890e939737d42db49c585da01924e1c2511da126d663f8c888ca7152c6aa432b8402161c195436b9c9a24ea044c0890ca60daa4d9cb6d147a050c57849a5813639f472b488582862822085c10b14c10f8603e83e08c7b164c74841e3806a18f205dc0bb03c521be0848aa2871302f478841f383e60e223ffc3cd1e5106ce2ba81b284b3396c12c47fb8fde18a43f947738b3e393c3168e7e82bb26940ae8a4e84b3096464e47018abe06741e943ed8b3a3ccc743427f9e6612220ddc77303760fb213ec27f04fa01920acc7fb0e020564564813f156d05660ac814d154d1c063fd870102a2286a3fdc7fb1582056457647fb8e022ea409d8b6a82c31fec52e81608a4b209c415882f197a20b2210c52508411fe674287fc8d1b335c244467d8d1a19f43fc89db02ba2a9a3fcc14b028e26d23e9cdc9013a276a2d3c7f30c5a1f9a2acc1470ab1150e06c8138847f0cfc19e823f0575148605b8a828a37184c19e43e78b4e29ba148cbcb027a04ec4de4047835216ac02341a983522acc5738b3c835306a4573813d138906a653f8ac48073130401c85d5086206a20ddc3eb07ce27ea068c323064e20e201cc4c10a421754260803904de196406841b987721012068c4c10baa146c26080390baa167c068816b0bba37a426684c7003e2a140dc80c5172a2b840a787d283730a442cd8d950371034626085d501a21bc46d4850881a300e40bc85dd02ea17545c884cd0b3e37a40bb81a9085e256c2a18db11b5206ec0dc80d0817302e405f80b3134d123624688fc8fef2f7c5d747318ed6231a01cc4c100711c060af8159028e2ce212cc2370ac1011e12c80468dc710cc202467d8e621a340a081571365169e05d8e928b2b056c4f3455982ba057c4f14039807214862ea851b994a1422273c2c7059630021cacc1f072a02c454c442190de23ca0e5c11d0c5d05864fe81611749045608a8af8807313042ea84c70072072c30b8508873f2cc45938ba8872b2cbc60f41cb8c2a12ca0d4c6130a1100e626087ff1ace00e2062ca1d0b4e292a01dc80f0fed00e601c8bf90baa139c5f08e1f085e167c266803b09fe) (ReplayFast.packedGroup 6 0x10bc21884b1099e164406d8281014e0ce4294837502460a042c8801f003a049c2d884511d0e0aec1df8e171c3a248c48a88cf11e624cc417842b09e2160410085750c71036e1378b91126e0a2c19b8ee50de2036c3fc48c19dd23aa42f448718b260eca421c79b10171ddc23547f99cd20b542f7479b999a1bb60218dd48a5318bc2d8446b8086112649b8f3712690dd64b988e712f2210c215820106e906e60dc811d08e5010e2ea804288531f9c1c4c9231272233c40588aa8087010c3f3432b977e2dd409e8a488087010c49d40ef8c821d1c4f7404381de010c666838886070ebc29486ed0851010e19580ef0606010c2248cf5099e16446a68ee71cb638a2224c043065603bc18181ad08d619f42198d39089200ec1cf831b0edb248c48a893911e634dc49846d1924621c448a446b975e390476080930f36133a021c46d0656010c077830308d633d426786d115b111ae2178d390862122c23681ad09661314235824f06360d0478e85f70bf63c6415d87f91c2e1db44ce47f99e32093c18d8e0517821db61a1861d0e9e18fc37ec93913de24c2235c603035a390476080930b72006400b8de30bfa28bc07e818106ae3c6415d8a1a865703bc1958389899e17dc674432b81de0c0c22483030086082c18b80ef008606542408303098a11ac236820b1d6a3544677876d149e2b1a021c0430c2a0cac309848b0636176c55d404381de0cac26786fd08da0e246a680431dce0f2c67480c919ed0e260d6830301de0cac26786fd071200ec19f839f1d823904049879b93da3dcc2dc801b0a5e11821c4c32b099e03bc3d28acf08da1e641c48df91c651bf656c846d0da32e546a6432b81de0c0c19584498912156c571432b860603bc6668cf5098a06b421784311a72112419f824f1d8216e42fe82b9120a24e446788f3105e22441958930889303bc2188481060633d4235846d035a1b4478b84488da3390c52585b9001a0a2456344498bb60d8c42989c087170d244da871a81df201c6ab8807194a03bc403887d06060e2c1ab8db108910e2e1c58eb1089336a449a8923122a23cc42f882f112210ac7a88f03128d0e2e19a8dbe81df201c652887d060606b422b8923089223cc1c4849501de370c1ae8aba8713248c4678c8d10bd09de0f0827686071f9c49d830308d611b409383890c26329424584a9085e133c69c85911aa20e2c49189150f3220bc479893112661c8c2ba84ef0b021bec4db81fd0b6e0a1442f438b9b622b3c563828700110e2618183890716078c0bb8179179227142ed819510a61b44460438b8712133c181812708ae1bf43fc8923122a24e455b882f08561c8c2b986fb0df2190436e86ef0e8e111c4f7838b12621e6c69c88f306de0f0c6d347f995b23a146a646fd86060e24267846b08da05dc0bc812717921bf42c88799119e292c4f68cae8dfb0bec4918915156e1f0c37e4389826a0e243d2c9390da30c9c4674389826a233c09a8483060606b41c48939067e15ec70a84330ff22b1a2bdc82f1d5623cc24f8eec871304d4262830302ee05e40938bc9120a217c3e18ae11eb90c0e49a830312750dd64bc8aa308f23c144b1436589623b9a181c8071aae2454403887d099e11ac236817702f2049c0d684570606329449188cf11e610ac6d88da90ace12541e18ecb105e3aac44886fb0df21bfc04384191a6a1b74377867902ca0fcc0b185a50712111c0848365031636941ba86d10d010c0e2bd8127194a1e6449188f3085632341e18f6310be1bec37f859d1a060c0c3d2827d105d0c0e093826d03f60c0c2ed8e4a9797322463f8bca97af32945f54b9581922e540068ce8972b010c72149c19b96362c4fc813b13812d6e19e833f03560aea571c5f70b612afe55f89f502862cda570cc7f199d112648a892311e610ac224894690e323cc438882e958f17dc2dc4abb922a24ec49188cf06d6360a4c4c7c3117f245449d89231b06233a442ce41049d03165048b95027a031243fc21503391126696844890fb333440341ad82e606b2405c29b1ae1000605880008f87233c49d834910bd108621089348f83156c2d847bb871e34ea10fc21f18151ee65b28ae9028628c20d6cabb04de17dc0d647779a9a133a36ac039126915b630a8806835b2aec13785d502d606b470f8ddd0b72201c30b84310ada1f9a2d4c3d31cc1143e5128ae302862d6a13fc50f16ed06b613f8ac71c3e05ac0d684cf157637741378d4d0fce17dc2b6c56d126906b60d68ac71c3e2aec13784a90bee16e4403456d95c22214062427f886206b656381ad1c3e05c40b5856d099e09fc2ad84888adb387c0b8874b0b3a365c77541ad9bba06b42198ac71c3e05ac5eb84cf09120efc2af89ed0c260c646ea8613080a15b42ed85f709fe1b544298f450c3a1d4c43f86251016127c4af456d8bee16e420285db0bee16a44c4887d12be22fc1a5856c835b3774563816b02de2f5c0d684ce8edb1f043dd87770f861ee45c7876c835b387c55d805d00921224666855f07b60f6421e8bc11bfe090c0d680dd00452f5e5638e1f0c2635344034ac79576175413744a58a1212924c5c86f021a2b1a3d3c4211216106c47c445d88ba116448e478b91fa24b465e891e85f31e9c22d878a83e307c412482b305f118ee271898a843f18ec5eb821f14612c460f08b108333))) (q (ReplayFast.packedGroup 6 0x175449b84c7017a2adc4918933120a078c1c780e283c724540e989048343125c096c42b071e31d4071cd3b0df61c542f68cfc817b1774016404381d20372018c4c7005b1f9c49d8043194a04b41cd8031008636a42148603005a02f449b8615122a248c417889111e60c6c21584950b9a15d404383c3128e1bec37c86dd0d4a0fcc1b780e311560b6c3c78033052a0aac27883d91d39038e1aa8db9133a17947128a7e817b04b41cd8031008636a421486030c26122c2ed8915124620bc44888f3115610ac1e18575010e0a544a386fb0df21b743d989fb07e500b6096839b0062010c6d484290b3e0bec093802d126e185448a87970f26248c417889111e61b4418d842b092a173404389470df61be437f86dd0d1e1a9433c82cf02ca058c07180bd031619ec33f86810d8a192c36782df0342109c63e82ab192207f414a834c805b049c6d486090b3e17ac309861509160c6c48a8923105e224447986d10c6e1c8c04387170dfe1a0c33c816502c6038c016412d806236c4021c39b0062375409680430bb6175c758882f126622ac42f840503fa0d2c0df85071a99010e09684291baa0e6c021812706fa13d40f1891512462adc39186411c061d1c37e44f5927212cc0f1876d0af6140415a843886fb049c0968429127224544918ab7105e22446618722825b10a46ea839b0062082c0968ed51d6a354449c8603122a248c44888ab12663ac421585d1052a217c6bd834b1a6504b66ea8195026204b409389c509ee24543cc8923156e1c8c32087470dfa13d469c837d004513de4e289391246224427b88f28a370f1466a81d289ef17446834429999a00c42628f1d1baa176c2eb840590be245448288ab171e24ca1edc34b0c390f66499819f17cd0ee6779835719de389c77f8be8873700c41cd8da9100d0e6e49a8807006236c4448887d194a2454491842b105e0ca447986d1092a251c2d286fb1a6a36943a0893087130f6c1ec8eff00450abe2808533055d0e1623b814108fd00c64678031127502a668d86ea806300c46ab8031194a00c43098385006202a42458e95122a248c41788f3117e04a42158201078615d430d8dcf0b8618e2054c0a9063e2242054c0311e720e1401880a90c26122c7a48988870b33340184335852e17340de40a9815211220dec6071ef906260948c04815300c46ab80310bb60dac309848b095222fa02bc51b0c2d00c63d288cf1baa24e44038043037a24ec2ed805706d61e64455838900621bcc2998d391c1a17fc1c287688063173c2b585d7126600c428980a90e9e34f2018c7991c66062441788f3093e00c202bc93b0bae24cc48a88ab10be2e3c1eb8055120a0b5c13985910bfe397c289885300ae15ac05487110e9e0cd44c288810256230a19acd3d191221ea02bc879117a015c4bf41bd837a24ec40385db06d60e244488f49105e2a1c2628904837b24ec42f838b112106262538cf5073635a409740db837a1baa054c5cf0e0618fc27b8d270c21010e3f380db008609bc5c880a9066a0d6c26381890b1e184c2ee8da9085e12c46d884cd0d4e16dc1de8541038a389418c856100422a12148c291157d0cd602180a90312036c30a831b0c2612c4217848b0b1e131c5c885dd099a1a9c2db83bd0a82140c11c81ad922a248c4678905105e23cc49985831011062636a80da8153036c021826f172206b40c4833506b60ee42c784cd0632084410b81c5015229745f7818087730ee406d86ed0072010c49b896f130e25d442085c9092e328439e8ceb03a613344b443b981b60cd41ad818904160c6219ac0db066a0d7c1a186ed08510cd6376818901b600e4021826f126e06b419a86f1067e1cac23983b90bc216d439c824f08620e7c202803a8e57045c08e888503011bc6021893701b600e437683350b1e2e443ce8e650b6a081c140826914ba11cc08e85dd039a326c5ad82408b6b1bb43784375812a32741fc83f700e60ff219ac8e312ea04a419a418981b6010c49b81ad08ae049c3cd835b098e04b43ce8177099a06242ee891512460dd449c41898daa163c5c8872b04de06241058ed31792388c2ee81cf0ff238847138851033a08e452e85410b691fe632c84b300761bd450989b113b2095c165884a8f8700840d7856119020f723cec5e101b51e6e0bc80db0bc2036c02189370072049c37683350b1e00741378b91035a05dc3788bc91cea0cfc2ee81cd04e23b9406c87fd085e13ec25946f18852233c42f834511551bb626380da86eb10ac2e4849708f21be432086ef0e8e111c650883d107d0cd64b7898711c625d42e48327092e10ac19a889d1a0e11e44af86410e8e27bc2df89811906210219ac42b092e0c9c14b85490f3a32b206dc7e70dda036c021826f1722210c6ea8375066a11ae758828a86eb06b402180db0f3611ac4218dd517ae133c18d826f03122e443788339051602941ba8433023a0ad40748ca9118216a21bac4cf0b2214a408b8dc306860dd2378c4cf0b220c6c14087c306ea0474294437586ea19f2076cef301d9036e06d86ed8c2a1bb20e2c2111e99036e23580430dda036c3788189172209bc19a828b061a04b43fc8c570e1a070c0e285e88ff304d426746f181b604d440540db8dda184c06d83430f360c6c1bac48b117d036e37686130f361bb4021884304e611ac18d81270916) (q (ReplayFast.packedGroup 6 0x2444071832d092e0fc4320874713de25144ab8e1103422532071c49707e219043a38d550a8e17441968cd113de1bec38a86e5078a167c2f588ff1aa2038c441838f19fa1bac64a840b03b202cc18140e3892e0fc43208747065a27bc37d871508ea176c70180e3005e263a2dfce03128916d601882e909ea248444d8497065a174448883f119a219043a38d551bae15944c8851912c913d617480990c1a13d4480888d0b0e125c1968623123a216c2da88ef0bb6229c1a5861d0e9e18fc70189ef122d16d6311891d0dd21cf463c85db114e0d2c7ae44f5892e10ac311861107e2324437d86e50e2a13d467888451aa216fc44944f587e219043a386fb0e2a1b941a18497065a1ba46be89ef0b6a18dc6a88e0309e918de43389411c2216fc4a444f5927a0e3c37584f510c116d647d88270b6a23d2308c88b085618142e8838b10b2354448486110c37176c45246118b120d2c14a8d7b1e7d1836174809900620b7c24b842b0bda0fc464886410686189428b8747112a1ba46be88f9106a082c20783188bdb189448545c38ae62b522dfc38f09ed16962b9849f893e32821a6c38f0699127e2dd8ad485d300c417484b91259103e25584670d710ba601882e91ef50c9e1b48cee85d30ba404c8031097218944818253122624a420788f11aa2249c3c883270bb621745c788a8881f127c1e087910b0e176c2eb88a9124e2e3c42e82111de60d5c7628eb10b260c6c09883b90e8a27bc492837f8f860dfc69c43b9871e1b9438a840f19721baa174c0311ef6026401886250972240c129891312520ee41ab835510ba22a45c782e8877316946a889270bb622a45c7885d1e920d041dc45b592ba358a2d2c88f11e21ba439e8c791eba176c454834b10ba15ee7a485798682342a2b5c6050b06025a07dc3551bc61d644ce837b01d203ea2b4c9011776216228dc72d1285146623384ab070e10da283c2011dc61a2c6758c930e7511f613a885a88d315a413a81fd04510d9e1008f7885d3354449341ad863e06b204cc0990557332c01841e38b7611f20c4c4bf006103e64ac8d231ed2247c4348bbb1259026601884bf0131036e07c80eb05d2049204cc03109820262054c85d1152249c0df80a91a8902660f180310972026415589590312236204bc38f09e210ac63a8c950a361bec04b81fb0e2a036c1384189925a062448f81290c190626496891f0b26243c0c486fb0e2a1794502894b1e3e1ca2155c59309720aac1b388e111be237424b83f10c821d1c35089ef0a0e23a468a88ea86cf233446584970c4623241f886410e8e235c3be85931e920cfc06889ef11a2175c1938d3911a6231c77d8367071e34ac5194429907610a44a242ab88d20aac490891107e219042df8f49107511a61558f7a864f119c2c985b719e6344c141818e85570aac24b8327120235fc32085bf1e9220aa193c129092e0c9c2c986230e4619043a385bf13de3d2441b8d15106110a62998e32855712e448182ab1226094c2148f5d0e9e1aec3a987151152366441685d71c662bbc4934429868e22a2155c4b90bb6094a04cc09911b2026401884b912b20aac48f890f031219043aa8c8910d10aae4b682ab10e90f662348cf2855732243a78ce10555026601881e30972026421483d911c2237c46e88eb0d42141e24b81d30c821d1c4f788e91c22068446944f78dd613d612b8d8c885310a427a84f7124111f62e085c3037a11f227bc497064e24440e986410e8e16fc4f789570b9206b4668889b1f2620ea27acf7b08530c9c21484970252188c2a48ccf10cd10a625c82538c4624aa04cc03103c612e42cf85eb085213d442a88e111be23742c58497078a0fc437d86410dca1c543a386a113de175c46984f1071e33f43758d8d0816076412980990f2a0c0a27ac429119610a425c88c9119a10ac24b8c910897176c04d4429897210a449083271222176c2258497025206242a486410e8e16fc4f7886b02523c9c41d8945052e343c44d444b864e22ec43b8d450d7e175c38a802f12f510a625c85db0852244c1938c8d10b510a6225842910b9112e19384970136360a214c327191a32243a786bb1a8a22a2213c0ef191a223a202c8b3171e252a1ecc62311ad0e6e31188fa8717188c486437d90d6188c43341e3806213040f1426998ee0e620f1c1e31242078c48f82df03c709a44ac803103c609a44a985650af2180425c8911129a13c41c7892f092e0fc428d8e7b0df509a613489510062078c13488d90af212e4155894b1486243c49686fb078a1b9438a86d284d309a428b434d88961baa134c26900620c9c25c85db0c4a24a424b8a1d1b050b7e312891a83c7078c2eb8dd683c7078c2eb82cf9d7a2542155c90f031224b2134c62511a9078e2eb8516835b10ac0948335031103be18f838a81c722ec45c88c5092e03bc1f840318fce00b601680e30062131c2f085d50bba36a449b84cd0c26122c48a89331246224445581e309e21814215878f0df100c601684cd006102f61408bc904d23c5c3348c9b0d1100c601680e3006217742f084c7017a329430a86130636122c7a481ac817b0aac48a4031806213340164031922a233c01680bd0062248c2ea8937126a04a42158933120a0f1423f8d290a310aae4678923120a22ac42f812908560f1478d870e81c700b42668915005a) (ReplayFast.packedGroup 6 0x38dc1a187250df61be437f86dd1a060c14793854b0aa2155c43580a71bee35cc47f827308460fbc2d6836f0a2613fc4a280e30a2a17944a6432785be0c9a0dec1bd1c6d0c9e0c486a112b2236c44d8921093a0a5c262892f025238dc2a48641060a1d1c32942e989a239ba16fcdb105be03ee07d895885bf0624262820b09a2256444d8921125e174466888ff195639ba04bc593012d07660ec882285570aac0b142af90460d2c40f42ad9b6611ec23f8495085623ba076c28d0a7a03b214ec29d055a055c0a089de855b2d5c09e8a20853b2cd45c9814b13e50a3e7668227844e055c0a089e0844f089c59b40b98a4202e4515425595ca054c5cc4227829627d210ecec3027e05544ef4203851e16c20ffc9df16a60fa45aa41d98c0a2084415882710620a5421584ef0ba6171c4a341b391fe0d2c4514163806212fc06f4131911e22a416d892a81c7038c45a40fb865a226a071c89b00a2251206fc0310982037c4ac80df123e038c04c82e901be076407d85931d6204c40938ec506360d5c7698ef3042210ac48783c50b0e11fc37d8d35077215dc4a585e50f5e20e44aa816311fa1d242d880231c22144c7748943033e15bc2e584f882c712541e2847f0dfe19e437d868f0dba190437c86050f5a1ea441c89551166021c2ba84190366058c1f98165083e250c1b8810909de193c2e5818b03fe080c397829d0cf503ee48f8eb1024e10ac48783c50b0e03ec23f41d98132038c0ec83570af5076606f891f01be0ba404c80e30062076424a890f11fa0b3c1e2842b0422181444c85191286089c156847e83b30ba406f890f078a161c0e980fb8df60b3c372871512a2175c4a58a050da5038e06f82e90132038c4ac82af043a247c4348495032a243c1e2842b09161ebc41c88fd04aa3d740d081d901f61bec28842558f5e0f1421586050ea61d3c3288ce1128611fc708812701f6101210ec2af123e21cc215821d04a90abe157891f10d21254215890f05be21cc47e8951107207f416783c50c0a176c0d084051eba35743a9856312850b7e1e28ed31daa0d0c093869c855f247c215890f192206842ed82ce843b3b4c76a8343024e128a071c0df12b2037c48f80df05d2026401880e3043a21a4215890f078a0abc1a082df03b2068437d851119cd0b7e1a0842b121e0f147ae874f19c211fc1c281270296053467388b3171e252c3d7858d0a6216dc2d88ee103ee063c4b589f6855f243c245820b055e125448788fd11662e3c4a587af0b1a14c42db82871496063c1ec42af878a10ac75a81270d7211fc22b86f90dde111c2f28a04843b0ba406f821c84ab243c0e98c910df621a40ecc7150dca0f14302883903b219447088942843b243c43481d30df61c54372842b192206842f281d99296281427b40e385d2037c43980990062038c0ec890f078a2bf4146895108560c9443483410c0a265c10e88390df615fc0a5847e83b3243c167820b092a10ac302889911fa14644a181d9044f1be43d982951166103c75a41d990d20f1424a842b0c0a11fc0938eb503b206844b841d9880a226447e88b31aba146a071c2e901be21cc30280e303b20f140e986fb15fa0a344a8821d86821a3c4348325107211a411389970439076606f890e81c70ba421580df10e60264018820b121e324416780e31d6a0686434834b1165038e0e986fb078a10ac648860510d22544071840f11f9038e38f86e50dba10743c48567081a0dbc12882550b5a158c28984ff1285037e17480990062038c0d080df12423ac40988ec506360d5c769849708ea24441f886fb0c821b743a389ef03b2164c157883b0ae632842b585c91326265470e8cb7064d0abe2c98357055e20c42b985d70ad6263a157c5931a2907666eb8ec50636125c4f783571da6125c41d894512a6330447f846706d1037e04c8eb1024e3b1418d84970062037c48086231c5e0b7c48e86410e8e27bc23382af122d037e04c8eb10262049c762831b06ae3bcc108849708ea188c39186fb0c821d1c4f7834d078a161c06f8593077207644a08e11129107662eb893d0f3e14cc69c81d919dd037e04c8eb1092e3b1418d81270e4619043a389ef0dfe19e437d86dd0c4a00c428b893f08ce037c1b4c4ab087d037e04c83571da620d42b9803108ce3ac40938ec50636125c47c80871b6a05941b780df08750d363c3890d0bda241c2c9837e83b32e341b441a18132038c1ab857905d2038c0d0892112223d241f886410e8e125c44d8d550aca254a0d0c09901c60d5c1748579006206840ec8f4905bd0c0e370863f0dd1076624b83f10c8218943a38f490a2e225419686e913de23e428c893e83433d242f640e385d2026407181a103b22484435891107e219043a3834d107507660ca80988343125c0d0890103b2216c4158303069b0f1424b86050ae6328424f85bd0df631d2181c3c50c0a1d1439e8ceb08ee17042e1882a83b33b4c76a8343024e38bc32087551eb9068624b86050856188c0d083c507e2324437d86f90c820d0c37787471da6076443385a5106d076638a85db03b2211c2eb834d10c507661a585a51045068624b860510b20e2c2f68589034220a4197857303fa076465089ef0b76241c70188ed1b6632c20ecc5890e7a31e430e834b0c3506867698ed50686049c2b440e385d213d42da89211136))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec06f80a9031217746d88269085603e437c86ef035a1ccc123c76b11f506b647b8833083610620c4cca501bd02a614c8225055603ec06f8ca50152062431a88fb12561dac0d64189854a24a2054c6150bc20c6c19c80a9035a17342ee8188835b17744a440a98a0a091c05e80a90ed606b447d40bd86c202f2152c8d5035a253a14cc4c7044b0aac26880e3044a133a123c7311199089611280df0952015a112c0df055613440718225099e13442548bfe844b03ec15580df199a091c65285870fae36c42eb826901f2070c11286fa84d323c441686df124d091e666892f064e03e437d86dd191e091a114c62b010508961c786dd1066323c47b40fb81be0aac07180fb1206222c114890d0b9a08942ee8ca5121223b427882990bc20a5445242298baa089615581d981c603ec26884ce81f7333406f40ef82523e3c6828f2681bf038c07d80df123e03bc0e9c631123903be2ea80ee81f7038c06f81d301de076426385dd036624b450280fb129507660e980ef01c6037c24e8631098e17742ea892b034225220e9c0e3121e038c06f80ef0c62175448640ef81de226407180df01de189c44d41bd824e3e320d0c38f01f7160c0e140f98922074a077c0e301be13446ea80e301be134440380fb067a2b742eb80f90c4e243c48f88d91296290c2c380ef10d2068447e81bd091613740d983cf1ce609a45d141bd923e070c0de892c834332d46a786e10a261b647198c8f107103e656e89111242256446d894d093a17441c781a101f223fc49781bd894e1cdc62440fb81c6037c2eb80fb0c4e243c48f8a430b0e06f449681b303870f140e98d3b0df6137c70441bd826a176c2028eb110d103ee2eb80e301be1344403891101f624844ac894d093a068447f8e03128a27bc39e8ceb07e237ec49741a1860632d20cfc1a112b1038e26680e28313234c07c892682cf0c8c10080870aea19d207cc49108560a5c09481bc81c7038c0c480f9124218ac48e40f98312038c1a984d11baa164407c819f0c56225c41b84c51256059c0d3cca511f5059e2158491065232f404384190df61bfc272868f0cf216dc0b382731dc608942aa82a505520a620cfc18901c60d4c2688dd50b2203e441d8957113613144978327085612442e6845b065232f404384190df61be437f84e50d1e1c2433c85b70b62059c1398513044a0a9c2fa41379ada24a207cc0f901c606242688dd5026e18ac44b862b09a237546d888d701de3d24433413781c606244ab889b1242020c78688db063e13144978491085604a419a8e3681f3038c1a9818881c7062407180f9033e16440d386271a9a33a468a82730a2604dc19c86151286236444c831d107104de67485391aa216446a68ad1079604dc14541a781f2067c07181890386189c6a68899050221a407781a711b1070e2c883cb0c2a354c6a641b3893a124449641a78b22338a0cfc0f9194a0b7a07cc0e30c0606241748591098a03e40cf836f0c2a1f5c489888d11de20ac3c68d5106360ce41e18087123216040d9885b06ae3bcc3a5870d026e0f4c1398e2b133a1404093891708f6069c67686fa83670f0c74f8d15122d067e262836f0c2a36c47a4891311de0c6c465885b078604a436d83e481f3062407182e9098a164430180f90c2a1f5c18d83150672067c21581b303861c3409b8e2b077e14043908eb10bb61be437f812703b219e411488f511460144444422988561dea0e1c81f10ae32f437d85b11a6a144c299854d10c106ce6a881c3104e23dc0fe82290bb606ca114c5890c3a1d4c2ed8715114604ac0df85130d321d320e1c615063632f437d86410d1e071c1a581c30aea021c0fe8f4b0451070e2ed8822833f1854262831506721644791831b1aa20cec447879111e220b44938087033e0c9442e83571de61d2c3868137050a0f4c1418e2b08da26740e18c9f141628340ba816b09c6110c585432583fa31f43458c791a7a0d2c2ed88a8833f067c2808ea0862b185418d87d71b623d2418a83250896360a192c8c7197a190422581c6862b2334213885c81f3062407184c501f20da418a83250c4e1e2c46c88390dfe3da414b8366862b0c941a0862709a200ec259892d11fa1e2c41c80870c8228e40e38343062903e60c480e305d213141b8833d0312134401d85910c4e2b3c46c8ec90a6a03e21b8ceb3098a176c313892d0f160684406436f8c4e247a1b4c62711310ba6071818915f21314071818915ce0ba43eb862d11aa24a418f8d83068e176c457432d830e345a174c0e303120b7c2628ae71b620ba4494883511f20ca465e8575010e0f0c37d86dd0d1e36d41b7832d10ca1d2c38682731c5608940d38503127d0cb619486030b1207f474f8c7d1c0e24fa174c62d03110b7e0c484d1100d038e26282df0312226c490883b125e0ba42c880e30c2a354419c832d11fe0d361e58cef1a810cb665e86fb0b6234d428985331b4a2512071c42b0922181441d889b06520d044ac85d11afa33443a1873d11fe33ac2df8e3709e6049c09480e319ce236a174c189098a24bc16f82e91076248421589531b460c9e65288fe85bf062410d82df064e236c44d8921063e0a5c1968d51129a13c42628ca5125e23fc68c8299040a174c214886a865b0b7c46d889b052e0c7c30389210312254c262892f092210ac0948e311a02) (q (ReplayFast.packedGroup 6 0xdae58489d7027a2c021a5c99916b9057652e8bee82a726c40a9815c85b70b6c5cc42e98c7636aa16dc2c7170d083600c800f002e083462b426985b62ccc174848509be09a21a4c58f1c6a3b22192c3e916bd0c0e14a8b33084218ec26f83028633093c24187fc828305045bc840d1785050e5b78a3f02862bca180c559137e052c55742f38b6e16e42c6854085d3102c24242a982222a6c5ef8b9c852b0c945f28155027e27a2113c227096505060a089e902ae2cfa0a0c141029627fa134c145167d09561f78c40849b09a428742279e1e10d477341a785960932098c86910d6189c42f40a98c2a3752019c0a90bce02a401985d905e50386724830080bf17bc49b40579ba6069c04140338152179c21380a9099612f426185d9089200cc0b9816b0992038402b805f02d636b42db40e19b62015a02fce71019611aa019c0330bce02a2019c033026202a426484bd0986132c21380571b62017c74284270152132c26184bd0992015c6d880831ba605d40938441194a184c24581a7055220bc44888f3010e114c22789bd1452274c51680e10746117a0d3c62b125620dc47d8e2f198e323a019c4270152132c26184bd0992015c6d881311ba6020c0768615063600cc113829105523ac40d34227899238ec0c08077063103b66528ec080af015c1b5405f82ee05e46d884c909862d140768ca500be016477081c519de164c54287c104e2178c0108e9a826302a42f38130831318ac46b834910cd04c605484cb099212f46e984270892095423a84c3010604c40bc8177031236c414a81a7055220bc455885f194a0d2c25a88f283130c6c19c83b9134a0622098c0a90996132425e8dd30106161c30184270892095423a831b098604c41b58db10066267411381a705520a3c1488ca5086a389450d422793da33ba098c131044d015e245805684ab109c12a8db105d20d5e6528eaa852b0d5c14a42e9884e09546d88e41015211d418d803308aa06020d3c5870c56069c45883db10cd0a561088d08806702a426584c9097a374c2f380830b0e109c6d8844906860d5c30e87530ea21c5435286ab034e24dc41788911156217c01982951e763d3a0d3c7530dba18ac41b8c8f034d095605485e704a906266e98189119e217c49d8c8d124506260c4862b112e24ac46b849105d10626497886b1136236c0c4871a84ab11d419c82370152132c25e84490852132426183f102f2150c684836b134a04c412a43f188ea0ce411b80a9099212f426184cb08f610a423b8e3b02fa34241b589a507e111ee1a989371e6e2a0a23bc42903021cfc1b144758c2a109a224c35308910dae6e9830101060dac1e2862b112e235c6c488b088d3386c1884427815212f4213414795d22d940a38c40863b269418e444784ce2692167cdd70a2e0b3a213c0a90bb2109a21fc509094a24d2214cd4d10e216da213c0a90847132c6ea4387870e10ea1f0c43501b20f841ff43bf877e3c52210c4e509c6291c09e8976883f2ae4409441d96522a4c6178bfb0002305a20cc1a909be139478a440f935a283c4eb8001144d103609e8a4c88171394271813b16e5077e06481de84d309a40a4815b155909a64de814513c1077e1348ec8808b077c02243f399f231021f8cc85026304c424882a887df30ac6088a91147207844e1415382ae054c4cf43e59ab2310c0e842a9926e0aa444843d987ca0f644fa43e5827e05544f043d982922cda1e9c9a50f710c76612831d18150f3e56b814f14210436437810c86d30da44f84225947208945b543b9840e0ee412143c398322a546188b2b00022ff21cfc39f16622f644b043ab9676051c561438594fa2e2c5878b9f00022e4a086c10d1316041c54e437f870a0dfc63883ab18cd0efe1df89c7027a2ad21dfc14f027627a21b4c369137204f45544369829e04ec4ee42db85b60da21d4c3bf177a0ea45db43bf875a0e9c5dc4385875a0e121dccd97178e099a1d8c9a914a2053c538411182222c6a192cba7064a2da21d7cb6d029228f21c5cd8504850e161d383af18d50dfe1d483b118d10c9e1938c0e86e300dc01a8a5a86df2e845b2813b15d10dae448836b1276241449182e9119d0da65018ba486530ca418a4367970a0cd65ea8b0686532af443681450b290b7e6138b21181a0b7c546432798522c8c547800117e90c9609e8a36863f28d45b3813d17490c765448b1f00022fc218acb6715d6050c51a4303829227f2174c3c50a590abe157883a85bf00045f942db85b604fc0a88ab285b72cf40a28ac485530b6c45542a797ee310412b8a90854b1e9c21042999c4e0072042c05d010902f614d80bc84d3032477783f8844b050c57641d988720fd421d41bd898200b20d6c1191ba103ee2c98eb881df127424d88b681c7012476c40df9dc232ea05ec42b12cd02a615580e30152240406f81d9017a131c1ad8db11226177441584911232160c65288ef083615d40438c8f0e321b5c0fd8ceb037a0c6205ec0e30152240444680fb01be07642f08ccd194a1854489833901de216c2ee80bc831334147c740fb855602a407d891d0baa0622077cdb10c2a232c18d829701dd062605486f681f703ec01684c10152246c314892081f702a431a891a81530aac07d822501520a6444780f90df21bbc2ea88970e66177444940a9844a175414c82250556) (ReplayFast.packedGroup 6 0x164c2d880cd857607cc21d405f802234fc4f68d1f04be17a2008c5e100160044741805e80ef353401e40118bc2004400581191976017e0b9816b047216dc69f8591178200f666684ce8023002c0b9816f0066179416a85e11ce2038c0b5823901ba0aec7788bc5035e164c39f819b0ac2315c1c484ce801700f426184c90016132c00882390066017c02bc3330c26122c2f38ca500ad017e0bf8dd5099a01da01ec239001600440168e4102f605fc01982a3007a131c26685dd00be01dc65280cf0b1e178420c82b10b6216dc61985130d2a0b0c45288a71146353c4564077887e2f042c780770b6d017e0bf803d0bba1334263802d1c8205ec01982a3172209bc02f8ca5019e184c2c785e1086216dc73281a90d2a0a4416181b680bf0cfc5e08eb114a900f6016817b02fe00cc6ea84490666333465284cf1b8610540a785b10b6e356c1de8ee10079002e02f8455005a017c008800b194a3754066843e801700b402f8011047200cc151800b098e13342ee809d019e03361ec858f0bc2035c20c81170a51027624680e6801700b402f817d007e004411c80331baa11245ff8333199a133c20385911df6033406d82b1056a035c07480eb086a0b4c005814f014a3aa479085a900460e44142400b86d60d2c00584e30226075c4fc8a73089a027206dc4491baa333426780cd0b223bec20c802c819b045c3178ce880bf017c008818104723294066405f8022060431082390022060406680330c26122c1998ccd01b6179c264805780be015c11480e081b708e40088181019a333401984490c26167c01684cf080e164477d80db08320ac415a8435114202bc1748421075230cc2f983a301e2137c5f0853b1aed03c61d488a11b262ee45de8b8107d2054a06dc239002206040668449199a133c2c88efb080e00b43098431172209bc05781a90b6e16c4272828b0c5e273c339824b04c203fc09187d306d20a4432d81d7058e0dca066c33f06b63752008c2390066049c00884cb0992130c2f380cd0666184c24580da819b108c008c01101b200cc06684c701e20ccc30f8ee481e3033426684c702f200b40bb8033002205d415a82b104720cfc18680f1086210d44ad8c810c3e0fe44508c33015e04b20a9c1dd1a2104b61e882fb0bba186421f8d5b04be1a9c78981f70822150428f805d073a0a2c125834f0d8e1b24325865d03ba2f745be8b7f0c8a29b2078c02d06ee03c4086c1b9064103c640780e78bba091c318890f125a247c096894a819b00cc00880d91baa0ccc5ff8483099e3b942c88448802308e400884cb019a0f647558ca5087d03360088153090608e418d8033054603c41998ca5099a00b42ee80cd019f091c31a88f9106a35940b38928819b120c266801f02f217746528a85005a05d40bb801d0c32049c01982a30b1e17847408ee50ac203340fd821904962984141827303361a9c067810d1ab6121407386610d8a0d3c1a887070d7e1b0434786410a4a0ab477188f0819f10bc73283bd0a8213cc067818909ca0d9c0dbc8a50836228a0c4c25d04f1033e3fb8a3b019e13941f489f881e300440a9823900660cfc185895b02ee10fc2ee830d0bc2097c2c78ef51e260e9c0ec4011847237541ab844902a6120c0198dd50666122c0938239002213242f380db994a015e02b805e8023375465281531baa00cc1998483099e164477280cd002200b400e801f02ea05dc0bc823901e210ec2d885b71ab60eec705852b0bd2036c142814f831220ec49788db02ce23fa078c591080e00b42cf8033054610bc5c8826f015e16c42db862f077a11447708c3b01fe3dcc12582bb0abe06dc74c84f31c223a6c16083b1015e053c1e783bf0142296453b8a7501e238e43ae43cf93f2033c5d587f714e6021c212414f815e13943fb83bf014226bc0a78a52877f196c32f86b30d960b8c315835087630ec4050865b0cca19b407380f1153d054e11c803302f22ffc0bb84c7099613341bb8613067e0c340a9437786ee39d20a9c5dd087e17842c781531dea10e41d3c26f1cca0a2c5e7827082a710fc0a986f5100a342412881b310b22174433885b025a218a1c6c5af0ac10dde1df802c84f327245cd425d8a3a2c4c12e822d079e2e2212ec6af0d6219ac33180f101ce2a82067ca3b0fee0e9c1bb84e50d9a2b0c0678b0883d3078413c8d2505c1066e0f4838d04ba066c73343d1821e0e8a0d9c1b3156d08e60198337047208f41fa83ee877f09bc19042398066102c11c840d08160fc41f7803306620cdc1df85dd0bc2177c310861f01ae354c240841109660f2c1e880e907c206047a18e8b04c63a941bd43bf881608c411c83f107de00cc1988337099600b41ed843f050e17840d484df077e399415d43db898e00cc21f84b30b1e0a242d883db05750fc6019840b04720fc4206ccbb1d06046415d43f180660cdc21f8033066e0cc41f7840b047210342c7828107e2132c26685e11d16035c3108180848f24ac48e8949048e24321f8c0d907e11036019843f050e178415d8e650871102e1f78033066e0fd612f843e87e3163c3fa43ef80660cdc6ea43db8ac23b941fa80111c7a0ef461d43d98b1e266c2db436b97622dbc09e8a3e85870dac16282c313a22bfc09e8b0486d70dac1638a0f170e04f45a4421d843a2d3a1dcc3d9172d0e8e08281131619))) (q (ReplayFast.packedGroup 6 0x1ac04e80991432078434d824b056e065c0738e00813b01ac17e809d1196235c22d8a1e80cf02b403389e5134627a44e689df02260b1412881e880cf02b4012806714d6295c531811308ba00dc5884067804a00d403383af16a22c045b783ad020a2c42033c06702b60274555843503fe26ea04ec25103c21a6a04dcdbd049a025405c81190326027404d89e116c22d341108435064a209a04dc1490136285433782510cba394204eca65029226a204dc2fd0292274c51680d309aa03ca04cca1913ae26b40008a0e812b289c0a48b5c802f00440b7817102d605cc0e58033010a39c40718017012202541778092812b00440b9803302d605bc0e58171002e39c404880e3010a0ae408c80938dce34fc1224017802e02467418cbb00e7046415c4017862618540688dbd0bb617540398017134a28c43dc8b650566052c2808c41086a17e410f40739ce2164c6848d430a5e381200bc01700c3380415b401781a20c72008c1cb01c2176c03981cb0c2a00440308eab002e2ebc407809901a204345d48c4d099613940de40738022018404980730139005e0088061012a016402d809300e2005c00c8eab1d82026433481cb01c2185425984c50986131c2ed80fd0bae02dc0e68d7480c3004404c81cb01c218540198d0f013612cc4ad84810122131426184c70bb63c5c00d8017016e035c07e8061022e206204dc0110cd2072c070809b1e2e2f242c982811eb6376c1ae860e8137072c070801101360d242ed810d80220264334836302b2060422a80d6813700cc0e580e100220264334861502f205d432c810d01f6176c1448d5f0336175c04d831d02c226940aa4161898617ec0e0409b8cb201740bc80991c861a8404d8155098a130c0978487073207041b6843317a20fca0aac80f0a860fca04cc033032a0692008c1cb01c21854019801101323b140ca816109660e7c0bc85d51eca176c0cf832f055d026600881cb01c2185404c84b3101e07ac1cf815502f229042ea85db01a21a8429a809a813300440e580e10c2a130c263831901320344350853504ae256c06e4257873e05e42258f6483d707ac00881cb01c21854259880f073e1ff40bc80d90baa2ecc2ed813901a21a8403e8f17013507ae0e580e10c2a00cc2348ec5032a08540b084b3101e0e7c500817902ee05d45d98a7d0bb62c3c0f58b8b0596095c40e8087109105860e584c3063204d401680dd073d00460e58615002212cc4ad84c3063210c4181802c802305840e580e10c2a0e7c5d4817902ee05d401d80110baa176c13c84c304ba02620b0c1cb01c209cc1cf87fd02f205dc0ba85db04f209ec26181610132115c56f427b81b21854407801d0272310403d85d5134a164c70782710506175c0e642798066176c2ea861506220844713813503d6203c1538bf718822c94165884f109a189c42541cb806604446d481ca84e71854259895b0986058418f84e10059058618c8161090610c414a41618972130c01684e502c1097624e8d20812312e407080330bb6130c24184c7090213140ca8f1704ba02dc04880d705120ae4130c5f90b71097625c84c3005a120c06e8318848f00cc72c809884773bd414542399dc2385c75f82b6845f12b404b41d5867a075419f42298fc21f8c5c787ea843b0e3c3f540978956025a0fdcf490f8907ce5ac87cc83cf06bc28140978982072c0ae85db094225f40e5848b097e12f43f887f3034e175c3f287df0fc61f843e687eb0ae2161c1648b8f0686025c3e441d98aba16c20aec7f102ba1fca0eac20705022c6429a412581d604920e5c4d1097a058a0dcc4d102c506de23e882a834f053c3f9419b8d0a0f92002c103000906660ea81a6820f08bc0cc40f5820e03d20c4c4911add057631187ee82a7169c3f6414f8fda18943f8412d880a247a091cda90065044626884bd013103c6191850681c3002c07086150b1e015c0ba8111098e132c078815903be12cc0ae8e188223093c26580f18bc2035a02bc05701c20444005858f099600b407881df02b21a9c0e58320822300cc005810d0b1e17842db8e850f0a0a1c6e38692821b163c2638543057a1e142db40ff8476384a05bc3b315e102762c98f171df5015e04e800b016e00cc070839f049e17840758ebf077210c402b40b78016027405b83130c42038205bc00b013a093c01980e10b1e03ac2f080b7102a0bda05bc00b013a0e7c12780ff08620a54019859f054608741dc811103c217c449b892b11ae0b9c27181290d6a2ce44ed869f064602dc13d40ff898e038204ec00b006605e404e848301c2163c30a895b01e203fc06c84351dca13ec18840ff8532288c15e85e1057239941c381d91eae385a078c25f01c1039e15b82d50bca079a070c00b0151027600580e1098e1334265802d0016038430987fd021a0272070c6171ba90376218830280af0a541818bac80233d9457d8a30801700442658449006608e4005816b01ba39c46b580571c3e032c65d828b0232164c758833f0b62329406640578016004426184c9099605cc0b58239006634fc02b8bc081bb179c00840cf89be050a02fc7d7054a0e52008c01100be13342638239005a00cc15185dd087e329406740db954e26cc269814280bf00441a9802c802308e4019800b02d6017c0658e7105163ac419f8cbb023200446b58121194a) (q (ReplayFast.packedGroup 6 0x444070843e80bf0ac458e400582fe017c0b88b41032e00cc1cf82b116c6043c15a8b4703ba27ac05a82a316e203dc17086b50d6619fc0c584d102f6002c58185db00c237640028459010e2de437188a281ef0b140bd8b0280c30a8c16b810501ee19c435b8ca705c208b45ab813d1696098c030413d83ae07740f08b4b168e0bd45ab405f82fe017c520813d02e22eca02fc03302e20e7c02f81e5897a034e2ec800a80bf065c0b8817b073e0ac414782a30126134400585eb0656139458780d3058a017a0cbc1710cf905460cb813f02a22ac20d8c179165d038e0718207048a090404681b1009907360e681e50b3e069a0f2c1cd09821f520e6c1cd0ff613043e741cd8c26073411787e6839b175426885a6839308743f041bd879616446a6834d1aa60ce20dac59104063532025c04b152e136c53d41a58c7a00320cdcd9d19f60eaa0cbcb3b028a2b0a0c7ce950065062614d82fe809f013c6ca400980121a320b1c009031d0586004876882b70024142412f801229ba091c0091495038e004827c8173002438040a98012398204ec00906f50036004800c81330024632407b801204ba033c0090dcd01960048c1a80af0024393404f80122fa2011c0090045013600480648097135c2698a78809301245c282da80930cd45844013801210d407487d0801f003c198858f0b6e16c40fb801301960a2c0b58db68027004c2278013098200242c785b1077a16dc0fb800f13360cc42ea85dd0c5e15043b78ee103ce0ffc7798be88027003c6d480970bbe00fc1ad8da9001e025c04a858f0b6e16c40fb85e10baa17743b7843b01ae0ac40098c331cda356a01fc5d50015003e12f84cb001d004e00984e31615004e04c8b2c801f0d6c188831300f6389c2ee8ed30baa0d642f084cd001208e477083831d7e0e6415c87ff11c9002602b80090c4200fa004c00f0152012c024804d009e3d0c00484c70025003e3af80330152003c6d4816080af02a4071403f8152004a00ac55f082d004e0ad87a3001f003c30480130152058a009c7b70baa13043af804b009200fc0c98056801f1ebc66686130092012c0268123009e00240c48f4309621d7c09181cb0c2a002c2ec802d0066176c19b831b001e122c0098343002a08641b080b9032e1e4404e81c70efe019c3c040158ebe18540e5800b0bb2003c00a819b07ba133c2c7856083371d7c09181cb0c2a002c2ec802d0bb60c6c24584cd0172065c3be809d0f21065e3af87830f7e02f43de40b98ebe1dc43bc80b90ee90626025804909d1048e091875e82c71ebc313879882c33a5c3d1415b8f6e18b43cc4155873623fa0a5c4930fbd048614d8bca822f1f9c08987f2814b396c05241138c561fba01cc465007104361d68dee81cb079407240ff9b2a390207dcd79125d02e60948189038e171432086870aae153c79e409d868e071c32086870aae153c3618306808312f426080410bb6027429b85391aa212bc0dc8467016e02e40c780968173003c024875b0eca1d843b38763193a2e3c7a487c8816f0f2c2c88d4d1cb62b2c7144041898212ac2338ded1bbe3b9c67985db1aa212bc05b80410bb206e4722875b0eca1d843b387c9171e1d8a05bc46719e6027429b8539031d02b63ed881b100620045c78816812f025c27640a983961d7a04ec5db016e16e43e080ad080203242d88593015203cc05c809d050e11c42ff811f1a8d03ce06480fe817316e42d885930f8202b420080b9047a0276233809c817302a42dc87c1015a0ff420080c9056e0e043b440a9895e176405440b7815a119c27640ad895e025a054c1b90ebd02762ff8da109d9026e5908b43164902662728b0c812b132c0184093848e058a048c1b51c5607bc790407382d23b52035c00b0001019e3208cbc80bf04146f882e280570b5422340179aae0342008c17302d60c4c08880010ada0004019817302d60c4c088816f02e2131c26584cd005a004400b85d500be0a9403985d5024239c42168dbd06260a8c04d80670652046421a8193015600ac2ee871c80570dfc015806b03c20794610406b875e01ac60e8b7319be2cb2035c2f90c92149c443405f8baa39c42168dbd00be01ac039c8111bc101ae1b881211ce210b404282a300d60afc0128521086a140c2a282a51896313c2938c2680bf048402f85e10bba326c19384df05bd017e15982a50629005e189861701a2203c1528c4c8023038c73880850022031c3738de100e500460488e7104923cac0d58d970bc20724008805f1d2a12ca008c5e1023e175417b40018066072c008817302d605c40b78017013a02a4000809104bd0006738808501f602b40488d5f0002039c08f8092800302446af8e71010a03ec1898d6b134a072400080c71d9215742c68dfd0c99000604a809902922d445808a6700022d22056c0911ce2021407d83131abe02b408f82f70dce2fe40f88d910bca3972056c0e703920c72054c0110396038a04ec0110396027408f80171ce20bdc2f080a8813b00446de801702e605ac18981710396167c30a80d1015a046465d809d0966203c12a40ad802e00440b581cb06020894259809d898e3752035ce711b7a28c44ea89ab13c628940698cdf0f42285c3378cbb01960a2c32e811904963944059831480cf36f418982a30136019c0a4806b135a268466f89a680d7) (ReplayFast.packedGroup 6 0x1fbc22d87bb02a9014666580510f9605446d487e70fe6026c2ed811282a704ac75d4151999a1f940a881531996058c3f3415382a6332c02887cb0fce1bfc3208d03038e1fcc30a831b066617843ee81890f99054e09587c500a21f2c10081fd0fba1f241998d0a82a3332c3f3815302a2071c3208163997a32943ef4153999a1f943f980510f9636a4095842b0fba13341b0835f0fc21f243e68613091631d437f8d03002e3512095c051031e3a543e540e599960a9206ac62d1d2a20d2041c3450536081432186ad04b6336416682d10162078457b40558c4e0bec30486a104960bec0a989a50c4e1ed43d888b50c6618c410286011a8a1afc35e86970e2a020c4a68585037e0f5c02a812b0a16096c35481e1074a02c40828dc501ca173c35a80d505cd020e2eb808281ab1aac14b8585040a06fc1eb80551af604ac28586a904b63dc40f082d901aa02c422283a51e15054e26886090bc2176c6ea411789e216044db409199961122028c117054605ec1518033199a3b1c0c187e10992332c0a987df0fce3b1c0c187e102c61fcc3f2860305461f8c3ec842b0df219040e3862d06861fb40c280a7179202442ed85010f9a01443f441858bb6047a0a9cec703061f84151861502a635440de41539996058c0a941838fca058c3f981830bb21f8a0c1c587080e332c3f3862d0fda070c6a881c882f700cc3f74163822e0a8c01985d50fdd055626687e082a333343f2413b99961f9a08bc2a30066332c3f3813b0546045c01987e308b6333430984cd0fca122c3f08d3b0bba072209dc4cb022f0a8c01985eb1996045a08ec1f91cc904062cf811d0c6a0404071411d8b3e047422481019996040208ec10109821fbc087c00b0c2904062cf843f09820b3a079c40f1431034e08084b2800704dc727800301a502962ce80a48127024c69f84688127043c0ec8311012605e4079410f812603cc299810f02f20c42087c1070bf20ada079c3170aba07642fc8d15020e0ada049c093089e043c0798093023a04ec6d4826f0c5e1f046ea858f06b232bc145410f81e6024c09d8469089e157c10b8215038a076402e813f0a1a12fc1cc4093821e024c19080e10fcd024e6d48151001e024c310831282a3043c0a840f381e6178409d82b902aa07142ea8ece81e70af46d48163062e1574108810701e63454127815c82c70af415c813b1b52058c76983111a163b842ae81d9020e345427e82f70bce05ec317822f087905ee0878dd482c70c3c234415586b60c420a8cda91ba904f609e87cc82971754267413f81d210cc054413b83ea1a4204dc7f301361f3208fc1f30fe5046e2ed85d7179d01e610980791d1209b2060c0c1125d034611780e0815b055447e4089845e022204dc3470fb902260448438812f00342dc4037806e297a044c10f04c2046c25e81f5019600342ea81d90bb60bc406b822f199612f40dc85db0bae015c21b817102e611a425f8a070fc612ec0688281134a10243f040578916184c04b8171027604fc0fa84670bae122c3098041097a032c02b811f001a33242ea85db086e0bc43e081d901ae351c503837901d20acc7b984b9037205ac23487e301123b242c987c9029602b2044c48b0c2601fc011819d03da092c7a480d102a205ec0b1809b0112296a0b1c443188e058c545417b951e312c0b1c3eb011105464ea8a33088628da09fc13f0b7214dc29c8162827f119c24584ec827b1fcc11487c8827732fc24585370a72184c0b18096821f08bc276409788ce025a081c6230f8d012e0258a988203043c25587e70206175408041118bb61f32087c4b10fe1040e31887ee82031fcc25887f1095603fa017c38f0e2600ba07fc6270fcd03de02e805b01960bca071c0950891034e0db891a8183094c49640bf82a20dba02fc35b00bd029674080a48133154c0f14093845e256a043c4c1012901b60fb800d0525018e104838a80c3176406b405f82d60c4a027cd6106e900160bd817f000a39040198ed30222017c069804e80bf05fc0028e41009e00cc0498ed30222002c2f58171054608f411b821b08260ecc125806100c62c0c5878b170276061c0c28aa504ee017a031c0051c82013c11b866908260ecc125817f006603040498ed30222002c0b8823d1d46018c1588161159a0fec03681db168e2e0c09d8ad280db0e7401b8e41043601b4081832c80db0e7401b821b159204045df80bf1a2d018e0028e41009e08dc20983b302fe00cc0498ed30222002c2f58171054608f47518bcd00c62d5c1728c0680c70014720804f047a3a8c5e6824b046e086c031810519be09dc0c38b4080c700dc1258e41043619a45cf8bd30206061c01481991a2e2fb41ce82651be60fdc65983a11869018615180051c82013c11e817f04362ecc595819b1832040c0c382b104ee30c2027c06300c20014720817f1b7e05c40bd8b4117662ea458782fd0132013c1328b8b0596227a027ce410cd200cc6df809901c605c40ac80e9009d018e0198061000a39040bf8dbf0cd201b40c18159010e044404c80a700c6166c07f83cd01c603a401140e39abe098c7524063800a39040bf8dbf00c2021c04c818302b219a403180b5990e133a031ce410cd20304075806301c502666e689a480c7018c2318098810f2dc409f8c4080c30014720817f1b7e00cc33385db02e2)))) (q (q (ReplayFast.packedGroup 6 0xe00180ac817b000c0ea40bb80063432059c00302b902be00181a68157000c11340a78006053a052c00301dd02860018130813f000c21f4099800606ca048c00315b10206001823e80f3000c5e0403b800600ea03bc003101d01d6001852280e3000c73b406d80060cfa033c00311f9018600188b280b3000c434405180061fc2027c00311b1011e001891e807b000c4ac40398006254201ac003068100be00184b28057000c047823d00e22f02014c00312a9009e69f80710d45008e00180c080373b4c76a833102d2024a00cc0031ba9005600a8f1d0bae176c2ec800319ea00c426281310032189c096890e8033248447f8911116a253420d83c10b1600ba00ac0030bb23b5424580d309663ac401885db002a000c4038d510032279c48840198b22060a00ac0071c06000c00a80fb000603e43208747003225644a2883b0b9e328200cc0030c4e067c0e340158006247c3138920800f201c001c1131b5200a4003813b0baa0144665803100b239c4095842d199a05ac0b98171099e176c00c8ddd06ca005400d89a500063b7c2188c188037016466580071ce204ac21680348033001c09d85d519963334267840702de05cc2ed817102d617ac02c8e71025610b400c801b007201446658119032602ac738808500ce0164095842d02260a8c5498b6f182e28fc5948dc90292196c61f86b3056230bc0828d8e8037011c66580071ce2021408c8067022604ec0b985db0baa3334267817100620164095842d06ca03a4011801b0005008e02c8ccb000e39c4095842d09be305200dc59d07da09b403c8b77041e0e4c0114003827617540288ccb0062005402c812b199a393c001862d158100660038ccb00a205bc09d81730bb6175466684cf02e205ac01880591ce204ac2168085007a36f473180c71ac200ac00d8019014a37842cb8599134a10740138137092212c41e1402796a22c5456d8be31502304c60a8c01004e075c27380b301e900f60038ccb00a205cc0b58031007a011c26f89b2808f001c665813b02e6176c2ea8ccd099e05c402c8e71025610b401c403d800e332c028813b02e6176c2ea8ccd099e05c40b580591ce204ac21681430073269401ac26704fe0fb2015c0c7009d001e09d85d5000e184a00acccd0fad001e30a8007199a005406c813900ea10c401c813b003a044c02c812b16f60ad42ed85ff00c2175c74d84b1019a10d4281853f00da05e400fc02b1ab50056003812b002a12c47554015805200546668007003e122c09d85db008e00d423085fb02260aec64d803d0afa05e42af8e98808f00e4003812700b201440958ccd051a26941b1800307c50056014803902763334003801f003a044c02c812b1996176c0bb8179099e356c4d280350b3a011c2ff82bb179e3b6c1db80151319011e2ce811300b20bb47168b7704e2054c2af83970af900d62eb813a8053176409d4007800e00a401a8ccb00a201dc04a812b00b20a342cd80470c2610c40ef830280ef01640484035800e00a401a804700a201dc06e8612808f044c02c80510256093c51181a2805300a401cc0e3006b332c02885d9005900a666580510016184c014812b00b2001c146824b00a201dc01c8465194a10bc2ed81a909ca039420380a7015e19cc01a80a10cb61c1402c81530256332c29e828d022601442fb8bb50bf6107c27f8bcf05220aec0838e991a9205f428e403980ee1064028402980521754665800b00a100a602c80071996112408982b1056a01640a98613086217fc2eb8c7b086a140a003c0390202175401c80470c5a001c0288ccd125e236c0948028808f184c003805102563334665882f119e248c07884b111e500e6003805900a233346658ac1126a00a659a84e516a9001e05e8101025601440898059199600a4003882f104a0354094883b00720ba2003c12b008e02f401485a30b56168472080bb04ea001c0764029820233346658150800f01441918201020217ac09586130916390404081290132282459e8a69000e1afc360868f1eda19dc11583c9078a059404f81090cb6195c359867b02162d842fe82e90315001e01a8051064604a404c820101020c142e282a1053e18e41e483c5078e027c23c865b0df6001c3478029045502f6095805100b23334665810f11a9011e076861500a2055405e804682a3248c2ea8150817b04042ed831b0c26122c028812b199a332c03085d50bb21dcc0188dc30c5a0d0c4978921017a22d20aac05900a204ac6668ccb021f20d4494893502ce329447c40ed80b2332c46a88cf020218b42ea88da81c7016466580e2809f04ac0274077825603b202cc0511996043c2ea8ccb199a17643bb811300b233346658077099d033609580cc80ef04ac0b081551dc101660898615066635446668ccb00ba01642ea85db0bb200c4051807702b60d8c0bd84ce807b332c01e40a380b201741a180a280ef332c2ec85d500ed028e4d2859302b6028a0c1cd4d15a206d20bdc5910256332c6a680df0b62058e2fb8d5a82c30cec2c8861302c2013400685ff0b6610c477a41558256055419d815b034a0632066c2ef019905561778ca5019b11b407580cd0bfd04ee0288ccb021d044e0198051822601443f185df0fe5044e09d80510fc6176408941518c5a24ba028cccb199a1f943f38613091601442ee87eb0baa) (q (ReplayFast.packedGroup 6 0x8c2af855d0972064412c8aa70802000a002c005045e00140388033001e002415884a700010026026800f0986035c0028481098a01c4263800901a200cc0108001056a03a42188435002a175c036805101f206041d980631caa04bc4c180e30bfd008600784a70009003e00280710012034401980eb0042175421880710bfe176400684cf001e03240784021800a01c406885d90bf2175407d84ce801f02ac267400980e2002475381191976001421a811680133a9c08c8cbb00660014038804d005e015400084c7098a130c15a80e9086a175c00a8085008201b41cc8063025d0016002800903963a9a002c1cb001201c4026800f0042035c00281810062133c05b80710042003c002804d01ae00240c08031099e03540008beb006f01c4053403180660024038804d175e06540a18362800b0024334800519ea0262010c0710bb20382007c0710baa0382004c071001200cc0e58021001e00962ea805e8043072c0048ee7016a17640604009839602b41cf802100161754020804d0bae325c03a80ad006603ac026839f004a01c4010800b0bb203a407e818100820d8c18482b1056a00242678031017204ec2ff832b086613940dd806680130134263800906c6175c64c887e804b00ec25c84c7098600c424d8066804302b4019839f056a01c4012803b091201542ad8109004217dc0504025839602b4019839f05620a3c14e81e100ea0ad4026800b019a00c406b803700960aa4012404b8bee0312012c14107ce0cac035804b075a0434270802500d2192c32b8d9b168219546e4841b0115033605681e5073d02b60e580ac808301c402040ad815a01c402a85d90baa046465d84cf00e203c2056c119006601c425c84c31976033402a8001056a0424010c009091210dc010855b023901d60b88005006601c4026839f056a0ac4147803b09721314261803101ae002424480a500aa05fc4ce855f058601b412185d71ca500ee0e5803a80a7051c029814d02be2ac2038c1cb00e901360e5804c80af1eac040404d809a176c005404d806601346d781cb00ad01360e5804d0bb60402026c04d0066024c069404d80ea0464038804d02da32ec0564071823232ec038813119a6034a056c1310622034a038c03305d60402026c04d0bc201c2026c033056e0214738804d197602b40d785db01ed02b601980ad06aa034e2ed8086815b04ac07340878032017e02b80890202034c070800b025a1c2a02bc5e100310146019833101f2176c1b140419d6202f201fc5ff057603b4083813a8037014402f80ff097200fc00d87e4807f021c3f1401b839a021c01f805702061f1400d87cb0ba2082c020842b0fbe322c66886f90636334c3e680ad029d040e043803f00be019408140578292044425c81cd0582052402b810b0ae6021c02f8619039a1f8c3f287e1085632441a1811f01ba15ac0a7c5d70fd5042e25c8149039a010402f82c1010e00fc30c810b0fc61f943ef87e91916173c3208cd10eaa0c6c76287c9023e1cd20a4c7ef0c46017a043c05f097a03fa02fc05f0fe501960a4803300c9008e26880868007000c011414980e60cc4080809280bb281c1cc805d14890316062809e811300cc01f84cb097a0222003cd75000d020e0418006828b191c0034047808e001a02ac055000d006e00d80068147028c0034027804e001a02bc057000d024e049800681a303440034097812e001a05bc0b7000d03de07b8006801f003c00340418082001a05ec0bd000d0006000800682873d24003413d841a001a09dc38d000d04de7bb800681c3038400341319a7e001a096c1ad000d04ae39f8006825327b4003412387aa001a08ecb27000d045e4e580068227048c003410f84be001a085c60b000d04262808006801b003400340fb99d2001a07ccf17000d03d6655800681e3353400340ef9792001a076c533000d0396297800681c716bc00340dd8b26001a06ac591000d034e2c780068167163400340af8502001a053c5b7000d02862d88006813f16e4003409b813e134404d85d50141027e3e481cb10bd026e04d80288107020c019409b80b213041be4083801e0152035c499149901560e5806a80570b7401540398bfa0472003c0070982072c05740078072132c0034039800e00c401c85d5129d00e6318803880a7051c57a814516e100a6014801880071254001403f8fc6017c22087dd00a21fcc01f87c9040a014c3e285730166029c02a87e70bb6175c04d84b70279014e10d805f0fe600fc3e485890fba0144644874f0eae1aec0298623016618942eb85db0fd61f340df8082807f017c057805f007e01443ee8f490f8a022410085730166026e02f87e50fe6014402087df0bae322c3f581170df502263f980ff00a100fe02f87f300a203fc02f80af00be1fcc3ee806500821f7c2ed85d701361fac2788581096e1f847ae803f0ea50196059805f8baa1fbc043863100a1011e04485fd05da11bc03285b8807f088c0fd40298982177c018803f0baa00a42ee8949008e131c266892b121a123c0d0403f8baa027c318803f00be0384028403f807e0142023c5df008e130448a40478baa177c0e985df008d01ce0398ed2819b033402e811901a613ac23940d3819a032c2fb85b90baa119c00340cd89d6391a033c8f300ce189c47f40c189960062056c6011b01) (ReplayFast.packedGroup 5 0x26002846d000e001404482ef000605d4092400782d6000a002c1cb010d000e0e5800519ea000c038800501ea0024019800700e6003e04385d5001717642674005801200440038009006600140058e831a5d002e0028007001200cc039804d001601c400a802f098e0d8c00789a50006048c4d98085048606ac0948561098602cc016817102de0e6403f8043015210bc0674015801e001c004803300e6005403b8025000e00240198073001600140268363134a2a9a00ac00f000e0024019807300160014038804d098e130c1b189a5005a036c70f81290911003e0038009006601cc038800500ae0002005c009000601c406e8007015e05c40b9826c801301c4070800b001200cc0038ed50baa001c0028071009a04dc01089a5005602fa004c07101c2002c01985d90011002e0388143000d00260168009000e3b5402689a506c601c40b1809e801301c40874007800a001c004800b0066072c03685d5001e005433e400f800e000c007400b800e000c005800f82e601e2005c00b0066001c00280c901763ac411d400b8012176400581cb005a003c038804d064200e404f400f839600b40198007001e000c03c824b00160014720804d05763804002811509b213940be8384801f001c0368eb10135002e00380090396008c0194009800e01b40048071010500260e58018800f000c18b81cb010e0014004824f02b239040018033062e072c038804d00160bb4177800f013e025c01c80e504d23ab404a800701460d8c05f400f83be3a344b5400b800a003a004c1cb0066001400480c71bc20ae2004c0310baa000c18b800b00e2037401881cb0066000c002804d05723a0c6f085d701863ab41354003800a01c40048003004e093a001c017006a01c401380090006001433e822f002e008e03685d50029005e004855f0aba01c465780f9002e08dc118810f004300140268363134a270200bc071001200141278233046a0512005c005009a0d8c00b83d28013000c002855f0aba002c65780890012008401b8e830571008603882310261002e2af855d00660024005806d00e2084406f81308017157c2ae807100120ae47418130801301c4053804709d600fa001c55f000a01c402680090006008401d806501f202244d2870b0046002a01dc0210aba01c401d80cb014d00ee002803b006a01b4108823b006f157401b403b804200c6002804d0e1600ca010c071004e001403880d10cf9002603880090042020c043402180320026002804d00460024019870b045e0562004c04d06120d8c103806c800700140268003001202fc783800f857200ca004c00b0007001411780530336))) (q (ReplayFast.packedGroup 4 0x2c00085430986120c00484c5011201c40028b7b0bae0ed428f800f00da0234006804d090e03e44d2806f011e0ad41ef802d02f210cc009849d16562a546188bdb1832318462a810501620112009c0110006049c0268059007a013c0908060801f072c008800b000600042a184c3005a1314243848300de00140448071009a1964755805b01f226942eb81b100ba073c752813e8003000c00580d9001200440e58005011201c4026800f0266004c0b5817902ee05d42618483090e00b4000806d017a0ad45bd89a50bae0ed403180a9013a01ec0e88379022603cc1e1815700920292000c003001e121c24180110396130c0b5800b00e2070400084330805004e262800f8006002c06c813900fa01c40098401001e000409e806c801f072c00740138006007400581cb0112004c017400b800a00440e5801500e2005c00c80d50015006600280710bf2028200bc0110396001400a85fb0396130c016800302d605e40ba81771bca0c8200ac015011234c403682b8802b00540bb8002802b00540038017005a008400c80030012013473c801e804305e40014019800a046c04440178bb2001200ac00302d6005c040800508ca006400184830029006600b806d000601c4026817902ee1bd407789a4802f0ae404440158122133a008c5d50009) (q (ReplayFast.packedGroup 2 0x40e580290bb2001c00080710396000c09a8093061a052c07a802f05560c8400080710396000c09a814b0bee03ea000c00302d6002c00180010a8600440e584c30906003c00281c108663852002c1cb0022002c00180010a86130c0168487090605e4038804d00da03e44d28b2f0022072c001817702ea) (ReplayFast.packedGroup 0 0x1b0066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22465 : (runProg 6 (evenMask 217) (s22465,get4 s22465 0) p22465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h106 h111 h118 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22465 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4857 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),Z6789,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1974 u104 104) u118 118),Z7634,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z228,Z5297,Z228,Z228⟩,⟨Z1212,Z6973,Z1212,Z1212⟩,(R u111 Z2323 111),Z3472⟩,⟨⟨(R u4 Z548 4),(R (R Z5599 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,Z7179,Z1470,Z1470⟩,(R (R (R Z2608 u113 113) u118 118) u122 122),Z3756⟩,⟨⟨(R u79 Z752 79),Z5839,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z1749 106),Z7406,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2817 53),Z4388⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5075 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,Z6825,Z1090,Z1090⟩,⟨Z2038,(R Z7676 u104 104),Z2038,Z2038⟩,(R u123 (R u111 Z3256 111) 123)⟩,⟨⟨(R Z306 u15 15),Z5424,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1254 57),(R Z7047 u104 104),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u106 Z2375 106),Z3550⟩,⟨⟨(R u68 Z590 68),(R (R Z5624 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1507,(R Z7251 u104 104),Z1507,Z1507⟩,Z2678,Z3809⟩,⟨⟨Z875,Z6714,Z875,Z875⟩,⟨(R u4 Z1825 4),Z7444,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u64 Z2868 64),(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5174,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1124 u118 118),Z6852,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2189,Z7737,Z2189,Z2189⟩,Z3337⟩,⟨⟨(R u68 Z361 68),Z5492,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1341,Z7072,Z1341,Z1341⟩,(R u111 (R u79 Z2437 79) 111),Z3595⟩,⟨⟨Z656,(R (R Z5640 u32 32) u96 96),Z656,Z656⟩,⟨(R (R Z1552 u78 78) u96 96),Z7303,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2716,Z3875⟩,⟨⟨Z938,Z6739,Z938,Z938⟩,⟨(R u53 Z1874 53),(R Z7477 u104 104),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2926 57),Z4656⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5241 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1160,Z6917,Z1160,Z1160⟩,⟨(R u106 Z2269 106),Z7792,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3412⟩,⟨⟨Z446,Z5565,Z446,Z446⟩,⟨(R Z1415 u32 32),Z7116,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2472,Z3682⟩,⟨⟨Z672,Z5691,Z672,Z672⟩,⟨(R u79 Z1599 79),(R Z7347 u104 104),(R u79 Z1599 79),(R u79 Z1599 79)⟩,(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u125 125),(R Z4008 u78 78)⟩,⟨⟨(R u4 Z987 4),Z6768,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1929,Z7567,Z1929,Z1929⟩,(R u123 (R u121 Z3038 121) 123),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4884 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),Z6798,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,Z7641,Z1984,Z1984⟩,Z3158⟩,⟨⟨Z250,(R (R Z5340 u32 32) u96 96),Z250,Z250⟩,⟨Z1224,Z6992,Z1224,Z1224⟩,(R (R Z2346 u105 105) u125 125),Z3503⟩,⟨⟨(R u4 Z557 4),(R (R Z5603 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1475,Z7193,Z1475,Z1475⟩,(R Z2635 u59 59),Z3778⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5849,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1761,(R Z7417 u104 104),Z1761,Z1761⟩,(R u53 Z2821 53),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5116 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1100,Z6832,Z1100,Z1100⟩,⟨Z2056,Z7692,Z2056,Z2056⟩,(R u64 Z3269 64)⟩,⟨⟨Z330,(R (R Z5435 u32 32) u96 96),Z330,Z330⟩,⟨Z1308,Z7055,Z1308,Z1308⟩,(R u106 Z2380 106),Z3574⟩,⟨⟨Z609,(R (R Z5628 u32 32) u96 96),Z609,Z609⟩,⟨Z1517,Z7260,Z1517,Z1517⟩,Z2692,Z3830⟩,⟨⟨Z885,Z6720,Z885,Z885⟩,⟨(R u4 Z1833 4),Z7449,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2878,(R (R Z4461 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5210,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1128 u118 118),(R Z6870 u104 104),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2212 u47 47) u59 59),Z7750,(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,Z3352⟩,⟨⟨(R u68 Z372 68),(R (R Z5510 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1355,Z7078,Z1355,Z1355⟩,(R u111 (R u79 Z2445 79) 111),Z3610⟩,⟨⟨Z660,(R (R Z5644 u32 32) u96 96),Z660,Z660⟩,⟨Z1568,Z7323,Z1568,Z1568⟩,(R u53 Z2724 53),Z3879⟩,⟨⟨Z964,Z6744,Z964,Z964⟩,⟨(R u53 Z1891 53),Z7492,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2947 57),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5245 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1177,(R Z6926 u104 104),Z1177,Z1177⟩,⟨(R u106 Z2281 106),(R Z7806 u104 104),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3420⟩,⟨⟨(R u106 Z476 106),Z5576,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1423,Z7128,Z1423,Z1423⟩,(R u111 Z2484 111),Z3691⟩,⟨⟨(R u79 Z734 79),Z5734,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1692 65),Z7357,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2757 53),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),Z6774,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z7579,Z1937,Z1937⟩,(R u123 Z3050 123),(R (R (R Z4832 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4889 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R Z6812 u104 104),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u111 Z2014 111),Z7648,(R u111 Z2014 111),(R u111 Z2014 111)⟩,Z3183⟩,⟨⟨(R Z276 u78 78),(R (R Z5345 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1233 u96 96),Z6997,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2352,Z3533⟩,⟨⟨(R u4 Z564 4),(R (R Z5607 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1495 u89 89) u125 125),Z7205,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R Z2662 u113 113),Z3786⟩,⟨⟨(R u79 Z793 79),Z5859,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1792,(R Z7428 u104 104),Z1792,Z1792⟩,(R u117 Z2835 117),(R (R Z4440 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5121 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1104,Z6839,Z1104,Z1104⟩,⟨(R u106 Z2175 106),Z7701,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u4 Z340 4),(R (R Z5440 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1326,Z7059,Z1326,Z1326⟩,(R u106 Z2391 106),Z3582⟩,⟨⟨(R u79 Z639 79),(R (R Z5632 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1531,(R Z7281 u104 104),Z1531,Z1531⟩,Z2698,Z3840⟩,⟨⟨Z901,Z6727,Z901,Z901⟩,⟨(R u4 Z1838 4),Z7456,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R Z4465 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5222 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1137,Z6890,Z1137,Z1137⟩,⟨(R u123 Z2223 123),Z7759,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3359⟩,⟨⟨(R u1 Z392 1),(R (R Z5515 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1367 u59 59),Z7087,(R Z1367 u59 59),(R Z1367 u59 59)⟩,Z2454,Z3637⟩,⟨⟨Z664,(R (R Z5648 u32 32) u96 96),Z664,Z664⟩,⟨(R (R Z1578 u15 15) u32 32),Z7334,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,(R u53 Z2729 53),Z3883⟩,⟨⟨Z969,Z6751,Z969,Z969⟩,⟨(R u117 Z1907 117),Z7512,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2953 57),(R Z4804 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5261,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1181,Z6935,Z1181,Z1181⟩,⟨Z2287,(R Z7835 u104 104),Z2287,Z2287⟩,Z3428⟩,⟨⟨(R Z514 u15 15),(R (R Z5590 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1441 u96 96),(R Z7139 u104 104),(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3725⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z5800,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1718,Z7366,Z1718,Z1718⟩,(R u53 Z2761 53),Z4316⟩,⟨⟨(R u68 Z1010 68),Z6780,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1948,Z7588,Z1948,Z1948⟩,(R u64 Z3071 64),(R (R (R Z4836 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4898 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,Z6820,Z1070,Z1070⟩,⟨Z2031,Z7656,Z2031,Z2031⟩,Z3211⟩,⟨⟨Z291,(R (R Z5350 u32 32) u96 96),Z291,Z291⟩,⟨(R u57 Z1245 57),(R Z7023 u104 104),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2362,Z3543⟩,⟨⟨(R u68 Z583 68),(R (R Z5620 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z7242 u104 104),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2671,Z3801⟩,⟨⟨(R u65 Z843 65),Z6493,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,Z7435,Z1816,Z1816⟩,(R u117 Z2845 117),(R (R Z4444 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5125 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1113,Z6844,Z1113,Z1113⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),Z7723,(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,Z3317⟩,⟨⟨(R u4 Z347 4),Z5463,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1337 u89 89) u122 122),Z7066,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R u111 (R u79 Z2431 79) 111),Z3589⟩,⟨⟨(R Z650 u78 78),(R (R Z5636 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1547 u78 78) u96 96),Z7297,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2710,Z3866⟩,⟨⟨Z914,Z6735,Z914,Z914⟩,⟨(R u68 Z1859 68),Z7463,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R (R Z2911 u104 104) u118 118) u128 128),Z4528⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5236 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1151,Z6902,Z1151,Z1151⟩,⟨Z2247,(R Z7782 u104 104),Z2247,Z2247⟩,Z3384⟩,⟨⟨(R u65 Z418 65),(R (R Z5519 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1397,Z7103,Z1397,Z1397⟩,(R u64 Z2468 64),Z3672⟩,⟨⟨Z668,(R (R Z5652 u32 32) u96 96),Z668,Z668⟩,⟨Z1594,Z7341,Z1594,Z1594⟩,(R u53 Z2736 53),Z3892⟩,⟨⟨(R u4 Z980 4),Z6760,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),Z7527,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u123 (R u121 Z3028 121) 123),(R Z4809 u78 78)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5292,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1207 u32 32),(R Z6940 u104 104),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R Z2318 u47 47),Z3458⟩,⟨⟨(R u79 Z525 79),(R (R Z5594 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1446 u96 96),(R Z7159 u104 104),(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2582,Z3737⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z5822,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u106 Z1740 106),Z7388,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u53 Z2807 53),Z4368⟩,⟨⟨(R u68 Z1016 68),Z6784,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1959,(R Z7599 u104 104),Z1959,Z1959⟩,(R u123 Z3087 123),(R Z4842 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4874 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1033 53),Z6791,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1975 u118 118),(R Z7637 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z237,Z5306,Z237,Z237⟩,⟨Z1215,(R Z6976 u104 104),Z1215,Z1215⟩,(R u111 Z2325 111),Z3475⟩,⟨⟨(R u4 Z551 4),(R (R Z5600 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,Z7184,Z1471,Z1471⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),Z3763⟩,⟨⟨Z758,Z5841,Z758,Z758⟩,⟨Z1750,Z7407,Z1750,Z1750⟩,(R u53 Z2818 53),Z4420⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5089 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z6827,Z1095,Z1095⟩,⟨Z2044,Z7683,Z2044,Z2044⟩,(R u64 Z3265 64)⟩,⟨⟨(R u79 Z315 79),(R (R Z5431 u32 32) u96 96),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1288,Z7048,Z1288,Z1288⟩,Z2376,Z3563⟩,⟨⟨(R u68 Z592 68),(R (R Z5625 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1508,Z7252,Z1508,Z1508⟩,Z2679,Z3823⟩,⟨⟨Z877,Z6715,Z877,Z877⟩,⟨(R u4 Z1827 4),Z7446,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u64 Z2874 64),(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5177,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1125 u118 118),(R Z6857 u104 104),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2198,Z7739,Z2198,Z2198⟩,Z3339⟩,⟨⟨(R u68 Z365 68),Z5493,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1346,Z7073,Z1346,Z1346⟩,(R u111 (R u79 Z2440 79) 111),Z3596⟩,⟨⟨Z657,(R (R Z5641 u32 32) u96 96),Z657,Z657⟩,⟨Z1553,Z7305,Z1553,Z1553⟩,Z2717,Z3876⟩,⟨⟨Z954,Z6740,Z954,Z954⟩,⟨(R u53 Z1879 53),Z7479,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2927 57),Z4672⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5242 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1161,Z6920,Z1161,Z1161⟩,⟨(R u106 Z2270 106),Z7799,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3413⟩,⟨⟨Z452,Z5568,Z452,Z452⟩,⟨(R Z1417 u32 32),Z7118,(R Z1417 u32 32),(R Z1417 u32 32)⟩,(R u64 Z2473 64),Z3683⟩,⟨⟨Z676,Z5692,Z676,Z676⟩,⟨(R Z1601 u96 96),Z7349,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u53 Z2754 53),(R Z4016 u78 78)⟩,⟨⟨(R u4 Z989 4),Z6769,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1931,Z7569,Z1931,Z1931⟩,(R u123 (R u121 Z3039 121) 123),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4885 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),Z6799,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1998 u47 47),Z7643,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u64 Z3170 64)⟩,⟨⟨Z251,(R (R Z5341 u32 32) u96 96),Z251,Z251⟩,⟨(R Z1229 u96 96),Z6994,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2348,Z3527⟩,⟨⟨(R u4 Z560 4),(R (R Z5604 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1476,(R Z7196 u104 104),Z1476,Z1476⟩,(R Z2639 u59 59),Z3780⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5852,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1765,Z7419,Z1765,Z1765⟩,(R u53 Z2822 53),(R (R Z4435 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5118 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1101,(R Z6833 u104 104),Z1101,Z1101⟩,⟨(R u57 Z2095 57),Z7693,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 Z3270 64)⟩,⟨⟨Z334,(R (R Z5436 u32 32) u96 96),Z334,Z334⟩,⟨Z1310,Z7056,Z1310,Z1310⟩,(R u106 Z2385 106),Z3575⟩,⟨⟨(R Z620 u15 15),(R (R Z5629 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1518,Z7261,Z1518,Z1518⟩,Z2693,Z3833⟩,⟨⟨Z895,Z6721,Z895,Z895⟩,⟨(R u4 Z1834 4),Z7453,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u64 Z2879 64),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5215,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,(R Z6872 u104 104),Z1129,Z1129⟩,⟨(R (R Z2215 u47 47) u59 59),(R Z7754 u104 104),(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,Z3353⟩,⟨⟨(R u68 Z377 68),(R (R Z5512 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1358,Z7080,Z1358,Z1358⟩,(R u111 (R u79 Z2446 79) 111),Z3611⟩,⟨⟨Z661,(R (R Z5645 u32 32) u96 96),Z661,Z661⟩,⟨Z1571,Z7328,Z1571,Z1571⟩,(R u53 Z2725 53),Z3880⟩,⟨⟨Z966,Z6746,Z966,Z966⟩,⟨(R u117 Z1900 117),(R Z7506 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2948 57),(R (R (R Z4786 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5246 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1178,Z6927,Z1178,Z1178⟩,⟨(R u106 Z2282 106),Z7810,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3422⟩,⟨⟨(R u106 Z482 106),Z5585,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1424,(R Z7131 u104 104),Z1424,Z1424⟩,(R u111 Z2487 111),Z3692⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z5746,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u65 Z1698 65),Z7358,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2758 53),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),Z6775,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1939,(R Z7582 u104 104),Z1939,Z1939⟩,Z3052,(R (R (R Z4833 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4891 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),Z6814,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u111 Z2018 111),Z7653,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨(R Z279 u78 78),(R (R Z5347 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1234 u96 96),Z7004,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2356,Z3534⟩,⟨⟨(R u4 Z566 4),(R (R Z5617 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z7221 u104 104),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2666,Z3787⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5861,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1803,Z7430,Z1803,Z1803⟩,(R u117 Z2836 117),(R (R Z4441 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5122 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,Z6841,Z1105,Z1105⟩,⟨(R u106 Z2177 106),(R Z7718 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u4 Z341 4),(R (R Z5441 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1328,(R Z7062 u104 104),Z1328,Z1328⟩,(R Z2398 u78 78),Z3583⟩,⟨⟨(R u79 Z640 79),(R (R Z5633 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1533,Z7294,Z1533,Z1533⟩,Z2703,Z3854⟩,⟨⟨Z908,Z6732,Z908,Z908⟩,⟨(R u68 Z1848 68),Z7457,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z2907 u118 118) u128 128),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5228,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1141,(R Z6895 u104 104),Z1141,Z1141⟩,⟨(R u123 (R u111 Z2232 111) 123),Z7764,(R u123 (R u111 Z2232 111) 123),(R u123 (R u111 Z2232 111) 123)⟩,Z3373⟩,⟨⟨(R u1 Z398 1),(R (R Z5516 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u123 Z1387 123),Z7091,(R u123 Z1387 123),(R u123 Z1387 123)⟩,Z2465,Z3639⟩,⟨⟨Z665,(R (R Z5649 u32 32) u96 96),Z665,Z665⟩,⟨Z1590,Z7335,Z1590,Z1590⟩,(R u53 Z2731 53),Z3884⟩,⟨⟨(R u4 Z973 4),Z6753,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),Z7518,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2955 57),(R Z4805 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5266,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,Z6937,Z1182,Z1182⟩,⟨Z2293,(R Z7838 u104 104),Z2293,Z2293⟩,Z3441⟩,⟨⟨(R Z515 u15 15),(R (R Z5591 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1442 u96 96),Z7140,(R Z1442 u96 96),(R Z1442 u96 96)⟩,Z2560,Z3729⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z5801,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1724,(R Z7383 u104 104),Z1724,Z1724⟩,(R u53 Z2762 53),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R u68 Z1012 68),Z6781,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1949,(R Z7591 u104 104),Z1949,Z1949⟩,Z3072,(R (R (R Z4837 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4903 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z6821,Z1076,Z1076⟩,⟨Z2032,Z7658,Z2032,Z2032⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z302 u15 15),(R (R Z5351 u32 32) u96 96),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1248 57),Z7027,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2363,Z3545⟩,⟨⟨(R u68 Z586 68),(R (R Z5621 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,Z7243,Z1500,Z1500⟩,Z2672,Z3803⟩,⟨⟨(R u65 Z849 65),Z6513,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z7438 u104 104),Z1817,Z1817⟩,(R u117 Z2847 117),(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5126 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z6848,Z1114,Z1114⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z7733,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3319⟩,⟨⟨(R u4 Z351 4),Z5487,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1338 u89 89) u122 122),Z7069,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,(R u111 Z2432 111),Z3591⟩,⟨⟨Z653,(R (R Z5637 u32 32) u96 96),Z653,Z653⟩,⟨(R Z1548 u96 96),Z7298,(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2713,Z3868⟩,⟨⟨Z916,Z6736,Z916,Z916⟩,⟨(R u68 Z1860 68),Z7464,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2916 57),Z4596⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5238 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1155,Z6907,Z1155,Z1155⟩,⟨Z2248,(R Z7783 u104 104),Z2248,Z2248⟩,Z3385⟩,⟨⟨(R u65 Z424 65),(R (R Z5520 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,Z7109,Z1398,Z1398⟩,Z2469,Z3674⟩,⟨⟨Z669,Z5680,Z669,Z669⟩,⟨(R u79 Z1595 79),Z7343,(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u117 Z2744 117),(R Z3992 u78 78)⟩,⟨⟨(R u4 Z982 4),Z6764,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),Z7535,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u123 (R u121 Z3029 121) 123),(R Z4811 u78 78)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5293,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1208 u32 32),Z6941,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R Z2319 u47 47),Z3469⟩,⟨⟨(R u79 Z531 79),(R (R Z5595 u32 32) u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1447,(R Z7161 u104 104),Z1447,Z1447⟩,Z2585,Z3738⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z5831,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u106 Z1743 106),Z7398,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2808 53),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z1023,Z6785,Z1023,Z1023⟩,⟨Z1968,Z7600,Z1968,Z1968⟩,(R u123 Z3088 123),(R Z4847 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4876 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),Z6793,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1976 u104 104) u118 118),Z7638,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z243,Z5320,Z243,Z243⟩,⟨Z1218,Z6980,Z1218,Z1218⟩,Z2330,Z3489⟩,⟨⟨(R u4 Z554 4),(R (R Z5601 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,Z7189,Z1472,Z1472⟩,Z2613,Z3775⟩,⟨⟨Z771,Z5846,Z771,Z771⟩,⟨(R u106 Z1752 106),Z7412,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u53 Z2819 53),(R (R Z4422 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5102 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1097,Z6829,Z1097,Z1097⟩,⟨Z2053,Z7688,Z2053,Z2053⟩,(R u64 Z3266 64)⟩,⟨⟨Z323,(R (R Z5432 u32 32) u96 96),Z323,Z323⟩,⟨Z1296,Z7049,Z1296,Z1296⟩,Z2377,Z3566⟩,⟨⟨Z595,(R (R Z5626 u32 32) u96 96),Z595,Z595⟩,⟨Z1509,Z7253,Z1509,Z1509⟩,Z2683,Z3827⟩,⟨⟨Z879,Z6716,Z879,Z879⟩,⟨(R u4 Z1828 4),(R Z7447 u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u64 Z2876 64),(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5195 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1126 u118 118),Z6861,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2204,Z7744,Z2204,Z2204⟩,Z3341⟩,⟨⟨(R u68 Z366 68),Z5498,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1347,(R Z7076 u104 104),Z1347,Z1347⟩,(R u111 (R u79 Z2442 79) 111),Z3606⟩,⟨⟨Z658,(R (R Z5642 u32 32) u96 96),Z658,Z658⟩,⟨Z1564,Z7307,Z1564,Z1564⟩,Z2718,Z3877⟩,⟨⟨Z956,(R Z6742 u104 104),Z956,Z956⟩,⟨(R u53 Z1885 53),Z7489,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2928 57),(R (R (R Z4755 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5243 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1174,Z6921,Z1174,Z1174⟩,⟨(R u106 Z2271 106),Z7801,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3415⟩,⟨⟨(R Z462 u42 42),Z5570,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1418,Z7119,Z1418,Z1418⟩,(R u64 Z2474 64),Z3684⟩,⟨⟨Z677,Z5704,Z677,Z677⟩,⟨(R u1 Z1663 1),Z7353,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2755 53),(R Z4032 u78 78)⟩,⟨⟨(R u4 Z990 4),Z6770,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1933,Z7576,Z1933,Z1933⟩,(R u123 (R u121 Z3040 121) 123),(R (R (R Z4830 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4887 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1059 117),Z6801,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2001 u47 47),(R Z7646 u104 104),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u64 Z3171 64)⟩,⟨⟨Z270,(R (R Z5343 u32 32) u96 96),Z270,Z270⟩,⟨(R Z1230 u96 96),(R Z6995 u104 104),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2350,Z3530⟩,⟨⟨(R u4 Z561 4),(R (R Z5605 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1481,Z7197,Z1481,Z1481⟩,(R u123 Z2647 123),Z3783⟩,⟨⟨(R Z784 u32 32),Z5854,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1777,Z7424,Z1777,Z1777⟩,(R u117 Z2833 117),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5119 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1102,Z6834,Z1102,Z1102⟩,⟨(R u57 Z2100 57),(R Z7699 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u4 Z335 4),(R (R Z5438 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,Z7057,Z1311,Z1311⟩,(R u106 Z2386 106),Z3579⟩,⟨⟨(R u79 Z637 79),(R (R Z5630 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1519,(R Z7278 u104 104),Z1519,Z1519⟩,Z2694,Z3835⟩,⟨⟨Z897,Z6722,Z897,Z897⟩,⟨(R u4 Z1836 4),Z7454,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2882,(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5220,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1134,Z6874,Z1134,Z1134⟩,⟨(R u111 Z2220 111),(R Z7755 u104 104),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3355⟩,⟨⟨Z387,(R (R Z5513 u32 32) u96 96),Z387,Z387⟩,⟨(R Z1363 u59 59),Z7082,(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R u111 (R u79 Z2447 79) 111),Z3613⟩,⟨⟨Z662,(R (R Z5646 u32 32) u96 96),Z662,Z662⟩,⟨(R (R Z1574 u15 15) u32 32),Z7332,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,(R u53 Z2726 53),Z3881⟩,⟨⟨Z967,Z6748,Z967,Z967⟩,⟨(R u117 Z1903 117),Z7508,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2950 57),(R (R (R Z4800 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5247,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1179,Z6932,Z1179,Z1179⟩,⟨(R u106 Z2284 106),(R Z7821 u104 104),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3425⟩,⟨⟨(R Z487 u78 78),(R (R Z5587 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1435,Z7133,Z1435,Z1435⟩,(R (R Z2506 u104 104) u128 128),Z3694⟩,⟨⟨(R u79 Z737 79),Z5794,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z7364 u104 104),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u53 Z2759 53),Z4228⟩,⟨⟨(R u68 Z1006 68),Z6777,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,Z7584,Z1942,Z1942⟩,(R u64 Z3069 64),(R (R (R Z4834 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4895 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),Z6818,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2023 111),(R Z7654 u104 104),(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨(R Z280 u78 78),(R (R Z5348 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1239 57),Z7005,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2357,Z3536⟩,⟨⟨(R u68 Z574 68),(R (R Z5618 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1497 u125 125),Z7229,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2667,Z3789⟩,⟨⟨(R u1 Z817 1),Z5867,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1813,Z7432,Z1813,Z1813⟩,(R u117 Z2843 117),(R (R Z4442 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5123 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,(R Z6842 u104 104),Z1108,Z1108⟩,⟨(R u106 Z2180 106),(R Z7719 u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u4 Z345 4),(R (R Z5442 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1331,Z7063,Z1331,Z1331⟩,(R u111 Z2428 111),Z3585⟩,⟨⟨(R u79 Z641 79),(R (R Z5634 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1535,Z7295,Z1535,Z1535⟩,Z2704,Z3860⟩,⟨⟨Z911,Z6733,Z911,Z911⟩,⟨(R u68 Z1853 68),Z7459,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R Z2908 u104 104) u118 118),(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5234,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1143,Z6897,Z1143,Z1143⟩,⟨(R u123 (R u111 Z2234 111) 123),Z7772,(R u123 (R u111 Z2234 111) 123),(R u123 (R u111 Z2234 111) 123)⟩,Z3375⟩,⟨⟨(R u1 Z402 1),(R (R Z5517 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1388 u89 89),Z7098,(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R u64 Z2466 64),Z3641⟩,⟨⟨Z666,(R (R Z5650 u32 32) u96 96),Z666,Z666⟩,⟨(R u79 Z1591 79),(R Z7337 u104 104),(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u53 Z2732 53),Z3885⟩,⟨⟨(R u4 Z976 4),Z6754,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1911 117),Z7520,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u123 (R u121 Z3026 121) 123),(R Z4806 u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5290,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1186,Z6938,Z1186,Z1186⟩,Z2295,Z3451⟩,⟨⟨Z517,(R (R Z5592 u32 32) u96 96),Z517,Z517⟩,⟨(R Z1443 u96 96),Z7141,(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2576,Z3733⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5819,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R Z1736 u42 42),(R Z7384 u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2763 53),Z4340⟩,⟨⟨(R u68 Z1013 68),Z6782,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1955,Z7592,Z1955,Z1955⟩,(R Z3076 u59 59),(R Z4838 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5058,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R Z6823 u104 104),Z1082,Z1082⟩,⟨Z2033,(R Z7673 u104 104),Z2033,Z2033⟩,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R Z303 u15 15),Z5399,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1251 57),Z7038,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2364,Z3547⟩,⟨⟨(R u68 Z587 68),(R (R Z5622 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1505,Z7244,Z1505,Z1505⟩,Z2673,Z3806⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z6517,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1818,Z7439,Z1818,Z1818⟩,(R u117 Z2848 117),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5141,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,(R Z6850 u104 104),Z1116,Z1116⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z7734,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,Z3321⟩,⟨⟨(R u4 Z352 4),Z5488,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1339 u89 89) u122 122),Z7070,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R u111 (R u79 Z2434 79) 111),Z3593⟩,⟨⟨Z654,(R (R Z5638 u32 32) u96 96),Z654,Z654⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7301 u104 104),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2714,Z3873⟩,⟨⟨Z917,Z6737,Z917,Z917⟩,⟨(R u68 Z1864 68),(R Z7474 u104 104),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2917 57),Z4620⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5239 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1156,Z6910,Z1156,Z1156⟩,⟨Z2259,(R Z7785 u104 104),Z2259,Z2259⟩,Z3386⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z5541,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1404,(R Z7112 u104 104),Z1404,Z1404⟩,(R u64 Z2470 64),Z3675⟩,⟨⟨Z670,Z5685,Z670,Z670⟩,⟨(R u79 Z1596 79),Z7344,(R u79 Z1596 79),(R u79 Z1596 79)⟩,(R u117 Z2745 117),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z984 4),Z6766,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1919,(R Z7552 u104 104),Z1919,Z1919⟩,(R u123 (R u121 Z3036 121) 123),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5294,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1209,Z6942,Z1209,Z1209⟩,Z2320,Z3470⟩,⟨⟨Z543,(R (R Z5596 u32 32) u96 96),Z543,Z543⟩,⟨Z1450,Z7173,Z1450,Z1450⟩,Z2602,Z3739⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z5837,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1744,Z7404,Z1744,Z1744⟩,(R u53 Z2809 53),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),(R Z6787 u104 104),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1971 u104 104) u118 118),Z7601,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3098,(R Z4852 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4881 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1053 117),Z6796,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z7639,Z1977,Z1977⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z248,Z5324,Z248,Z248⟩,⟨Z1221,Z6982,Z1221,Z1221⟩,(R u111 Z2336 111),Z3501⟩,⟨⟨(R u4 Z555 4),(R (R Z5602 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,Z7191,Z1473,Z1473⟩,(R Z2634 u59 59),Z3776⟩,⟨⟨Z773,Z5848,Z773,Z773⟩,⟨(R u106 Z1755 106),Z7414,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2820 53),(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5115 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,Z6830,Z1098,Z1098⟩,⟨Z2055,(R Z7691 u104 104),Z2055,Z2055⟩,(R u64 Z3267 64)⟩,⟨⟨(R u79 Z327 79),(R (R Z5434 u32 32) u96 96),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1302,Z7053,Z1302,Z1302⟩,(R u106 Z2379 106),Z3568⟩,⟨⟨Z599,(R (R Z5627 u32 32) u96 96),Z599,Z599⟩,⟨Z1510,(R Z7259 u104 104),Z1510,Z1510⟩,Z2684,Z3829⟩,⟨⟨Z882,Z6719,Z882,Z882⟩,⟨(R u4 Z1831 4),Z7448,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u64 Z2877 64),(R (R Z4459 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5209 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1127 u118 118),(R Z6869 u104 104),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2210 u47 47) u59 59),(R Z7748 u104 104),(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,Z3351⟩,⟨⟨(R u68 Z371 68),(R (R Z5509 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1349,Z7077,Z1349,Z1349⟩,(R u111 (R u79 Z2443 79) 111),Z3609⟩,⟨⟨Z659,(R (R Z5643 u32 32) u96 96),Z659,Z659⟩,⟨Z1566,Z7316,Z1566,Z1566⟩,(R u53 Z2721 53),Z3878⟩,⟨⟨Z961,Z6743,Z961,Z961⟩,⟨(R u53 Z1888 53),Z7491,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R (R u57 Z2929 57) u59 59),(R Z4765 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5244 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1176,Z6923,Z1176,Z1176⟩,⟨(R u106 Z2280 106),(R Z7803 u104 104),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3417⟩,⟨⟨(R Z464 u42 42),Z5571,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1420 u32 32),(R Z7122 u104 104),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u111 Z2481 111),Z3690⟩,⟨⟨Z678,Z5725,Z678,Z678⟩,⟨(R u65 Z1689 65),(R Z7356 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2756 53),(R Z4048 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z6773 u104 104),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1935,Z7578,Z1935,Z1935⟩,(R u123 (R u121 Z3041 121) 123),(R (R (R Z4831 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4888 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),Z6809,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2003 u47 47),Z7647,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z275 u78 78),(R (R Z5344 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1232 u96 96),Z6996,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2351,Z3531⟩,⟨⟨(R u4 Z563 4),(R (R Z5606 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1487,Z7198,Z1487,Z1487⟩,(R u123 Z2659 123),Z3784⟩,⟨⟨(R u79 Z791 79),Z5856,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1782,Z7425,Z1782,Z1782⟩,(R u117 Z2834 117),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5120 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1103,Z6835,Z1103,Z1103⟩,⟨(R u106 Z2173 106),Z7700,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u4 Z339 4),(R (R Z5439 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1325,Z7058,Z1325,Z1325⟩,Z2388,Z3581⟩,⟨⟨(R u79 Z638 79),(R (R Z5631 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1520,(R Z7279 u104 104),Z1520,Z1520⟩,Z2697,Z3837⟩,⟨⟨Z899,(R Z6725 u104 104),Z899,Z899⟩,⟨(R u4 Z1837 4),(R Z7455 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2892,(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5221,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1135,Z6886,Z1135,Z1135⟩,⟨(R u123 (R u111 Z2221 111) 123),(R Z7757 u104 104),(R u123 (R u111 Z2221 111) 123),(R u123 (R u111 Z2221 111) 123)⟩,Z3357⟩,⟨⟨(R u1 Z389 1),(R (R Z5514 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u59 59),Z7085,(R Z1365 u59 59),(R Z1365 u59 59)⟩,(R u111 Z2448 111),Z3620⟩,⟨⟨Z663,(R (R Z5647 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1577 u15 15) u32 32),Z7333,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,(R u53 Z2728 53),Z3882⟩,⟨⟨Z968,Z6749,Z968,Z968⟩,⟨(R u117 Z1905 117),Z7510,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2951 57),(R Z4802 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5251,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1180,Z6934,Z1180,Z1180⟩,⟨Z2285,(R Z7833 u104 104),Z2285,Z2285⟩,Z3427⟩,⟨⟨Z493,(R (R Z5589 u32 32) u96 96),Z493,Z493⟩,⟨Z1436,Z7137,Z1436,Z1436⟩,(R u57 (R u53 Z2512 53) 57),Z3719⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z5798,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1712,Z7365,Z1712,Z1712⟩,(R u53 Z2760 53),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),Z6779,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1945,Z7586,Z1945,Z1945⟩,(R u64 Z3070 64),(R (R (R Z4835 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4896 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),Z6819,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2026 u104 104),Z7655,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R (R (R Z3208 u118 118) u125 125) u128 128)⟩,⟨⟨Z281,(R (R Z5349 u32 32) u96 96),Z281,Z281⟩,⟨(R u57 Z1242 57),(R Z7022 u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2358,Z3540⟩,⟨⟨(R u68 Z581 68),(R (R Z5619 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7234,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2668,Z3799⟩,⟨⟨(R u65 Z840 65),Z6453,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z7434,Z1815,Z1815⟩,(R u117 Z2844 117),(R (R Z4443 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5124 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1110,Z6843,Z1110,Z1110⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R Z7721 u104 104),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,(R u64 (R Z3290 u32 32) 64)⟩,⟨⟨(R u4 Z346 4),Z5452,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1336 u89 89) u122 122),Z7064,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R u111 Z2429 111),Z3586⟩,⟨⟨Z644,(R (R Z5635 u32 32) u96 96),Z644,Z644⟩,⟨Z1544,Z7296,Z1544,Z1544⟩,Z2709,Z3861⟩,⟨⟨Z913,Z6734,Z913,Z913⟩,⟨(R u68 Z1854 68),(R Z7462 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R (R Z2909 u104 104) u118 118) u128 128),(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5235 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1146,Z6901,Z1146,Z1146⟩,⟨Z2242,Z7778,Z2242,Z2242⟩,Z3382⟩,⟨⟨(R u65 Z415 65),(R (R Z5518 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,(R Z7101 u104 104),Z1394,Z1394⟩,Z2467,Z3671⟩,⟨⟨Z667,(R (R Z5651 u32 32) u96 96),Z667,Z667⟩,⟨(R u79 Z1593 79),Z7339,(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u53 Z2735 53),Z3886⟩,⟨⟨(R u4 Z978 4),Z6755,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1913 117),Z7522,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u123 (R u121 Z3027 121) 123),(R Z4808 u78 78)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5291,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1203 u32 32),Z6939,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2316 u47 47),Z3456⟩,⟨⟨(R Z518 u15 15),(R (R Z5593 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1445 u96 96),(R Z7158 u104 104),(R Z1445 u96 96),(R Z1445 u96 96)⟩,Z2581,Z3735⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5821,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R Z1738 u42 42),(R Z7386 u104 104),(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2806,Z4344⟩,⟨⟨(R u68 Z1015 68),Z6783,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z7593,Z1957,Z1957⟩,(R u123 Z3086 123),(R Z4841 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5060 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z6824,Z1088,Z1088⟩,⟨Z2034,(R Z7674 u104 104),Z2034,Z2034⟩,(R u123 (R u111 Z3254 111) 123)⟩,⟨⟨Z304,(R (R Z5418 u32 32) u96 96),Z304,Z304⟩,⟨(R u57 Z1253 57),Z7042,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2368,Z3548⟩,⟨⟨(R u68 Z589 68),(R (R Z5623 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1506,Z7248,Z1506,Z1506⟩,Z2677,Z3808⟩,⟨⟨Z864,Z6713,Z864,Z864⟩,⟨(R u4 Z1822 4),Z7440,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2859,(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5173,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,Z6851,Z1119,Z1119⟩,⟨(R (R u106 Z2188 106) u122 122),Z7736,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3331⟩,⟨⟨(R u4 Z353 4),Z5490,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1340 u122 122),Z7071,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u111 (R u79 Z2436 79) 111),Z3594⟩,⟨⟨Z655,(R (R Z5639 u32 32) u96 96),Z655,Z655⟩,⟨(R (R Z1550 u78 78) u96 96),Z7302,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2715,Z3874⟩,⟨⟨Z935,Z6738,Z935,Z935⟩,⟨Z1871,(R Z7475 u104 104),Z1871,Z1871⟩,(R u57 Z2918 57),Z4648⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5240 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1158,Z6913,Z1158,Z1158⟩,⟨(R Z2264 u42 42),Z7787,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3388⟩,⟨⟨Z440,Z5558,Z440,Z440⟩,⟨Z1409,Z7114,Z1409,Z1409⟩,(R u64 Z2471 64),Z3680⟩,⟨⟨Z671,Z5689,Z671,Z671⟩,⟨(R u79 Z1598 79),Z7345,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u117 Z2751 117),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z986 4),Z6767,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,(R Z7555 u104 104),Z1924,Z1924⟩,(R u123 (R u121 Z3037 121) 123),(R (R (R Z4826 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z225,Z5296,Z225,Z225⟩,⟨Z1211,Z6964,Z1211,Z1211⟩,(R Z2321 u47 47),Z3471⟩,⟨⟨Z546,(R (R Z5597 u32 32) u96 96),Z546,Z546⟩,⟨Z1469,Z7175,Z1469,Z1469⟩,(R (R (R Z2607 u113 113) u118 118) u122 122),Z3741⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z5838,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u106 Z1746 106),(R Z7405 u104 104),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u53 Z2810 53),Z4376⟩,⟨⟨(R u53 Z1030 53),Z6788,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7619 u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R (R Z3104 u122 122) u128 128),(R Z4855 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22465 ok22465)
