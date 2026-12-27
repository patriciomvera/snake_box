import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s24082 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98965107228724) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 8486313017503677579310) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 1035947769116541018) (lf 5973286981) (lf 5973286981)) (node (lf 2056439) (lf 6493947546356924235790) (lf 2056439) (lf 2056439))) (node (node (lf 1006739467) (lf 1035945571099918422) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 1035926877187457076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698586323) (lf 1022408384810631188) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 990876590483390486) (lf 3326217) (lf 3326217))) (node (node (lf 1812111379) (lf 981883680853491740) (lf 1812111379) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 8456699958) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510733439131) (lf 1022413883576811558) (lf 121510733439131) (lf 121510733439131)) (node (lf 3342673) (lf 990895282852429856) (lf 3342673) (lf 3342673))) (node (node (lf 102264984453258) (lf 119855223881756) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228341815) (lf 117655797940302) (lf 4228341815) (lf 4228341815)) (node (lf 8120999977) (lf 7231790286609372577804) (lf 8120999977) (lf 8120999977)) (lf 95666437472284))) (node (node (node (lf 1335435) (lf 954865384510095418) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 837765196524503086) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 126452293828710) (lf 13758980291) (lf 13758980291)) (node (lf 8389566565) (lf 990900779202691086) (lf 8389566565) (lf 8389566565))) (node (node (lf 42333143965709) (lf 125352379449349) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221903) (lf 8486529193584326639668) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308436063486509076) (lf 1022420479572934678) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195173) (lf 7969849206241004863510) (lf 3195173) (lf 3195173))) (node (node (lf 83418980840616371656237060) (lf 8321941532) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 963872582355566650) (lf 1515577) (lf 1515577)) (node (lf 745551) (lf 124809335144496) (lf 745551) (lf 745551)) (node (lf 3490139) (lf 990910677626060856) (lf 3490139) (lf 3490139))) (node (node (lf 10478020867438799962124) (lf 783720896786710572) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564849) (lf 8322416718) (lf 1564849) (lf 1564849)) (node (lf 1941731) (lf 990876589812301836) (lf 1941731) (lf 1941731)) (lf 8926461980))) (node (node (node (lf 188423) (lf 112158239719429) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 954858786836348974) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301325) (lf 1022408384273760268) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781975) (lf 6493974571253223391252) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723147) (lf 8456634375) (lf 5301723147) (lf 5301723147)) (node (lf 11879702697) (lf 981886979388424246) (lf 11879702697) (lf 11879702697)) (node (lf 5973401671) (lf 1130507970409906202) (lf 5973401671) (lf 5973401671)) (node (lf 3375413) (lf 990888685379911706) (lf 3375413) (lf 3375413))) (node (node (lf 117657945956486) (lf 112157702848540) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124558541550600218) (lf 112158508171340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827491) (lf 1022435875286089788) (lf 827491) (lf 827491)) (lf 3457393)) (node (node (lf 516123) (lf 837764097012875308) (lf 516123) (lf 516123)) (node (lf 8338874188302428700867) (lf 1026937271595335764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315693645) (lf 7969786150348663422988) (lf 7315693645) (lf 7315693645)) (lf 981879285692973100))) (node (node (node (lf 1187975) (lf 963886877416013908) (lf 1187975) (lf 1187975)) (node (lf 33538393350181) (lf 95665968250926) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843418185) (lf 1022405085873045518) (lf 62127843418185) (lf 62127843418185)) (node (lf 14093884496544902529086) (lf 7674674278363839266836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288604689) (lf 1035922479140667420) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286629) (lf 981902372551442486) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 1022425977802244128) (lf 1777753) (lf 1777753)) (node (lf 3309885) (lf 6789149504627947126816) (lf 3309885) (lf 3309885))) (node (node (lf 14563877015) (lf 116555749425180) (lf 14563877015) (lf 14563877015)) (node (lf 33539064438813) (lf 1035940071998275660) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099004218327990436) (lf 120960238510160) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 981879285088993324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1026938370838528086) (lf 1630279) (lf 1630279)) (node (lf 7583965233) (lf 7674512145478718750734) (lf 7583965233) (lf 7583965233)) (lf 95666438012974)))) (node (node (node (node (lf 286727) (lf 5234933767) (lf 286727) (lf 286727)) (node (lf 88859811120682653817520134) (lf 810743598894448686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 729161) (lf 119855224127578) (lf 729161) (lf 729161)) (node (lf 2056419) (lf 6493974567954688507918) (lf 2056419) (lf 2056419))) (node (node (lf 9597722763) (lf 117656670634070) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 98964502855732) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134467) (lf 1022420479438716948) (lf 14430134467) (lf 14430134467)) (node (lf 3293453) (lf 6936696430122569564182) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 98964099989532) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 918836587021303866) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020867820175514) (lf 1022424878693253158) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3490133) (lf 7674737335355692335136) (lf 3490133) (lf 3490133))) (node (node (lf 981886983751221386) (lf 125352647884828) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341883) (lf 119854821228622) (lf 8523341883) (lf 8523341883)) (node (lf 909421) (lf 5903633720499123699724) (lf 909421) (lf 909421)) (lf 98965106622492))) (node (node (node (lf 1597603) (lf 1026922978548154426) (lf 1597603) (lf 1597603)) (node (lf 401449) (lf 918829989817319470) (lf 401449) (lf 401449)) (node (lf 1679437) (lf 8322482288) (lf 1679437) (lf 1679437)) (node (lf 16443547861) (lf 6936651393026784149524) (lf 16443547861) (lf 16443547861))) (node (node (lf 81000833945388945089052676) (lf 125353252077668) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 1026919679543509044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307415701) (lf 1022431474689376278) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162407) (lf 6493974574551758274586) (lf 3162407) (lf 3162407))) (node (node (lf 117110136316053) (lf 954865381221548060) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524279119897) (lf 981886980865081402) (lf 66524279119897) (lf 66524279119897)) (node (lf 1040471) (lf 882806688678707256) (lf 1040471) (lf 1040471)) (node (lf 3424613) (lf 7969930296323065118788) (lf 3424613) (lf 3424613))) (node (node (lf 4228128795) (lf 6862999537914772619308) (lf 4228128795) (lf 4228128795)) (node (lf 1548465) (lf 8456732750) (lf 1548465) (lf 1548465)) (node (lf 1958091) (lf 7010483400919983849484) (lf 1958091) (lf 1958091)) (lf 8321728519))) (node (node (node (lf 1237127) (lf 116553870327813) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 963865985822670894) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 846753702403866636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1024123) (lf 7674566191972782178324) (lf 1024123) (lf 1024123))) (node (node (lf 783705509597364358) (lf 8456699909) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 797232803100295312) (lf 102262903357494) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511405016791359471638) (lf 1022435873004388378) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3359031) (lf 7674692296060883664922) (lf 3359031) (lf 3359031))) (node (node (lf 2214797335) (lf 116553870327836) (lf 2214797335) (lf 2214797335)) (node (lf 103916399648923) (lf 954875279242330188) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876195) (lf 1022424880303865918) (lf 1876195) (lf 1876195)) (lf 3424627)) (node (node (lf 516111) (lf 918828890037256236) (lf 516111) (lf 516111)) (node (lf 55531042086981) (lf 1035944470984310868) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315497005) (lf 7969822179145682452492) (lf 7315497005) (lf 7315497005)) (lf 94566926450732))) (node (node (node (lf 1187973) (lf 116557158940756) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 963869282075590708) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716465226540187664) (lf 1022418280012775438) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3293443) (lf 7231970434992514236436) (lf 3293443) (lf 3293443))) (node (node (lf 10805715087) (lf 94566456066076) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 117656200593462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900403601495359512) (lf 120957017284640) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260741) (lf 7010555469509138186272) (lf 3260741) (lf 3260741))) (node (node (lf 14563942553) (lf 981902372551442460) (lf 14563942553) (lf 14563942553)) (node (lf 68723570810925) (lf 112158642667596) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108016365720846502) (lf 5534662810227242549260) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539325)) (node (node (lf 95119098552483) (lf 1026915281362780204) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821735768226848774) (lf 117655798153302) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 958515) (lf 6124994650483552600078) (lf 958515) (lf 958515)) (lf 98964972421172)))) (node (node (node (node (lf 286739) (lf 125353251864630) (lf 286739) (lf 286739)) (node (lf 1035920284480454790) (lf 963865983540707374) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 1035953266943115364) (lf 14027399365) (lf 14027399365)) (node (lf 1859763) (lf 7674566188674247294990) (lf 1859763) (lf 1859763))) (node (node (lf 10403045515) (lf 117656200593415) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 963869283820683316) (lf 34637904994319) (lf 34637904994319)) (node (lf 1744981) (lf 1022435872601735188) (lf 1744981) (lf 1744981)) (node (lf 3277077) (lf 990879889018322966) (lf 3277077) (lf 3277077))) (node (node (lf 14161207443) (lf 112155286749212) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930775) (lf 102262098214970) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832853197) (lf 124809335062566) (lf 14832853197) (lf 14832853197)) (node (lf 3227993) (lf 6789194543922755797030) (lf 3227993) (lf 3227993))) (node (node (lf 15944730714125) (lf 126452159528988) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341871) (lf 125351842578510) (lf 8523341871) (lf 8523341871)) (node (lf 909411) (lf 990874390789013516) (lf 909411) (lf 909411)) (lf 5234720775))) (node (node (node (lf 303109) (lf 102263507894330) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 1026916379263615022) (lf 12416524455) (lf 12416524455)) (node (lf 100344827885064449117683724) (lf 138001326563388) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023543) (lf 990874391325884436) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835723) (lf 126451891093511) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 98964100481076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834406084) (lf 1022405086678351898) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3440941) (lf 7231844337501482516506) (lf 3440941) (lf 3440941))) (node (node (lf 954862087049461892) (lf 102262098051100) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511308765289616048152) (lf 1026922977138868282) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810641) (lf 1022435875017654328) (lf 1810641) (lf 1810641)) (lf 3309929)) (node (node (lf 270359) (lf 810742499382820908) (lf 270359) (lf 270359)) (node (lf 1450145) (lf 8412697198885266473044) (lf 1450145) (lf 1450145)) (node (lf 1663147) (lf 6789140486433576091660) (lf 1663147) (lf 1663147)) (lf 9060728860))) (node (node (node (lf 204807) (lf 119855693643854) (lf 204807) (lf 204807)) (node (lf 11611234443) (lf 981880384332185646) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 936825694951440396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056411) (lf 6789194534027151147028) (lf 2056411) (lf 2056411))) (node (node (lf 1187857) (lf 9060728956) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 112158642372662) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 1022408385615937568) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277113) (lf 7305766421785276301338) (lf 3277113) (lf 3277113))) (node (node (lf 3825410069) (lf 126450682937372) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 963882478899740748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1022431477776384068) (lf 1876069) (lf 1876069)) (lf 3375481)) (node (node (lf 2617548835) (lf 8043735273822407524396) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 116556689244244) (lf 125907840311491) (lf 125907840311491)) (node (lf 8523751535) (lf 990895281510252556) (lf 8523751535) (lf 8523751535)) (lf 95666437537838))) (node (node (node (lf 1253521) (lf 116556286296071) (lf 1253521) (lf 1253521)) (node (lf 97318390292621) (lf 837768491972378676) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1022425976594284558) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 7674701299961603538964) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 95665833492508) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 1035953265466703926) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384921) (lf 1022413883442593828) (lf 14564384921) (lf 14564384921)) (node (lf 3227975) (lf 990888685782564896) (lf 3227975) (lf 3227975))) (node (node (lf 3959660571) (lf 117655797940252) (lf 3959660571) (lf 3959660571)) (node (lf 11658900734476825231388) (lf 1026937269984591950) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7584145509) (lf 7674485122781442850828) (lf 7584145509) (lf 7584145509)) (lf 3441023)) (node (node (lf 99517413531813) (lf 94566322405420) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 117656200872022) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811091) (lf 7010438366023221690382) (lf 811091) (lf 811091)) (lf 963869285229969460)))) (node (node (node (node (lf 1335429) (lf 8926494774) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 95665833558062) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 125352648048740) (lf 1663051) (lf 1663051)) (node (lf 8389599349) (lf 7010609502809062080526) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624369291) (lf 119855693889626) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 981883682330198068) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972254741) (lf 1022405086409916438) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211553) (lf 990888685111476246) (lf 3211553) (lf 3211553))) (node (node (lf 1220629) (lf 119852807667740) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 8043735281518988918842) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107619407) (lf 1022424879364341808) (lf 6107619407) (lf 6107619407)) (node (lf 3359067) (lf 990906279042613296) (lf 3359067) (lf 3359067))) (node (node (lf 33537319477269) (lf 8456634396) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564861) (lf 126451354222670) (lf 1564861) (lf 1564861)) (node (lf 811051) (lf 6936669403027247153164) (lf 811051) (lf 811051)) (lf 125353386082332))) (node (node (node (lf 1351813) (lf 112155421147143) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 95665967972398) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 1022399588180606988) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800679) (lf 6936669407425293664276) (lf 8523800679) (lf 8523800679))) (node (node (lf 918828891447050372) (lf 8926494832) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91882494582086001678942224) (lf 98964503232564) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002017000365523092) (lf 1022413882771505178) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522863) (lf 6494001596149522546714) (lf 3522863) (lf 3522863))) (node (node (lf 84023517546404981246148614) (lf 112155421147164) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638710399003) (lf 102263038017594) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564335777) (lf 891816086956720188) (lf 14564335777) (lf 14564335777)) (lf 3539307)) (node (node (lf 1812127759) (lf 981879282806997036) (lf 1812127759) (lf 1812127759)) (node (lf 13624713411) (lf 981901275455766612) (lf 13624713411) (lf 13624713411)) (node (lf 8389533805) (lf 6936768482219049484300) (lf 8389533805) (lf 8389533805)) (lf 837764097616855084))) (node (node (node (lf 598033) (lf 8926462030) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 1026916380605972526) (lf 12550758563) (lf 12550758563)) (node (lf 5302181903) (lf 1022398488803180558) (lf 5302181903) (lf 5302181903)) (node (lf 1711436586065756220) (lf 7969786154746709934100) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5435957263) (lf 918828887084204060) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 8322138166) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068054) (lf 1022420480244023328) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3440955) (lf 990906277566218266) (lf 3440955) (lf 3440955))) (node (node (lf 5973155865) (lf 8456355868) (lf 5973155865) (lf 5973155865)) (node (lf 1548349) (lf 8486529206778466173004) (lf 1548349) (lf 1548349)) (node (lf 134705543946405) (lf 1022435875957178438) (lf 134705543946405) (lf 134705543946405)) (lf 3187075)) (node (node (lf 12013838499) (lf 963864886713696300) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 981902374833176662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523735119) (lf 5682263785514463297550) (lf 8523735119) (lf 8523735119)) (lf 963865986695086126))) (node (node (node (lf 1646745) (lf 981902372551442439) (lf 1646745) (lf 1646745)) (node (lf 103915460010125) (lf 837768495193604148) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 1022399588717477908) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 6493947550754970746902) (lf 3211529) (lf 3211529))) (node (node (lf 14027202705) (lf 918833285130780700) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447573) (lf 126452293746742) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 1022424878559035428) (lf 1794139) (lf 1794139)) (node (lf 3440973) (lf 7010609512704666730528) (lf 3440973) (lf 3440973))) (node (node (lf 50031738707987) (lf 1035947767908483100) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685058221) (lf 981902372551442510) (lf 12685058221) (lf 12685058221)) (node (lf 8121098343) (lf 6493920523659648335884) (lf 8121098343) (lf 8121098343)) (lf 125353386082309)) (node (node (lf 6641602578041397330052) (lf 810743594062610478) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 1026940569861783642) (lf 5436416071) (lf 5436416071)) (node (lf 2023669) (lf 7969669057857863204878) (lf 2023669) (lf 2023669)) (lf 98964972896308))))) (node (node (node (node (node (lf 548869) (lf 102263507337270) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 810743597954924590) (lf 56628540203047) (lf 56628540203047)) (node (lf 598085) (lf 1035947769519194202) (lf 598085) (lf 598085)) (node (lf 2023651) (lf 6936669404126758780942) (lf 2023651) (lf 2023651))) (node (node (lf 1812045835) (lf 117656670568534) (lf 1812045835) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 98963563331636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 1022413882368851988) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 6125039690877872898070) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 1026919677798285340) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 8456732726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733373595) (lf 1022418281623388198) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375445) (lf 7674701306558673305632) (lf 3375445) (lf 3375445))) (node (node (lf 119857170497674) (lf 1035953265466703900) (lf 119857170497674) (lf 119857170497674)) (node (lf 69823216705591) (lf 117656066375758) (lf 69823216705591) (lf 69823216705591)) (node (lf 8121098313) (lf 7674512144379207122956) (lf 8121098313) (lf 8121098313)) (lf 95666571690012))) (node (node (node (lf 1597579) (lf 963872583764852794) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 837765196658720814) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 126452159676518) (lf 14698520779) (lf 14698520779)) (node (lf 8389566549) (lf 990906276760911886) (lf 8389566549) (lf 8389566549))) (node (node (lf 42334217707533) (lf 125353252028516) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105904783) (lf 1026919678603984948) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311307530389) (lf 1022421579084578838) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227941) (lf 990896381692985366) (lf 3227941) (lf 3227941))) (node (node (lf 99516071190675) (lf 8456159260) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279136309) (lf 963872582892437562) (lf 66524279136309) (lf 66524279136309)) (node (lf 1040475) (lf 846777891659677752) (lf 1040475) (lf 1040475)) (node (lf 3539291) (lf 7674701321951836094524) (lf 3539291) (lf 3539291))) (node (node (lf 10478020865789331144716) (lf 783720901215895596) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564833) (lf 8456634446) (lf 1564833) (lf 1564833)) (node (lf 1941707) (lf 6493974566855176880140) (lf 1941707) (lf 1941707)) (lf 8053293063))) (node (node (node (lf 319495) (lf 112159112495180) (lf 319495) (lf 319495)) (node (lf 3154468875) (lf 954858786970566702) (lf 3154468875) (lf 3154468875)) (node (lf 121509793800333) (lf 1022413881831981068) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577773782) (lf 6789122476433113088020) (lf 16577773782) (lf 16577773782))) (node (node (lf 5301985295) (lf 9060728944) (lf 5301985295) (lf 5301985295)) (node (lf 11879702673) (lf 1026922976333217846) (lf 11879702673) (lf 11879702673)) (node (lf 5973401623) (lf 1022424877887946778) (lf 5973401623) (lf 5973401623)) (node (lf 3391797) (lf 6936804518712649908250) (lf 3391797) (lf 3391797))) (node (node (lf 117657878806662) (lf 112158239719452) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178115550791936065562) (lf 112158642389068) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 843875) (lf 120958896332860) (lf 843875) (lf 843875)) (lf 3482023)) (node (node (lf 4228046863) (lf 837764097147093036) (lf 4228046863) (lf 4228046863)) (node (lf 1613893) (lf 1026937271729553492) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 990888684440387596) (lf 7315693613) (lf 7315693613)) (lf 94566926385196))) (node (node (node (lf 1253511) (lf 1026937272199315540) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 95665968316462) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 1022407284896333838) (lf 62127843418129) (lf 62127843418129)) (node (lf 3162371) (lf 7969822183543728963604) (lf 3162371) (lf 3162371))) (node (node (lf 5436088337) (lf 94565516541980) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286613) (lf 1035945568885194806) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882133) (lf 1022431475360464928) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 6936723457217891975200) (lf 3350935) (lf 3350935))) (node (node (lf 10805780629) (lf 116556286296092) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860077) (lf 1035940072535146572) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074083391570215076) (lf 124809335406672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3441021)) (node (node (lf 88255274378863047984037892) (lf 981879285223211052) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 1026938371241181270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13577312605488510795824) (lf 990873291411587086) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 95666438078510)))) (node (node (node (node (lf 548871) (lf 116557158711350) (lf 548871) (lf 548871)) (node (lf 127005338427555) (lf 837765192095285294) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 119855224160346) (lf 13490512069) (lf 13490512069)) (node (lf 2056403) (lf 6789122473134578204686) (lf 2056403) (lf 2056403))) (node (node (lf 10403029131) (lf 117656804851798) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 8043735278220454035508) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 1022424877485293588) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 7010483406417541988374) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 98964368424988) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 981886979388588090) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224362949183415074970) (lf 1022425978204897318) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424599) (lf 7969930276531855818784) (lf 3424599) (lf 3424599))) (node (node (lf 18143888236565) (lf 125352782102556) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228309039) (lf 119855089664078) (lf 4228309039) (lf 4228309039)) (node (lf 893027) (lf 6936651388628737638412) (lf 893027) (lf 893027)) (lf 8925921308))) (node (node (node (lf 7158066364012550996100) (lf 102263507779642) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 466985) (lf 954858784151945262) (lf 466985) (lf 466985)) (node (lf 44535388921869) (lf 8456700016) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443547829) (lf 7010438369321756573716) (lf 16443547829) (lf 16443547829))) (node (node (lf 81000834017446539126980612) (lf 125352782102535) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 1035926877858742324) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704738771093) (lf 972859989528608790) (lf 134704738771093) (lf 134704738771093)) (node (lf 3211559) (lf 6789122479731647971354) (lf 3211559) (lf 3211559))) (node (node (lf 810731505810817156) (lf 963872580610506780) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 981886981401952314) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1040463) (lf 1022424879901212728) (lf 1040463) (lf 1040463)) (node (lf 3457381) (lf 990906280384790596) (lf 3457381) (lf 3457381))) (node (node (lf 270363) (lf 7896017206044386557996) (lf 270363) (lf 270363)) (node (lf 1548449) (lf 8043744303011894837332) (lf 1548449) (lf 1548449)) (node (lf 1958059) (lf 7674566187574735667212) (lf 1958059) (lf 1958059)) (lf 8455946245))) (node (node (node (lf 1368199) (lf 116553870327815) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 963865986091106350) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 1022420478901846028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1040507) (lf 7969714097152671875092) (lf 1040507) (lf 1040507))) (node (node (lf 79174434898054) (lf 8926511224) (lf 79174434898054) (lf 79174434898054)) (node (lf 1466419) (lf 102263037575222) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 124809334964250) (lf 119311441748119) (lf 119311441748119)) (node (lf 3424567) (lf 7969840201240773361690) (lf 3424567) (lf 3424567))) (node (node (lf 3825410071) (lf 117653516173340) (lf 3825410071) (lf 3825410071)) (node (lf 105015911276699) (lf 954875279644983372) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 1022431477373730878) (lf 1892579) (lf 1892579)) (lf 3506547)) (node (node (lf 1318945) (lf 1026915279751987244) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 116556286525524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676941) (lf 7010609501709550452748) (lf 15906676941) (lf 15906676941)) (lf 94566926483500))) (node (node (node (lf 1253509) (lf 116555749425159) (lf 1253509) (lf 1253509)) (node (lf 90673421184014633310388236) (lf 1035926877187260468) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12396716465226405969936) (lf 846754801915494414) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3326211) (lf 7674692292762348781588) (lf 3326211) (lf 3326211))) (node (node (lf 11879456911) (lf 95662746484764) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 119854284357686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900403601361141784) (lf 124809335013408) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293509) (lf 7231916398394055458848) (lf 3293509) (lf 3293509))) (node (node (lf 14564139161) (lf 1026938369496236060) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810909) (lf 112158642733132) (lf 68723570810909) (lf 68723570810909)) (node (lf 1071983720075411622) (lf 5903597691702104670220) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359103)) (node (node (lf 99517413499043) (lf 1026915281496997932) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023060679) (lf 117656066588758) (lf 127008023060679) (lf 127008023060679)) (node (lf 974947) (lf 6493929531958414721038) (lf 974947) (lf 974947)) (lf 837768495663366196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926396470) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 981880382318624814) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270277) (lf 1035953267077333092) (lf 14564270277) (lf 14564270277)) (node (lf 1728691) (lf 7969714093854136991758) (lf 1728691) (lf 1728691))) (node (node (lf 11476787339) (lf 117656804900950) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 963869284357554228) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369477) (lf 124809334915092) (lf 48933972369477) (lf 48933972369477)) (node (lf 3293461) (lf 990882088041611286) (lf 3293461) (lf 3293461))) (node (node (lf 12013756563) (lf 5234933788) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 102262635085882) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733455565) (lf 1022418282294476848) (lf 121510733455565) (lf 121510733455565)) (node (lf 3277145) (lf 990893084231794726) (lf 3277145) (lf 3277145))) (node (node (lf 33537051025429) (lf 126452293746716) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325103) (lf 125352379449422) (lf 12819325103) (lf 12819325103)) (node (lf 909387) (lf 5903651734897633214476) (lf 909387) (lf 909387)) (lf 116557158711324))) (node (node (node (lf 565253) (lf 102263037575175) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 95665028448302) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386380) (lf 124807724097604) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523817079) (lf 5903651739295679725588) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552868493) (lf 126452897906790) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 98964368916532) (lf 1450033) (lf 1450033)) (node (lf 8117540287063797563540) (lf 1130491477735243802) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3457325) (lf 7674566195271317061658) (lf 3457325) (lf 3457325))) (node (node (lf 954862087250813060) (lf 102262634922012) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622745) (lf 1026922978078392378) (lf 12416622745) (lf 12416622745)) (node (lf 14832771233) (lf 124809335210040) (lf 14832771233) (lf 14832771233)) (lf 3342697)) (node (node (lf 4228128783) (lf 837764092583657516) (lf 4228128783) (lf 4228128783)) (node (lf 855787295642878112) (lf 981901274516242516) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9224444023323630321834) (lf 6936714439023520940044) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 783720902088310828))) (node (node (node (lf 598023) (lf 125353251864654) (lf 598023) (lf 598023)) (node (lf 11745452195) (lf 981880384600621102) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 1022431474018287628) (lf 5436465223) (lf 5436465223)) (node (lf 2056379) (lf 6936768486617095995412) (lf 2056379) (lf 2056379))) (node (node (lf 1140973581) (lf 810742494416699420) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 119852807864374) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 1022413883174158368) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309881) (lf 7674701303260138422298) (lf 3309881) (lf 3309881))) (node (node (lf 5972893717) (lf 7516831772) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150619963546) (lf 981896876469731404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 1022435875822960708) (lf 6778560549) (lf 6778560549)) (lf 3408249)) (node (node (lf 2885984291) (lf 954857687324721196) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 116556689277012) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584211023) (lf 7674701295563557027852) (lf 7584211023) (lf 7584211023)) (lf 837765197128482862))) (node (node (node (lf 1384593) (lf 116557159039060) (lf 1384593) (lf 1384593)) (node (lf 103915728511141) (lf 8043618184630142189620) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 1022431474152505358) (lf 5839167571) (lf 5839167571)) (node (lf 3547567) (lf 990896381558767636) (lf 3547567) (lf 3547567))) (node (node (lf 14026940557) (lf 95665967710236) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740181) (lf 125351842578486) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564368585) (lf 1022418281489170468) (lf 14564368585) (lf 14564368585)) (node (lf 3260743) (lf 6936804522011184791584) (lf 3260743) (lf 3260743))) (node (node (lf 6107144219) (lf 117656066375708) (lf 6107144219) (lf 6107144219)) (node (lf 12685107381) (lf 116555749425230) (lf 12685107381) (lf 12685107381)) (node (lf 8121016421) (lf 990869992742436876) (lf 8121016421) (lf 8121016421)) (lf 3473791)) (node (node (lf 125905692598437) (lf 94566456623148) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 117656200904790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811059) (lf 7231799294908138962958) (lf 811059) (lf 811059)) (lf 981883683739484212)))) (node (node (node (node (lf 1138823) (lf 8926511158) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 95665967775790) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 125352782266468) (lf 5302231115) (lf 5302231115)) (node (lf 8121131109) (lf 7674701296663068655630) (lf 8121131109) (lf 8121131109))) (node (node (lf 7453250302387237781643) (lf 1035953267547095140) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 981883682867068980) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544308436063486623812) (lf 1022408384944848918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3244321) (lf 990893083158052886) (lf 3244321) (lf 3244321))) (node (node (lf 46732801187861) (lf 126450682740764) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 954865383100809274) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523571287) (lf 1022425978875985968) (lf 8523571287) (lf 8523571287)) (node (lf 3391835) (lf 990896383974686776) (lf 3391835) (lf 3391835))) (node (node (lf 33537319477261) (lf 8322482204) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819308721) (lf 126451891093582) (lf 12819308721) (lf 12819308721)) (node (lf 614443) (lf 7010456379322219577356) (lf 614443) (lf 614443)) (lf 126452897726492))) (node (node (node (lf 1613957) (lf 963882479369502796) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 7896161322331974303790) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301381) (lf 1022401787203895308) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800663) (lf 7010456383720266088468) (lf 8523800663) (lf 8523800663))) (node (node (lf 918828891648401540) (lf 9060712560) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124826914795094032) (lf 918836583665713206) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002018649834291348) (lf 1022418280818081818) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211569) (lf 7010510430214329516058) (lf 3211569) (lf 3211569))) (node (node (lf 83573018345606) (lf 963882476215304220) (lf 83573018345606) (lf 83573018345606)) (node (lf 33539064487963) (lf 102263038083130) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777825) (lf 936852083230507068) (lf 1777825) (lf 1777825)) (lf 3285391)) (node (node (lf 4228079639) (lf 1026915279751790636) (lf 4228079639) (lf 4228079639)) (node (lf 14161584323) (lf 8486529211176512684116) (lf 14161584323) (lf 14161584323)) (node (lf 7584194637) (lf 7010555458514021908492) (lf 7584194637) (lf 7584194637)) (lf 94566926106668))) (node (node (node (lf 335897) (lf 8926494798) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 1026916380874407982) (lf 12550758539) (lf 12550758539)) (node (lf 100949364581849158054887438) (lf 1022399588314824718) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1711436586065690684) (lf 6936804515414115024916) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2214731789) (lf 94563234840604) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 8456355894) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 1022421579755667488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3473723) (lf 990910675612794906) (lf 3473723) (lf 3473723))) (node (node (lf 10268893333) (lf 981901273039798300) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 1026932872743518284) (lf 33539064504365) (lf 33539064504365)) (node (lf 1099008066820260036) (lf 124809335324742) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3219847)) (node (node (lf 11476983971) (lf 8412697176895033917484) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 981902374967394390) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523735087) (lf 5903624714399380570126) (lf 8523735087) (lf 8523735087)) (lf 981880385204600878))) (node (node (node (lf 1646761) (lf 981902375571374166) (lf 1646761) (lf 1646761)) (node (lf 6936768500368374268044) (lf 918833287546896436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107586627) (lf 1022401787740766228) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 6936669408524805292054) (lf 3227913) (lf 3227913))) (node (node (lf 7674638256168252850316) (lf 98961281417244) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973625493) (lf 8322416694) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586587) (lf 1022431475628900388) (lf 6107586587) (lf 6107586587)) (node (lf 3457357) (lf 7231970441589584003104) (lf 3457357) (lf 3457357))) (node (node (lf 50031738707979) (lf 119854284357660) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916332548268) (lf 1026938369496236110) (lf 103916332548268) (lf 103916332548268)) (node (lf 8121016361) (lf 6789068428839538032652) (lf 8121016361) (lf 8121016361)) (lf 126452897726469)) (node (node (lf 8412490009117514285188) (lf 6862999539014284247086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 1026940570130219098) (lf 5973286983) (lf 5973286983)) (node (lf 2007267) (lf 990874390923231246) (lf 2007267) (lf 2007267)) (lf 98964972961844))))) (node (node (node (node (node (lf 90119) (lf 112159112134710) (lf 90119) (lf 90119)) (node (lf 88858040197222780681601030) (lf 810743598491795502) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352521) (lf 119855089844314) (lf 5973352521) (lf 5973352521)) (node (lf 2023635) (lf 7010456380421731205134) (lf 2023635) (lf 2023635))) (node (node (lf 2885787659) (lf 117656804786262) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488437388) (lf 98964100202548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 1022418280415428628) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 6493974572352735019030) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 1035926877187244060) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 918836583800078394) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126020867820241098) (lf 846767996055027750) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3424597) (lf 990896382364074016) (lf 3424597) (lf 3424597))) (node (node (lf 119859250946194) (lf 125351842578460) (lf 119859250946194) (lf 119859250946194)) (node (lf 4228341807) (lf 117656200593486) (lf 4228341807) (lf 4228341807)) (node (lf 8121098281) (lf 990873291277369356) (lf 8121098281) (lf 8121098281)) (lf 98964972404764))) (node (node (node (lf 1335443) (lf 963872583899070522) (lf 1335443) (lf 1335443)) (node (lf 335909) (lf 918829986730311726) (lf 335909) (lf 335909)) (node (lf 14698504387) (lf 126452293894246) (lf 14698504387) (lf 14698504387)) (node (lf 8389566517) (lf 5903633724897170210836) (lf 8389566517) (lf 8389566517))) (node (node (lf 42334217805837) (lf 125352379449351) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458745999) (lf 1026919679140855860) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510599237829) (lf 1022424877619511318) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260709) (lf 990906277297782806) (lf 3260709) (lf 3260709))) (node (node (lf 117108257235091) (lf 918836583665713180) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136297) (lf 963872583160873018) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523538511) (lf 1022420481854636088) (lf 8523538511) (lf 8523538511)) (node (lf 3318163) (lf 990896384243122236) (lf 3318163) (lf 3318163))) (node (node (lf 2214813719) (lf 783720901484331052) (lf 2214813719) (lf 2214813719)) (node (lf 12685090977) (lf 8322482254) (lf 12685090977) (lf 12685090977)) (node (lf 1941675) (lf 6789122472035066576908) (lf 1941675) (lf 1941675)) (lf 8321728517))) (node (node (node (lf 581639) (lf 112159112527948) (lf 581639) (lf 581639)) (node (lf 3959775267) (lf 8486466139891008454702) (lf 3959775267) (lf 3959775267)) (node (lf 130306960629901) (lf 828739303894351884) (lf 130306960629901) (lf 130306960629901)) (node (lf 8120901689) (lf 6936696429023057936404) (lf 8120901689) (lf 8120901689))) (node (node (lf 81605370723237347941498886) (lf 8322482181) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879686313) (lf 102262098051126) (lf 11879686313) (lf 11879686313)) (node (lf 48934106488855) (lf 1022425977399590938) (lf 48934106488855) (lf 48934106488855)) (node (lf 3424565) (lf 7010591495007622332442) (lf 3424565) (lf 3424565))) (node (node (lf 1253401) (lf 112158508154908) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 8412670172889455689804) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 811075) (lf 124809335242812) (lf 811075) (lf 811075)) (lf 3359091)) (node (node (lf 188431) (lf 8412634126500250615852) (lf 188431) (lf 188431)) (node (lf 55530505150531) (lf 1035944470044786772) (lf 55530505150531) (lf 55530505150531)) (node (lf 8389501005) (lf 6936804511016068513804) (lf 8389501005) (lf 8389501005)) (lf 94565516541959))) (node (node (node (lf 1384583) (lf 1035944471454072916) (lf 1384583) (lf 1384583)) (node (lf 33538393350157) (lf 95665968349230) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396576851988690042896) (lf 1022408384407977998) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195139) (lf 990893083023835156) (lf 3195139) (lf 3195139))) (node (node (lf 5436219409) (lf 94566053412892) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 117655797940278) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426865689) (lf 972865487086747680) (lf 66526426865689) (lf 66526426865689)) (node (lf 3547567) (lf 6789194540624220913696) (lf 3547567) (lf 3547567))) (node (node (lf 12416393365) (lf 116556554731548) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 1035940072937799756) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 120960775381080) (lf 6912794663) (lf 6912794663)) (lf 3473789)) (node (node (lf 88255274414891845003001860) (lf 1026915280557473836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 1035945569556414550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974965) (lf 5682272792713718054926) (lf 974965) (lf 974965)) (lf 95666438111278)))) (node (node (node (node (lf 155659) (lf 117656670355510) (lf 155659) (lf 155659)) (node (lf 783718705347707014) (lf 918829986595913774) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399367) (lf 1035953266137808996) (lf 14027399367) (lf 14027399367)) (node (lf 2056371) (lf 6936696425724523053070) (lf 2056371) (lf 2056371))) (node (node (lf 11476770955) (lf 117656200593413) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 954862085102796852) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 1022425976996937748) (lf 14698569923) (lf 14698569923)) (node (lf 3178773) (lf 7674566193072293806102) (lf 3178773) (lf 3178773))) (node (node (lf 10403111059) (lf 98964502642716) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930803) (lf 1026922976333381690) (lf 34638441930803) (lf 34638441930803)) (node (lf 1126020317460381850) (lf 1022431475763118118) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178841) (lf 990906277968871456) (lf 3178841) (lf 3178841))) (node (node (lf 18143888236557) (lf 126451354222620) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672815) (lf 119855223881806) (lf 69823216672815) (lf 69823216672815)) (node (lf 893003) (lf 7010438364923710062604) (lf 893003) (lf 893003)) (lf 102263507337244))) (node (node (node (lf 106501) (lf 102263507845178) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 963865983540903982) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 8456732784) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443416757) (lf 7674521155976508391444) (lf 16443416757) (lf 16443416757))) (node (node (lf 81000834017453136398098436) (lf 125353386295396) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651726) (lf 1035926878395613236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134705007206597) (lf 1022435872735952918) (lf 134705007206597) (lf 134705007206597)) (node (lf 3309863) (lf 6936696432321592819738) (lf 3309863) (lf 3309863))) (node (node (lf 954846693886673028) (lf 981886979388424220) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94300641405253634983526424) (lf 981886981670387770) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832836817) (lf 1022425979412856888) (lf 14832836817) (lf 14832836817)) (node (lf 3178857) (lf 990906280519008326) (lf 3178857) (lf 3178857))) (node (node (lf 2214780943) (lf 8043591158634331406380) (lf 2214780943) (lf 2214780943)) (node (lf 1515697) (lf 963886876812034132) (lf 1515697) (lf 1515697)) (node (lf 1859787) (lf 7969714092754625363980) (lf 1859787) (lf 1859787)) (lf 8926511132))) (node (node (node (lf 1630343) (lf 117656670355534) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 963865986225324078) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132620) (lf 1022424876948422668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007707) (lf 990879888884105236) (lf 1007707) (lf 1007707))) (node (node (lf 95667176464518) (lf 8456699911) (lf 95667176464518) (lf 95667176464518)) (node (lf 3691421747) (lf 963882476215304246) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 138003474497562) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178809) (lf 990895282449776666) (lf 3178809) (lf 3178809))) (node (node (lf 5972893719) (lf 119852807864348) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 8486466156383682871372) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859779) (lf 120959030550590) (lf 1859779) (lf 1859779)) (lf 3539315)) (node (node (lf 1297054836503805968) (lf 94566322126892) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 97926681115941660810297348) (lf 116556554960980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676909) (lf 7674692288364302270476) (lf 15906676909) (lf 15906676909)) (lf 94566926499884))) (node (node (node (lf 1384581) (lf 116556286296069) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 98963563135028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027432081) (lf 1022420479036063758) (lf 14027432081) (lf 14027432081)) (node (lf 3416479) (lf 7969840197942238478356) (lf 3416479) (lf 3416479))) (node (node (lf 14026940559) (lf 1026916379263352860) (lf 14026940559) (lf 14026940559)) (node (lf 93091568007182266614972436) (lf 119854821228598) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564384981) (lf 138003474546720) (lf 14564384981) (lf 14564384981)) (node (lf 3162439) (lf 7674638256163890004000) (lf 3162439) (lf 3162439))) (node (node (lf 7969822190145161576596) (lf 1035945568885194780) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570745373) (lf 112158642765900) (lf 68723570745373) (lf 68723570745373)) (node (lf 1108012517094375590) (lf 6124958620587021942796) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3383707)) (node (node (lf 125905692565667) (lf 1035922480617537580) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 117656200806486) (lf 127008023044291) (lf 127008023044291)) (node (lf 974931) (lf 6789077437138304417806) (lf 974931) (lf 974931)) (lf 98964972617780)))) (node (node (node (node (lf 1138821) (lf 8926462006) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 1026916379263418414) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335817) (lf 125352647983204) (lf 14564335817) (lf 14564335817)) (node (lf 9224480056518695862450) (lf 990879888481452046) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13624270987) (lf 1026940570734198874) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 963869284625989684) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972369429) (lf 1022401787874983958) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162391) (lf 990883187553255446) (lf 3162391) (lf 3162391))) (node (node (lf 14161240211) (lf 116553870131228) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 102262903521338) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804045) (lf 846773493613166640) (lf 14832804045) (lf 14832804045)) (node (lf 3293529) (lf 990896382766727206) (lf 3293529) (lf 3293529))) (node (node (lf 33537051025421) (lf 8053981212) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819316910) (lf 125352647884878) (lf 12819316910) (lf 12819316910)) (node (lf 909355) (lf 6493947545257412608012) (lf 909355) (lf 909355)) (lf 117656804573212))) (node (node (node (lf 1155205) (lf 112155421147141) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 95665565319214) (lf 12416524453) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 1022395190134030348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121147479) (lf 6493947549655459119124) (lf 8121147479) (lf 8121147479))) (node (node (lf 774698310208405636) (lf 126452293746695) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688749) (lf 98964503134260) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406036) (lf 1022407285701640218) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3522861) (lf 7969714100451206758426) (lf 3522861) (lf 3522861))) (node (node (lf 1237015) (lf 102262903357468) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 1035930177333149754) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810593) (lf 882808887701962812) (lf 1810593) (lf 1810593)) (lf 3359083)) (node (node (lf 270351) (lf 94563234922540) (lf 270351) (lf 270351)) (node (lf 4765294659) (lf 981901275053113428) (lf 4765294659) (lf 4765294659)) (node (lf 1941613) (lf 6936723446222775697420) (lf 1941613) (lf 1941613)) (lf 810742499852582956))) (node (node (node (lf 204817) (lf 8926396494) (lf 204817) (lf 204817)) (node (lf 12550791339) (lf 981880384734838830) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 1022435872064864268) (lf 44535523106831) (lf 44535523106831)) (node (lf 1711436586065756268) (lf 7010555462912068419604) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214731791) (lf 94561624227868) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 7516831798) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068102) (lf 1022418281220735008) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3359035) (lf 7969849208440028119066) (lf 3359035) (lf 3359035))) (node (node (lf 3825475609) (lf 8053702684) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 981896877006602316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076771388835266596) (lf 124809335308356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424633)) (node (node (lf 3422855203) (lf 954857687458938924) (lf 3422855203) (lf 3422855203)) (node (lf 125908377247941) (lf 981902374027870294) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584210991) (lf 990896381021896716) (lf 7584210991) (lf 7584210991)) (lf 918829990421299246))) (node (node (node (lf 1646737) (lf 116557159055444) (lf 1646737) (lf 1646737)) (node (lf 97318390243469) (lf 837768494254080052) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1022435872199081998) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 990906277163565076) (lf 3383707) (lf 3383707))) (node (node (lf 11879587985) (lf 98959670804508) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 125352782102582) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368537) (lf 846766896543399972) (lf 14564368537) (lf 14564368537)) (node (lf 3293511) (lf 7674674284960909033504) (lf 3293511) (lf 3293511))) (node (node (lf 50031738724379) (lf 117656200593436) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 116556554731598) (lf 12685107373) (lf 12685107373)) (node (lf 6913040457) (lf 5682263784414951669772) (lf 6913040457) (lf 6913040457)) (lf 3539327)) (node (node (lf 125906229469349) (lf 94566456688684) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 8486529214475047567450) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 7305586271203111387150) (lf 679987) (lf 679987)) (lf 1026919680013271092)))) (node (node (node (node (lf 1204359) (lf 918836587491065914) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 837765195719196718) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 125352782299236) (lf 6107537483) (lf 6107537483)) (node (lf 8121131093) (lf 990896381156114446) (lf 8121131093) (lf 8121131093))) (node (node (lf 1155085) (lf 1035953267681312868) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 981883683135504436) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308436063486623764) (lf 1022418280549646358) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3277089) (lf 7010609507207108591638) (lf 3277089) (lf 3277089))) (node (node (lf 83417800140907063963435012) (lf 7516635164) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104703966975552176150) (lf 954865383637680186) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 745559) (lf 1022431476434206768) (lf 745559) (lf 745559)) (node (lf 3440987) (lf 990899682509619256) (lf 3440987) (lf 3440987))) (node (node (lf 33537050976269) (lf 8456699932) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819308705) (lf 126452293746766) (lf 12819308705) (lf 12819308705)) (node (lf 109412288176133264657432618) (lf 7674539165976971395084) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 8926396444))) (node (node (node (lf 1105927) (lf 981896877879017548) (lf 1105927) (lf 1105927)) (node (lf 3959791659) (lf 8043735274921919152174) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323589) (lf 1022405085738827788) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800631) (lf 7674539170375017906196) (lf 8523800631) (lf 8523800631))) (node (node (lf 1171471) (lf 8456634373) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 102259816349750) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761367) (lf 846761398985261082) (lf 1761367) (lf 1761367)) (node (lf 3244337) (lf 6936768489915630878746) (lf 3244337) (lf 3244337))) (node (node (lf 963853893275631750) (lf 1026932871938015260) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 102263038115898) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1712289) (lf 1022431477239513148) (lf 1712289) (lf 1712289)) (lf 3375473)) (node (node (lf 221207) (lf 94566456148012) (lf 221207) (lf 221207)) (node (lf 14161600707) (lf 1026937270790029396) (lf 14161600707) (lf 14161600707)) (node (lf 7584194605) (lf 7231916387398939181068) (lf 7584194605) (lf 7584194605)) (lf 954857687928700972))) (node (node (node (lf 598041) (lf 8926511182) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 1026916381008625710) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 1022401787338113038) (lf 62127843434573) (lf 62127843434573)) (node (lf 14020088513050675347516) (lf 7010591491709087449108) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288473613) (lf 954857684640038940) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 981901273039798326) (lf 1482805) (lf 1482805)) (node (lf 1108004270018969750) (lf 1130507970812559392) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3506491) (lf 6493992592248802672672) (lf 3506491) (lf 3506491))) (node (node (lf 10805780631) (lf 1026937269984591900) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504349) (lf 1026932873280389196) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099008066820260004) (lf 972891875365814352) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375485)) (node (node (lf 1351717) (lf 981879284283686956) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 8486529212276024311894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449731119) (lf 6936642382528994508814) (lf 7449731119) (lf 7449731119)) (lf 1026916381478387758))) (node (node (node (lf 7379454317793767374980) (lf 1026938371710943318) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 918833288352202804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586579) (lf 1022405086275698708) (lf 6107586579) (lf 6107586579)) (node (lf 3260681) (lf 7010456384819777716246) (lf 3260681) (lf 3260681))) (node (node (lf 1204243) (lf 954862082686615580) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 8456634422) (lf 134702591025301) (lf 134702591025301)) (node (lf 50033349713947) (lf 1022435873675477028) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457359) (lf 7674692299359418548256) (lf 3457359) (lf 3457359))) (node (node (lf 120409073868947) (lf 119854821228572) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 1035945568885194830) (lf 1564735) (lf 1564735)) (node (lf 8121098341) (lf 6936642381429482881036) (lf 8121098341) (lf 8121098341)) (lf 9060614149)) (node (node (lf 8412526037914533249156) (lf 7896017207143898185774) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 598087) (lf 1026940570264436826) (lf 598087) (lf 598087)) (node (lf 2007251) (lf 5903651735997144842254) (lf 2007251) (lf 2007251)) (lf 98964972994612))))) (node (node (node (node (node (lf 155655) (lf 8926117942) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 810743598760230958) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 663625) (lf 119855224062042) (lf 663625) (lf 663625)) (node (lf 2023603) (lf 990876589946519566) (lf 2023603) (lf 2023603))) (node (node (lf 1812062219) (lf 117655797940229) (lf 1812062219) (lf 1812062219)) (node (lf 1433647) (lf 98964368638004) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 846758100450377748) (lf 14698602707) (lf 14698602707)) (node (lf 3260685) (lf 6789122477532624715798) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 98963563118620) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 918836586081779770) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020867820241050) (lf 1022421580158320678) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3473749) (lf 990899680899006496) (lf 3473749) (lf 3473749))) (node (node (lf 119859250946186) (lf 125352379449372) (lf 119859250946186) (lf 119859250946186)) (node (lf 69823216705583) (lf 119854284357710) (lf 69823216705583) (lf 69823216705583)) (node (lf 13282196221107966115880) (lf 5682272791614206427148) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 98959536390151))) (node (node (node (lf 1597587) (lf 981886982274367546) (lf 1597587) (lf 1597587)) (node (lf 3825606697) (lf 918829989012013102) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 126452293927014) (lf 14698504331) (lf 14698504331)) (node (lf 7852564565) (lf 6789077440436839301140) (lf 7852564565) (lf 7852564565))) (node (node (lf 80999653353768227677749252) (lf 125353252061284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 1026919679409291316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134705007239381) (lf 1022425977131155478) (lf 134705007239381) (lf 134705007239381)) (node (lf 3309861) (lf 990910675344359446) (lf 3309861) (lf 3309861))) (node (node (lf 117110136283283) (lf 102259816349724) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136281) (lf 963872583295090746) (lf 66524279136281) (lf 66524279136281)) (node (lf 712783) (lf 1022421581366280248) (lf 712783) (lf 712783)) (node (lf 3514795) (lf 7674728343549600366652) (lf 3514795) (lf 3514795))) (node (node (lf 2214813711) (lf 783720901618548780) (lf 2214813711) (lf 2214813711)) (node (lf 1548473) (lf 8456699982) (lf 1548473) (lf 1548473)) (node (lf 1958115) (lf 6936696424625011425292) (lf 1958115) (lf 1958115)) (lf 8926494748))) (node (node (node (lf 1171591) (lf 112159112544332) (lf 1171591) (lf 1171591)) (node (lf 3959775243) (lf 963865985285799982) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898132676) (lf 1022418279878557708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13872496543863466033208) (lf 7010483405318030360596) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 96216999387275) (lf 8926494840) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686289) (lf 102262634922038) (lf 11879686289) (lf 11879686289)) (node (lf 5839052823) (lf 1022431474957811738) (lf 5839052823) (lf 5839052823)) (node (lf 3522869) (lf 7010609509406131847194) (lf 3522869) (lf 3522869))) (node (node (lf 1677910037) (lf 112158642372636) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559963) (lf 8486457149184428113996) (lf 105016045559963) (lf 105016045559963)) (node (lf 811043) (lf 138003474776124) (lf 811043) (lf 811043)) (lf 3391859)) (node (node (lf 516119) (lf 918828889500385324) (lf 516119) (lf 516119)) (node (lf 46734412161093) (lf 1035944470581657684) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389500973) (lf 7231952416195958210572) (lf 8389500973) (lf 8389500973)) (lf 94566053412869))) (node (node (node (lf 1646727) (lf 116555749425157) (lf 1646727) (lf 1646727)) (node (lf 33538124849165) (lf 837768490630168628) (lf 33538124849165) (lf 33538124849165)) (node (lf 101553901283135817486237712) (lf 1022413881966198798) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260675) (lf 7010609506107596963860) (lf 3260675) (lf 3260675))) (node (node (lf 9731956877) (lf 94566321848348) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 117656066375734) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691760790363645214744) (lf 1022435873407041568) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195205) (lf 6936768493214165762080) (lf 3195205) (lf 3195205))) (node (node (lf 14563877013) (lf 116556688949276) (lf 14563877013) (lf 14563877013)) (node (lf 33538661785629) (lf 112158508449868) (lf 33538661785629) (lf 33538661785629)) (node (lf 1108016365720846534) (lf 124809335472216) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506557)) (node (node (lf 88255274414894044227608580) (lf 1026915281094344748) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821732469624815622) (lf 1035945570093285462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 958547) (lf 5903633721598635327502) (lf 958547) (lf 958547)) (lf 95666438127662)))) (node (node (node (node (lf 548875) (lf 119855693643830) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 954858784151748654) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 1035953266674679908) (lf 14564270279) (lf 14564270279)) (node (lf 1859795) (lf 7010483402019495477262) (lf 1859795) (lf 1859795))) (node (node (lf 13624254603) (lf 117656670683222) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 954862085371232308) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698569875) (lf 1022431474555158548) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 7969714098252183502870) (lf 3195157) (lf 3195157))) (node (node (lf 12013723795) (lf 102258474139676) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 1035930175722340410) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832853205) (lf 1022435873809694758) (lf 14832853205) (lf 14832853205)) (node (lf 3211609) (lf 6789194542823244169252) (lf 3211609) (lf 3211609))) (node (node (lf 33537319477275) (lf 126451891093532) (lf 33537319477275) (lf 33537319477275)) (node (lf 8523341879) (lf 1035953265466703950) (lf 8523341879) (lf 8523341879)) (node (lf 892971) (lf 7969669056758351577100) (lf 892971) (lf 892971)) (lf 8926117916))) (node (node (node (lf 172037) (lf 102263507877946) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 981880382318821422) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386436) (lf 8456732792) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 134705476960436) (lf 7969669061156398088212) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 95117487743115) (lf 126451891093509) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715618958) (lf 1035926878798266420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330671253) (lf 124809334931478) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244331) (lf 7010483408616565243930) (lf 3244331) (lf 3244331))) (node (node (lf 7822230218758660702340) (lf 1026922976333217820) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511308765289750265880) (lf 981886981804605498) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810649) (lf 1022431476971077688) (lf 1810649) (lf 1810649)) (node (lf 3211625) (lf 990910679236673616) (lf 3211625) (lf 3211625))) (node (node (lf 4228128791) (lf 810742499248603180) (lf 4228128791) (lf 4228128791)) (node (lf 1515681) (lf 963886876946251860) (lf 1515681) (lf 1515681)) (node (lf 1859755) (lf 990879888347234316) (lf 1859755) (lf 1859755)) (lf 8455946247))) (node (node (node (lf 139271) (lf 117656804573262) (lf 139271) (lf 139271)) (node (lf 12550774955) (lf 981880383795314734) (lf 12550774955) (lf 12550774955)) (node (lf 8707854107422429315212) (lf 1022425976460066828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007675) (lf 6936723450620822208532) (lf 1007675) (lf 1007675))) (node (node (lf 95667109314694) (lf 8926511228) (lf 95667109314694) (lf 95667109314694)) (node (lf 3959857203) (lf 981896874993221686) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 1022407286104293408) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227961) (lf 7231979445490303877146) (lf 3227961) (lf 3227961))) (node (node (lf 2214797333) (lf 125351037091868) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 963882478497087564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859747) (lf 1022425980218163268) (lf 1859747) (lf 1859747)) (lf 3252619)) (node (node (lf 1319057) (lf 94566456344620) (lf 1319057) (lf 1319057)) (node (lf 97926681115943860034904068) (lf 116556689178708) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906480301) (lf 7969840193544191967244) (lf 15906480301) (lf 15906480301)) (lf 810743599364210734))) (node (node (node (lf 1646725) (lf 116557159006292) (lf 1646725) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 98964502659124) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912656949392) (lf 1022424877082640398) (lf 114912656949392) (lf 114912656949392)) (node (lf 3449251) (lf 990895282047123476) (lf 3449251) (lf 3449251))) (node (node (lf 10805715085) (lf 95665028186140) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 119855223881782) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384969) (lf 1022408385884373028) (lf 14564384969) (lf 14564384969)) (node (lf 3211591) (lf 7969786161343779700768) (lf 3211591) (lf 3211591))) (node (node (lf 1269787) (lf 117655261069340) (lf 1269787) (lf 1269787)) (node (lf 11658617006051033448476) (lf 963886874261880910) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 9076870067985174806694) (lf 7010402336126691033100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408255)) (node (node (lf 125906229436579) (lf 1035922480751755308) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 117656066654294) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974899) (lf 6936651389728249266190) (lf 974899) (lf 974899)) (lf 954862085975212084)))) (node (node (node (node (lf 1204357) (lf 8053506055) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 95665028251694) (lf 1384489) (lf 1384489)) (node (lf 972891882211819716) (lf 125352782200932) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2007157) (lf 7010555459613533536270) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 119855693824090) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 963869284760207412) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 1130488178931875862) (lf 46734814781461) (lf 46734814781461)) (node (lf 3490077) (lf 7010555464011580047382) (lf 3490077) (lf 3490077))) (node (node (lf 7748434236364146507923) (lf 117653515976732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 102263037739066) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510666338508) (lf 1022420481317765168) (lf 121510666338508) (lf 121510666338508)) (node (lf 3342681) (lf 990899681972748336) (lf 3342681) (lf 3342681))) (node (node (lf 18143888187405) (lf 8322416668) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819341473) (lf 125352782102606) (lf 12819341473) (lf 12819341473)) (node (lf 811083) (lf 6789095450437302304780) (lf 811083) (lf 811083)) (lf 119855693643804))) (node (node (node (lf 1220741) (lf 112159112151116) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 95665833754670) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531337228) (lf 1022398488668962828) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8121147447) (lf 6789095454835348815892) (lf 8121147447) (lf 8121147447))) (node (node (lf 918813498284261508) (lf 126452897923174) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 98964503199796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9002984002601856041108) (lf 1022408385213284378) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3457327) (lf 990879889286758426) (lf 3457327) (lf 3457327))) (node (node (lf 5838921751) (lf 102263037575196) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 102262903799866) (lf 1531963) (lf 1531963)) (node (lf 1777873) (lf 1022424880169648188) (lf 1777873) (lf 1777873)) (lf 3457387)) (node (node (lf 516129) (lf 963864884029079596) (lf 516129) (lf 516129)) (node (lf 13356277955) (lf 981901275321548884) (lf 13356277955) (lf 13356277955)) (node (lf 7584194661) (lf 7969741114352389636108) (lf 7584194661) (lf 7584194661)) (lf 94566925910060))) (node (node (node (lf 335889) (lf 8053702661) (lf 335889) (lf 335889)) (node (lf 11745452171) (lf 1026916380069101614) (lf 11745452171) (lf 11745452171)) (node (lf 5436465167) (lf 124809334849548) (lf 5436465167) (lf 5436465167)) (node (lf 14020088513050675347516) (lf 7231916391796985692180) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288473615) (lf 837764092583575580) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 8053702710) (lf 12148170899) (lf 12148170899)) (node (lf 972895731106496662) (lf 846764697520144416) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3391803) (lf 990896381961420826) (lf 3391803) (lf 3391803))) (node (node (lf 5972959257) (lf 8322138140) (lf 5972959257) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 981896877409255500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307497435301) (lf 1022431477910601798) (lf 130307497435301) (lf 130307497435301)) (lf 3449251)) (node (node (lf 11208532131) (lf 963864886579478572) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 981902374564741206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523735143) (lf 7969876222341210996748) (lf 8523735143) (lf 8523735143)) (lf 954858787440328750))) (node (node (node (lf 1384601) (lf 981902375437156438) (lf 1384601) (lf 1384601)) (node (lf 103915728511117) (lf 837768495059386420) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933395) (lf 124809334865934) (lf 5704933395) (lf 5704933395)) (node (lf 3178761) (lf 5903651740395191353366) (lf 3178761) (lf 3178761))) (node (node (lf 14027071633) (lf 837768490630152220) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447589) (lf 126452159529014) (lf 103916265447589) (lf 103916265447589)) (node (lf 977398781112287384) (lf 1022420480512458788) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3342663) (lf 7969822190140798730272) (lf 3342663) (lf 3342663))) (node (node (lf 6107389979) (lf 1026940568519524380) (lf 6107389979) (lf 6107389979)) (node (lf 103916399665325) (lf 116556688949326) (lf 103916399665325) (lf 103916399665325)) (node (lf 6913040425) (lf 5903624713299868942348) (lf 6913040425) (lf 6913040425)) (lf 9060335621)) (node (node (lf 125906229502117) (lf 94566456721452) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 1026940569324912730) (lf 4899528773) (lf 4899528773)) (node (lf 111830139851395718072385586) (lf 7674521152677973508110) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1035926879268028468)))) (node (node (node (node (lf 1204363) (lf 102263507501114) (lf 1204363) (lf 1204363)) (node (lf 335911) (lf 837765196256067630) (lf 335911) (lf 335911)) (node (lf 6107553867) (lf 126452159610982) (lf 6107553867) (lf 6107553867)) (node (lf 8121131061) (lf 7969885230639977381902) (lf 8121131061) (lf 8121131061))) (node (node (lf 42333143932939) (lf 125353251962980) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015240155279) (lf 981883683269722164) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308434414017740820) (lf 846759199962005526) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178789) (lf 990895282181341206) (lf 3178789) (lf 3178789))) (node (node (lf 83418980732527781374738436) (lf 8053506076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730988573316399126) (lf 954865384040333370) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523571279) (lf 1022435874480783408) (lf 8523571279) (lf 8523571279)) (node (lf 3473755) (lf 990906279579484216) (lf 3473755) (lf 3473755))) (node (node (lf 10478020867438799962132) (lf 8456732700) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564857) (lf 8053981262) (lf 1564857) (lf 1564857)) (node (lf 1958125) (lf 7969687071156861091852) (lf 1958125) (lf 1958125)) (lf 9060614172))) (node (node (node (lf 122887) (lf 112159112429644) (lf 122887) (lf 122887)) (node (lf 3154468899) (lf 954858786031042606) (lf 3154468899) (lf 3154468899)) (node (lf 114912724033677) (lf 1022407284762116108) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 990876590349172756) (lf 7986667575) (lf 7986667575))) (node (node (lf 43433863553039) (lf 8926511216) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702701) (lf 963872580610506806) (lf 11879702701) (lf 11879702701)) (node (lf 48934106587159) (lf 1022420479841370138) (lf 48934106587159) (lf 48934106587159)) (node (lf 3309873) (lf 7010555466210603302938) (lf 3309873) (lf 3309873))) (node (node (lf 963853893275631750) (lf 1035940071326973980) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665754) (lf 112157702864972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120960776274080) (lf 972880880249536572) (lf 120960776274080) (lf 120960776274080)) (lf 3408241)) (node (node (lf 221199) (lf 7896044227642150830124) (lf 221199) (lf 221199)) (node (lf 14161633475) (lf 1026937271326900308) (lf 14161633475) (lf 14161633475)) (node (lf 8389501029) (lf 7674638245168773726220) (lf 8389501029) (lf 8389501029)) (lf 963864887183458348))) (node (node (node (lf 79791760605869320014184452) (lf 9060728910) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 24741897609229) (lf 1035923580263383086) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523155985) (lf 1130488178395004942) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523735103) (lf 7231952420594004721684) (lf 8523735103) (lf 8523735103))) (node (node (lf 5435957261) (lf 981879282806915100) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579221) (lf 116555749425206) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108003719927611542) (lf 1022424878290599968) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3522875) (lf 990882088712699936) (lf 3522875) (lf 3522875))) (node (node (lf 12416393367) (lf 1035944469373550620) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 1026932873683042380) (lf 68723570860085) (lf 68723570860085)) (node (lf 1062975421309026468) (lf 1022435876628267088) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391869)) (node (node (lf 55528894341157) (lf 981879284820557868) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 1026938370301657174) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911023) (lf 7010429358823966933006) (lf 16040911023) (lf 16040911023)) (lf 1035923580733145134))) (node (node (node (lf 1138699) (lf 1026938371845161046) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 918833288486420532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430150867) (lf 1022407285298987028) (lf 14430150867) (lf 14430150867)) (node (lf 3293449) (lf 7674539171474529533974) (lf 3293449) (lf 3293449))) (node (node (lf 1543675923) (lf 963869282075574300) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 8322482230) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388194831515674) (lf 124809335046180) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244369) (lf 7969840204539308245024) (lf 3244369) (lf 3244369))) (node (node (lf 120409073868939) (lf 119855089664028) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638576148527) (lf 117655261069390) (lf 34638576148527) (lf 34638576148527)) (node (lf 8121000009) (lf 7010429357724455305228) (lf 8121000009) (lf 8121000009)) (lf 94566925828124)) (node (node (lf 8412526040113556504708) (lf 8412526041208705155118) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 1035947768579670106) (lf 5436416069) (lf 5436416069)) (node (lf 2007219) (lf 6125012664882062114830) (lf 2007219) (lf 2007219)) (lf 98964973010996))))))
set_option maxRecDepth 524288 in
private def p24082 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1672124c6af0491017e340805e8cf319fc02f46778cf2017a335c67700bd004e33580128ccf199c00946698cd2004a332c66500250cf6327833c868b193c1a2433f8c9e0cfa1a1c64f0685196e324865a89ff193427f45558a821552337c5c90cdd025602380949faf15347f74fc180923f5a7c8c0471f813e3e1168f8e9f17012c7c840b581e202d27c4c04d1f15121602484849f0f19447c44f7b8ca63e1a7b7c22d1ef53dae01b8f6a9e8b00dc7b7420d80960832107c04b041d08460258210842b012c10a43f1809a0fc21f9c04d07e50fbe02683ee8427012c10941fb807207ea284c6510a11141e328850686af194c1ab450d8ca21432282c6510a09142e328850a817300d405c40b7806a02da1e0c54d078104c601b8130825b00dc096412b806e04aa067c047019d15be2a5856e827f012409f41438092050a0a0c0490281033602380cc8193011c06440cb808e032a05dc035017504be01b812e8277012409d4133806e04ca2aec5490ab915862a485608adb152c2b6456b8a9615aa2b4c54b0ad1159e2a5856683f300e40fc41fd807207f20ffc03903fd0f6601d83d887af00ec1eb43dd80760f721edc03b07b50f7e01d83de869f194c1a743518ca60d421a9c65306a50d5632983549e6f19247a2455f8a92157a2b1c5490ac5170e02385c29e0f194479b473580961cd2331c66300250ef61f8854d077a1852245c5af04b6096430a84898912122c015409b8b5e16b404d8faa8b8703b404ac095019509a62e181df04d13b7e78385531dbd3fce23f84b69fe3375473981971e093fbe207841307813fb60c581971b411976324865c9fd70e1c1bf881a9fd30e1c2ed8f938c923e4a7f3c6210b7e195e32486568d671d0c3594fe5832232c27f1cea91c8206446d146598c92196279fc2411e7d3e4e32b876b9f261daa37ec7430df9366636a8da703223ab236ac18b032e366232ec65d0da93f6e327824106fe0cf2056c05f1fb602b27f0c11b0f4d1cae3a1872a8cf71d3c33d805e9fbf11a47e4cfc900bd1d860af807c8d2b1d6434a47478ec21d1c2fb4fdd8e1e1a3e3ad868e9fb71a0c33c4fd98d3607327ebc16102751b2e3ab86ca8e931d5c3a485f68d871d8436147118e9e1c42345c7590d151a0e3ad86829fab05a407a807c9fa70d8c1af87b49fa303dc03e4fcf89d619f602f867d0e253f3602f846b1f933f2433d4fcb8e223f263a786fe8d471d3c3514fc7915222b403e418782d601f20c2c187003e061225dc23d06c60d02259c4b30bfa12ea18fc63f063d1c2e3ab870a9f8b03e403e4f418c9e05d47a046df8dca1b7a7cec64f07063e723b5c76b0daa198632586610bde0cf27e1cf5b0eb93f0607580ca863f04dc18f4fbf814a0f2421a4f3788461204289850a9e67194c79983551e6e0b6416d8fb09f7b19f402f4f338ca616c412c825b1e651b3e3a786ce8da71c943694fb789da3eda39bc7370b393ebe329861305b20b6c7d7850c951b1234015475f8c462a32336c66d0ebd3eee22e85e29f73194c12a839306a53ede23f84d88e331db438c4f578ca605fc2138f571f6b194c12d817f06a93e3602f8f8d066113760868182890b04340a144838906121401544d789ba181426b4fb38bb6192c31e838d0cc1195632586551f3e18e632586390bae1982542c52b15091cd62a5854f041d19d633a87350b391c862ce875d0eda1cd2338c6710e411c6e3b0871a9f63109c7d7c42500553eb60138182877f02641df811500553eae2a6854f00553ea62de87650df71d0c37d45bd8b7a117420d80a508653e9e2e78f729f4b17447d1c64b0cc13e8612a82ac9f3f3e4c3b546b986ea3de2339c6730d710a5611d82b505293e76168833c9f37090416883449f3316e47cbc6490ca93e5638c8f938eda1d7235bc7430d6d04f606780cd003e01c409e4f91841a177c1084f8f809608342ef8004865f0cbc02f8f8d8da219f639d867c9f170edc1f7430b807208b40eb81fc86030c042ff830a816b00d413b80b49f13121c28341098216042430a4f8785a60d3a7c2c40d08dd3e0e303861309a93e06114822b1dc93c261fd84051e113dfe01b816500f93df631583049ef7075c0fd4f79845e08b413e4f7799c20fe46714f75881610342234f738ca6093c2d94edd8452089476e4f71809608c403e4f6f820e04aa7b6c22706553dae083816502553da608a8035025a12040c14f6784f21a827b2c10705f604aa7b1c6a1016e3d862e7827c9ebf0d1c0c046a1806a02d2007c75b0d410016116804b03ae0842000c00f000a000402f83e30cee1bb63ac86ec8cbb19d43ae865c9e830d0c2fa84fe8cdf077c1b3866e8df31be432e875d0cea1b543a2833d0b3217da37cc58b0b1e17dc19e87490eae1b62337c3c90c4e02942a085550e5219bc35886f91e82166c21a4f5d890e1944286842507dd3d6e3b686d49eb3192c168863d068a3d0c3304f578c261432798cf310a193d56329824f06ea0d4a7a0c5c91e813d4e16983088ab715242ad4f518ca2108c2854f4f8c960e240b88361047a0d027a6c17706893d2e1e8802a9e9307dc7a3c54907aa158a7a2c6250b8e0da432b4f438ede1b5e3b086d69e8302941374f3f859e0cf279ec27d07360c0a79dc2d106853ce63b6876a9e6f142c30983549e6b02940d04f338a163cc6246848f0055) (q (ReplayFast.packedGroup 6 0x443631e8fa2a217190433950718a96190423f9070a2131d44323510782ba04fa882cf9509fd23ce0af814091d723ac4794faf8a1a109c7d75103890e1352880c1eb140943fe32084d49fb319ec7ec50fd8b9a0a02475c52b11d543ee0458352a1f31b7c3ba8fa29e8f18a47a350f7826e3a7235dc0dd056e029c34186ba8d871b0c3a950f59f46165419e50f38d8a1ca43a482eb092a191a878c6410acd42868508fa2a1df0b3433f50ed89b21b2c09a831aa02b08f419e4f4984fa0a0c16380b6943f173c7a449a38b7240544d185b921ce0d947cb8619143d439e2dc865a934716e487389a2a1d70f542e5856305fe12e279ec1f703de3d2c79e4a0585a6281279ec4231f6a113c22380f30d4128167a9830302ca04b24d1c5b90cb63e5c1b686170c32268c5024a5983ee173413e49a385a6268c52c824f0b9a3cf2502c6190c4a2812874cf391f45439e1ac865aa1cb18941af8656a1c70f841e0504b8b9a412a339c6530ce5438617281e082230444087861484a7094c10590df8bbe0aa2228c18120860322224d0d70cd5111622885a3089110e622284390b65437616c825906a9436e0b1812ca1b31a9c37550d78d52081414380c8a1ab00b406f866aa1a7036c016804101fe19dc34790d1832e047a35fc1010316047a15cc6790d7e0ae2289c4230a25433e2fc8605096943362b88be6a19704347e050c987fa19ea863c1130c2943160ec81fca18708b410650c1895204b285fc11d001a029a85ec4cd027d42ee083812ca17304040c8811ea16f022c05b50b5812e060a859c6a70d2542c618981d10411031604080c4a15f022407380ca8cc3193c2f587330db61dcc33045eb8bd617cc856cfa321573d0c19e50a9846607f2853c40501c63f7a241c62d090612da852c5891f45428e6ac85651a1d1d5e2058756a1431ca43b8509f83a2078213ac27503f542762e3865aa137059c0995099849e0d4a84bc2db06a942560ae8140a12703a40665091813a0a02847c08b030542360488182a117046c175508986ae0b6c0a15087844a3ef2842c6190cb1420e1b690818c463da283fc5c120c541f63438690a0f709541ab5079883a10d283bc2cb06a941d62e2865aa0e70b3418d429784760a5a838c62d0c2941be052811b034541b616687488e770d7c39d506b86ea406a334c6e10cd141a61b2835f120d419e12582aca0cb16fc2e389e4a0c70f242aa506183ee0c22339c2d309163dea14cc0c308360a64339859ca0bf1af436783309f3718ac7cd505d89160d5282dc6410c294166315855aa0af022401550558b8e3e5a821c3932085414e30c8f96a00718948014f3d83ee3cf41a7505189c6126a827c5ab201941360ad813aa09707dc2ae504985a60d42823c38116711d662ee8758a08b096c1a94f498c523d22821c255201941061b586250cb10a5e06185dd052d40fe0a18485021e0d4281ec6190c462f2a81dc67f0eb940e630c8f58a06f16c4140503585a20cfa819c161028140c61c58381143940be8178ab306ba2cda817c36b06ca29d2816c07507b140ae23f84b4a05305c419f502785a60c12812c15d0275408e21681a095ab2bf42958ad4a04307dc2e685628b1b16347cb501f896a0c1427083210c8d4076239849aa037093c1a7501985a6185216fc7050e521d2424e82df0c8d119e7e48466a02f16fc80ac6211f2d404e04980cea023093c806500f811a1a8279dc4231e7540361b98f7aa0170e4c7fa46e58dca1bfa804c76f0cda3e5a7cfcf9f0cad401e2ef8566a00b1c243b342578cae3f0c19f40c784ae031c156500386d6195a800c6231eb13ffe04880c89ffb04347fdc15f02753fe635f86789fef05940954ff584aa0d3a7f7c091019d0aee33c86bf05753e6e0fb83029ed3171c32b4f658a2a0f5423f84ed0c5212c27b1c0911f213d7e04880ca858704340c042c185860b0403e45138a263d7624085049eb317147cb4f4d8b9618a41ea855a9e833f0c1a04f3f81da033279dc5110a090b1616382c500f93cc6086813a857b19e435f82bc8edb121c282475b81d603323acc23b0e651d5e1db83f08eab198c33540ad805a02b237cc6490df11d3e20e8f408e9b1944798474b806a3d8a3a2c04d1eb91d0e3278f4c8e830e0c7ac46d583321b5239dc64f1e7d12ee32784ba852b175414a413d809204f235cc24f0d710dfe1bf8f9a8e7305947b2473781163d7a393c08b1ed10d063278340823b00bc08e41e38062078a0f2c03103c9078601881e0879700cc1e543cd80660f32055c02d0155029e01680a6815300b40544139808204e2062c03f0189081e02182068413010c104420580860812090c02f02410f3e01983ce83cf00c40f3411f805e047a379c64f1e750f9602283e487cf01141f343e3808a0f8a1f4c04507d119fe3b6867e8d931db436446678e76199a374c73b0dd11a9639d86a48d0f1cec34346f18e761bca372c74f0de11b1e37286c68d6b1b9435a47098e4e1c2234bc7270d2d1cce3a187368e631d0c3a047298eae1d52362c7570d891c163ab87048e4b1d5c39446e38dc61cca38bc6e30e2d1c0637187008def1b8c37b46e78e4a1cc2370c7250dc11afe39286be8d5b1c9435646a78e4a1a9a332c75b0cc91abe3ad86e68cc71d6433146a98eb21aa22fbc74d0bed1a063a585f68cff1d142fb459d8e72) (ReplayFast.packedGroup 6 0x1247e8519182a24642055c0dd015546562019194a30308648c04bbf82ae2efa868c14f21a1438611190e0887b104421e401d824e0072178c23505e143060b390c0a13f086484f40c581a6031213ac23304e941962dc906486ff193c1bf4739806e1ce28c9c089232547de0b190ba80a3102c02844a588261292810c62b20413e3e0eb8f8e9f13102c7c44f6f80723dba87cc38321f23e728fac23d07060cf2804d0092219155e16b8556a3e73e7c88651f1832e396a8f7c1f72042110c88c4fdd82a63f728f6cf5b067943662c4858f2159061e11b81868d4303cc05d43cf8c5215820f1c4030aa602dc350842904ba0f3c86c81e2a25313041f1912909cd0f8e260845307c547ae020814d0cf541660fc905903f5078e10f855303a2078a274c4c109d146fe0ac91bea3d303c48e751e781d63ffa8f2c2e50241478e0798441216d47862cf85ab04f9477e04c80970b65155e16a802a887b10f42ab83d8a187075c861474d8e9a05f401551dd8b8a10742174fd182ba3f4280cc6532031476e20d842ea3b3400c166903a97b710341f742af855e2e142908bda855f149c28e8b8c854f0abc2d582a6a3af092c15f912b05010f6e2a6854907b547560748f5e8217058c09690bb0216142a8e9c35d067d474607791cf81161a828e6c5b921c91d061208740a3973ef438984e8a39315cc19851c784ba07fa863c115218d471604091c49e8f172c7a351c581a602a28d2c4532349470e207807ca38301147ec51bf8c8a13aa8dec6f700bd45be079916ea35303b40654285810646a213dc27b0b4a0a12241c0710669007600f801d002e009424151bb898a139a8dcc197039a0bf434c5125a24a07321ddc3e707760f328dbc191234d46d60fc90bd03f946ce22180b6a36303bc05b51af81d2032a8d6c0ef0d4146ae1db840b07ad46a606f842d0151469e04180a8a34b0fe41f151a3880619da8d0c6990399467e086813ea33b022407380b6a3371204283519981161d2a864c0452191465e00b801d00f90426084812ca17f0fe4229846485fb1a0c85f42f387720f62178c2f103f904be09782f305fa185235fc14f0d7d3dae17c8f6aa23f023404785b2823f00bc0e686990d361a3c33d8007023d08b6116911ea2fb00bc8be5195876a15941f250c1820e43028c9c0e70d410eee35786ee85430eec1ee429b85360a842d9519182020b9408e40ab84c602aa8c2c21d2309463e33c86d30655421e018814d008210248434fdd823e3f742734d75843207440f240038de23ef400183e28dab1b546ba818f1af932fe65f819b031e30ea8c6c0911f5531fe63f8cf31a4a0b9c642518b81aa31ca8c4c5e119c5461e63e815319cd2eee2bc8bba950315945405185861e0caa8c1c57116c52a962a4854b15422a942bc8aa2a3030b9c84f517f82ae053c648517d9f7a1a4408f517b81ce458265fccbf031a312a7c6c19b189a315461a840904563e328bccd250336311a8bbc039006a0a0a7c6c0330c8a00fc06a8f8ca2eb3ef432286d1066145ce692818f1975456604180a6a15315242a790a8a19b039406b8c7297d315242a58be9219a2f82644c15b020a04b2558c5490a9619148ac4aad95622ab263fd17319120b8463f517385c60b9467b517180ee07c4099516f888202da8b6c225043e33ba8b5c407080635428b4d1690332063c63d51699912062c65f516781b6038c62950bf8d1e42fa49fc93f0ae624f28b2c4af08860f728afd15f1896065c644515f8332457a030c01b00c202da5b7c6030c1e135463e8ce319c2339c3c48b6e85f70bec89b5163808600fc6325161811203227bccf790421457e0cd8c368f0b17843c24d018452087c6804c838a96323c6418c810bc2323422985651731457666f818b1985456e671818b198d1b6e39986db06852f9e6b18be58bc234825e3c5490a962f745f3857d17c9263e2a4854b131d2efe0a4814f195a014c6484b6f88a613045b74b4982c604ca5a3cbbf0ae22f1a5a2cb49168e15cc5a25145820e04c24c7c98f228a260e2bc857d130545665568aa5156315c4558515795462aae2b98aaaa2ab1c4c275405382b6014a89bc5490a9e44da8a9cd330c8a359a360cf5b0d81454600f80b6a29f32ec65a82e518f545362a98cdea29701140208ca6a29302dc00f812aa28f180c307854b0a9a0fbc26d51458a92152c4c6c98d0ae626128a1c59b09fd1e2666f849919cd12962a4854d094a0f6a3c2c28d05711e0e3c2878900f91e063c0878300f9450621d841107b144be1898c98932b00dc897498f8a92152c4c3c987132a15c44c7513f82ca04ca899d13311f944f63b786d7067d44ee62b819719253fe67fc82b6a2730c2c1545137846a07f289ac14f043e434a899ccd5199e0b9463e513184020aaa897c10701163eaa896c5d10c663e8a825c62b209519f633e84e6a257167c2d282aca2531bc438951278616447c85ec5cd0ab51ba60b090bc80a704140954051876e0f6a005c00b00a2014c269c4e7079a1ba438944d189a2134c30a51258d321a3c08e512384620842890c10502b604fa88fc1d703f1447607886a093ff189431089fe84b30b6412c834ea237172c1e88562a233173c141511782fe411288ac1671e89444e0748ffe951b16c412c8a8d0a09444621185110a113ebe3098faea21f16c412c825b0e99))) (q (ReplayFast.packedGroup 6 0x4a7c2958b14960f18dc30e8b37160e3d643ae8f391f46176458852c18c3a47f49608b39167a24dc59385b91f2e1d8c38286c5211629e42be8b330ab7172c315855aa58347f430e92c10a524a7c59252c1a3fa14a4590455b8c3a156a95fc3671e8308ec15a826c8cb30d9494681711e810cee3b7866d0b1a0cec32c5073864641ca95ed0d91f3d4aee23a858a9f3b1d742ca8f5b1f39422e30e908aa28705c412b50f18a96416a874c1f72042110c13d4f4f8bbe43c238ec76f0cda405a2cbc32302360d74175417785a219340bb871d0b2e450a32ec10f0285164632e833c8b173d3c2c5859121d23e5a95cc6c9243547ce2e891f2a56f1b141744d4da3fe00aa391c61d0e450c566a68ea3062a3c5295ac07105914ace1698309020e281281dc5412076405a845c323059a0dac84552b185b605f41a852af8c920c8c1b59254a55b0e3493c52ab857e4a2294ad2952259416e243905a8bd70c8c1c182d10c66193c36c85eb24a94aa61328432a54f0d848fa52a5804a060292ed25d0de509be0ee826ea2130d948f6928c8c7f0d9431f50efa1de4422951c3691f3d4a860af813ea53f17448045289849629628a1d1430689429611e836325123f0c19e4f4f8c921d1c3a4876f0ec6429238ec38105a205dc38e4f4387123d3c7a1912c8ab711cc2ad529d811646c294dc16f0a114a661c88fa2a15b0e1c2ed8241215944f60b88389227a3e8a94bc1b51c314a563b786d7202917762ee841b0ce912ee1b184bb21014a4e2d58280893b046c3b187050939484e3b18771214b42947cb43298c3a13941948646a40347fc9008504a3db1d747f4cf391eb643d238dc363047a171c7f4458d8e3619b42c69212a1cb0e241af82cf21b247b48725291859e4a3e1208342a51b0d9432c528b84f617340fe528986c64202943c3850e7541968328f96a50b17ec2a48f6f06050a861dc82a10a194a0e2d88425084e45dc01544bb9f8612ea940c7050ec63d6293fc18b1cd9418e01c8037061119862ec841b0cc11c9619083c90c3a1c94382906303ba19141808119094149f6320905ca4f711d42fbc64b0bed49e62ed8fa2a4ef1d7479c912ca4eb17442dc8f9ea1d343a43ae46d98db249d22fbc5eb0bee1d2436f92758ee243d22f5c5990bd549ce87987628d831b048fd51df9c3a3a8c0d68f048313477c0c44315862a1d22938c19d1b25159e90b8566a1df18dc877472388e61c8a77dcda71dfa10b477d476994ba030c5cb455b89c6156c24d46c78d8e1da2268c04d0912134408b526f8b5a185231fc2d10c4618fa936c40923953ec616a8fb08be716642f9833c8c7f11cc31f526b82ee05c44c0420b8416481a934c5530795499e0c88daea4cb0f248ed526382361ffa2adc3c30ab549861e191b4a4bf485c7c146f988361cca31fc63f0df149760c5849ca4ab18dc92a525b928247f44b752599ff6136292bc41d0865495616690f2a4a707dc4c2429593be30041018294a4a317342af524f805e00cc24f524d8b96157a925c07122a11c2622e91da8d03109c2128557005607ac18144ff89361c24340434189fe166c1a0521b8c3a486a828c47320a103ce211844f088e03cc8e791108313431c0c445978db213fc2cb87488e47138c24e471d8c9e1c7439187490dbe16641a250f38c3a43ca924c475083e13fa923c039006a09ea013c023004e0602830c62b20c141b631b906ca48b1a5c0d1426d814a172413652439cde37440cb8f009d1f138c5f94e139d1e071470952419c1a0714744523f833a3c0291ece15038a3a4291dc1b1036a37ba705cded1d0e07147054ded836206d46f6523982ca42ea91bc1931d5548d612782d306ee0d52919c9972463266c2bc89909f77174c7dd522f83623a62887c25506a53ebe8878faf06a930a628385090c2616c41aa471f8c561c7a60fcc29182a15cc60f4c238afa308a916c1dd05d948ae23a9229883a13fa88fd11f016d489e0cc819b1af51b2618d86c90ea148968fe8182a4473d240458282a44303c405d43b987720f7238fc5cb0ab61c7c2ae4fad80463eb290fc05f0e02119290ec99d12ea486e31a84e30c8d48660ee855ca42f01341f6802a841f08c4107521581e6473a790c57918253c7604c808b089939967908e6509323c72909c47509fd48468d5855aa41f3024906cba70a322fc2905c2a91f220ac27a5cf831f82137a0fcc1f90ab91d3e8878faf06ad1c7e0f78f4a8b3b10742ce87330dbe1c7c3a75209811602e2903c5df0ad148167f780cf01260d52479c8f30282056c18252038b2a3e8a7d8c61305ae3ec42865201884e00aa8ffc48d084a14127d3c4231f4d43ee1b2836311b9437687d90dc8db7193c36d51ed9f3e1d742ca91eca3fb121c79d50fb804200940c14db3814a0d9c6d9408d8172023487d46b586d208ec15a8f3704d21ad43b44f9f9f3e3e8a39dd0e51f861cea8fdc2cf06ba40a280ac2cf06b640525ddc57d17750a662ee8298823f053c08f505d8ca64172804c5b9201147ce2dc91f2825f05940974a8d84b62a32001c0450005429e0ab90a68917194c24543bd809a0ef287cc63d21f147be31591eea3f301c485d44e987f613a280ec6232039434e0a490d2a09b041482650eb8c5643aa2f5c5910bd547d616891f4a21b174488643e387f60f8a8dfc409237d47960a891e49fa3) (q (ReplayFast.packedGroup 6 0x10942be845f0a562e548258383225a1dbc36b89571e8605c41bf89a488bf0a5c22f84248993251447385bb08ba106c7dd92a923e9117e2be852b12ae2e547a192ab139910965138297870618dc30e929f052d0c562ab8f9a852f0b441c19109110909ae2ed874083eb14ac5c540f381e607d41c7826a83eb03cc0fa826b965e148458b41f58c3a07d494f8b2d0a3e2c520facb290a3e2c420f7c2b5052d03ce24881f503de09ac1be8259222e4ac418a903f071e03cc46888cf133e2fcc015838b026e138c246842514ca410c55c81310646046c7138e2f02d63f5c27b40f386fa4ac488b82590c6e18742dc80f30ada3e5c3b187050d8a1c2c394845f21162a5c3ff880108e6138c09b802b0936132424684250786438a22fc61d121a0c8c90e40f38b720df4958911704b2187428880f308be3e5c3b186c521161ffc4008d4c88bf1eb43d88d4c81e714441be92b120223dec2d285ab01e600ec2bc8a8d1e76012c02688b70c0a15ba18ac26b06fa4ac488b825903de121c1c7831511a2233c0159201071614bc5328ff51f060fb45c14315890e0df4958911704b21da43d687b124020e2c29788eb0af23fd492f899284d707bc22f8759062a267c5f9813709c6281455c82d320861b245328b6d04d60e7c81f8ea30a5e3a82135c57d183a18ac2dd83051f360c0c08c89f703ba1c8c05282b504761c1c359826a940b18dc19182cd25711b2646888cf0a22124453d857d18390c5630e85b9062a3e5c3b186c50ada2814364456d8b7218747cb87650ec61ca42be870b0e0a1acc31b849105a6410c6558b6508e6138c391921b02320c842bc8301060a430c2fc862b182604dc2b683e109912d96447889316a229345f1862b1f5e4acc0fb8b6513b132ae30e8975243a15f43918321131604647be43158b72187418a86c91f2e1d8c3628a05a1162a5c2938a888d9318dc30e8975121a04dc19182cd0d92487218ac5110b72192431b861d09220b4c8218f970ec61c142be91111e7605f424285fd08e2281483190c3062a0e7c182811921761c8c0318a7b17c527b62fe8f3a8eb307bc22f8491090e47f47ab875911a2233c4cf8b6d1f5e05f46558ab9228a0c8c08d89ed0d6215f460e8d6d14ca4afc4fb824f0b9a3d240678ba903da117406192010a6237826b6c3931fea397473986070a5e4962655c1ef08be1944169857d183a18ac8788b838af2309a3acc61d0b721da43ac8f968ed316e430e91fd1f2e1d8c362908b0eca1cc437d876914fe15f45548a89083611747dd85bd08660acc4d8809d1683093c87e47698b723e5c3b286b30ca20b4c821857d0ed218ac878904b1682297c2bc89ef16cb0db47a04a5f8af2297a5a0c57916c91da637e848714ba22b45af88a90baa15e47d78c130c822e5c3b4841b08ba116c1f084df21961352459cc8909b11d663b187290d96121c31b861d0afa262c459890d06460b342bc86470636264c270875891671944169862b21e215e44c9445f9166117c583c5290a562e0a53dc2d31e6605fc0be85cb0c563cf495949c78a5225ca459c45f23fa121c8968771138e22cc4f6c7290d961b1431b861d09220c8c166811b0afa15e4323831b05da138409a81dd09b2135c2fc86412356158460848b3938e117c8fe912d092229ec2be852b150e16ec3b986b30ca20b4c5838579172a18ac8789063209627b405282b5047609ac4598faf03ba4aca583d043146d29ee2958b40938f117c2ee4759826a1c9632084d88bbb14ac4ab445f8c3a4a7a0f7c6370c3a07bc1be8259222e4ac41c78c2d1332230c45f864908be00ac5f6903f091a11cc271838b026e3cec9008a6116d214bc82185c51956476455a41ef8c3a07bc616899908be2fb423984e3026e17745b48f590ec61c1436287290e46126c845921b02320f2455a8321204e18ac60b45dd917e230c2888f33090a3a8c74f83a107460d341b68e9113e606d42e78281215e37ea22fc9990c9222fc461861d23fa3d5c7d78b690b8a3d643b287630eba1b148458ab52086298455a82d302fa2da446088bd1332194431b8491019e2e8c061845f182e18ac8788a052096308486189f32412080c0528d6c88bf106c39486fb0e5618742a083c920fe1c942c0857f0eb217748ed81d303c2191c22f86a709ca19e20f7c1ef138e289e2958ba0938f221431b861d138e422c3639040938f271c7ac875d1e723e8c95685d91506410c51949c794f6410c51392ad0ede19b48419017138e412c5ad48858a56254a0f7d1fd110a07bc548c52917d507be31b861d242610a458391fd0a22108c31b861d09221b148458f5722223cec8ff817d0bfa184c8058529148e220c54892ad0e9a28143b781ef03d619b48324b078a52496a442c8c30a5222120fac61d160e0e3c59c8b3d126e16e47cb87650ec61bec38286c50e52422c53c81f50afa2ccc5848937162e412c2de89c283eb18748fe8b2708e6138c391921b093604642be832107862ccc18090210b9607d40f790589e4724ac2928926960f4b045838f2316794a2616b852f24013c8e5848b390c3a3d643b2857d166624dc3b186c5211629e437d893716122ce479183a1072a4a244e185bd162d3c8e59c85b9126e2c2496285350a622c5c20d845d08663c0c0cd8f22a58b24dc792904b06da270a961c5ab0ad12c1e30e92c1160e) (ReplayFast.packedGroup 6 0x3cc16888cf17520e040b883710ba6106c22e8ab90c56117c825905b0222485c4fb8fb10276022c11e8361014a01c436d846f18a1141e27b83b70a0e15e430e80f3184e2abc94686c72115141e07983b709f613dc27c861d209615e46138b9d13de3ea494644fb89ee13e42dd83b70c3a03cc2be82d1183a0d941c0914289f305dc8fe83b70c3a03cc1a28b6c89ef0edc30e80f3185a0d161b2834488bf194431582d520b50ede0bb80f323fa0e041db899e884b01c423743b781e6266416889470afa262c30e8f590eba3d6c3b1864f214a23a4825890d06460d7c2f9925486e31b042cb417782ee03cc4c08c0b06ca18741a2d28d0eba3d6c18fc2d1070240a218cc61d0c6e0c8c2cb86c30c8d05de31b861d08ea05da176c57d131505de1c08176852f0b447ed426b9f2e3d642dc8b68847318742be84f716d107ce2dd8fba83db0edc1ec417b8c5242f20bcc383253d03ce1c182970aaa07cc12e81ed01e60e0c14b912d0ee6109431b82d104721ea43d2826b02f605e4176890b0afa262450f92ab128a23c42dd841d215a186c1b885450a8e19a2176c17909220e0c89687710e521b1431b82d10646187c2be86471312160c31485cd0aba0774176851b1fb909ae212826b11e20c6448592ab0afa262218cc2d1070644b43b786d7068a166413588f10ee21b2c31b864f0646187c8368319246611e410084ff12e504a631684b1096a0f4c0944239870610940ba82d1225a1dbc36b831f04d608e428f8a37255615f45ca42398a3e2a1a0f9c383052e15540f68383052e44b43b786d705a207cc473823d0e8507ce1c1912d0ede1b5c95384f90db107b61c182970aaa07cc079829703da08e40b7837f0afa412c5fd437f8902143c283423983e60a5c07981ed05a20e0c896876f0dae0d142c7823904d61dcc39884250afa0dfc955845e89930664718445f8afa10c62958b9486ff296c51b8a1f14b228a41598fba83e703cc1c18297225a1dbc36b87730e621bec0f9897f0902143c4ab8505084613220f9c383225a1dbc36b92a70a5627320f6c37f03da187c1c1912d0ee20b4431b83230e5215f4362864709c213ec4bf89890902143c31485cd096a157408c922c83db0dfc1c1912d0ede1b5c3b986fb084a0b4454e8a8709fa09ac1a28a070472163c2cd82bf0afa2a9c31485cd04fa0a040f681f3013a10c42898a7c88631174930843086ff0e0c896876f0dae117c1bf8759206a13f628785d6863f05d48e940f3863e0e0c14b8425066e03cc27e85558c324a7a27ec4fd151e10942d88a4104960afc52c85548b6325940b8826a8aab15f45e044fd92ca0e0c89684fb8ede1b5c8fd431f852e109419b80f3070644b43b786d7063e186487d91f2863f274c9538964852f13f43a085f706ca1b7c30c84250c6e238c834829711de0c7c291897a863f0afc3168425070618dc240850f12a617647d187710d961ca418f812705ae407a18fc33723fe092c3ce879f05a2109c2cf85a30a161db40c0896f012244c418f442784fa0a040f5802b2506022c285429787060b44213897b052e250450f89850a8216fc27d442784d605bc95687730902143c78385051282168c20c85b1084e15549298f4889f70b4432792ad04d61dcc27d87708b17171437c44fd89fa1d022aac5410b82186a27ec4fd180a147c5d044fd89fa47f454844fd85a20e0c31b85eb0ede1b5c4cb83371742176489e902f254e27c43b9872b0a1e10942aa44fb8e9213f430d42979eb2162c27d875d1e723d6c14b4741884a0cdc0798bcd12c20d942fb46df86c617da30dc64f0bb609043994315a3de07dc874825122360eb418a4129825201f22aac62d090222e445d85052336168c2d8842702de3d241a281dd03d607dc2c79201182a041c30d8555078612e236cc9cd0a3e27822b7c52b16e912fe2948bd8884b0d6431b85f7097e10942b7835907061b7c2ec8fa30ede1b5c81a87410db115be1ac85f7047a43e42e8856e8dbf2a1c1bc89cc884b18dc1ac84250bee0e0c168850f09020d64283816f067e1b7c3ba85ea8e830d648fa83790e82239a38ac6411f111b6654e81751215109621283590db217dc5e685d121f208f41bc89d28bef18dc2fb46d9884a0d6431b84bf151e17de30c870a897f187c25f45d782de466a25fc3590c6e0e0c16885f70db21ca436586c5215a109419182eb05d2191c18d8319043e03fc0a38409097e07442738fdd0e2a1ab410385d7227919860ba92288bd744b47d1856f8bb22e82212c3590c3a19841c1863705a217ac212837924f62784602823d0add1d6654e89e1252a30123a0c383206a47d40ba89e08cc318dc38545978c3a0b442cb45eb8c3a0d641c1863705a217dc2f584730e1619845f58a950ba20de487c823d13ad198631b83590c3a1c2c168838321b247f421283790e822d9c4f8823d0cc22e823a0c6370c3a1c2c16885d121f208f489e88e6884b18dc1ac861d0e160b442f584251216174489e470b85a20e0c86c86571f3a4af2364cdc51de60634761456f8ba243e22b6c35d140d13fe3209206890701cc2414297a4060d12079c29701e513de2a083c909fd0dfe4d7835d11cd0a5e1c1829706fe1094896876f0dae14ac4ab91fb150d117e1c192a7202a242a212cab30bd60d744cb437f870618dc30e90e5253e14ac5414297852e)))) (q (q (ReplayFast.packedGroup 6 0x19fc35885ee8cff1c74295867f145d1b6e38e856f04da03cc36d8a128e3b410c38e871f8a562c2a38ec26d01e61c0e2958ad28db71b6c48c46f987924004802901c8dbf15f458846d99e723eca360c57d174119fe12d871d1f6515be136856f0cfe18cc12d862d0a5628ac358c71d084915be316856e8cff09b4821867f01e6096c316857d15bd19fe12d826d0c5a15f458d45f38a4614a45d545ef9582410c50945ab8bfa17e426a459b81e624822c6c36d06c624a22b3d04311d515762958389157910c61b1870a84bf166c12f434d81e242da19dc36502e23e7c2f7825684db0d3419d826d0c2e10c42ae838907222c4c8218a348abb17448048ad688632e7c1a6c52b04d90cee136852b174909b612d862d17a230bc1368c09133a05cc80b875d0e3249245d3426d86762cec2fe826d0a2247f47a88ba717e2410c5318fef160212142f9426d8c5a2f4412d8b6b079230bc61585b704da400219dcc2f067630ac30b825b185e16dc32b875d1eb62c0418f899c86770d944ce426d8eca1bec3848ba684b718ac12d8c1b04b618ac2958b9284b718b412d862b178614ac5b8425b86761d7479c826d04b618ac218834d04da18ac218825b071e2852218c33b0eba3ce412d8633084b176c94c434da25a295a19dc33b08624004315834d138a420c49e434d8c5610c430b825b069a27b44ed908312ed0cee136825b0c6610c431586170aba159c19d84250db10cee49788ed12ee176c1c3833b2575159e218862b0c2e404491a837d02de3e5c2c485b91f461dbc2c68bf68abb10c4800862b0c2e15747cb85b916b51576315843104b6185c8fe8f970b7214a45ef434d8a3e41544e5426da08618ac358825b086218ac2dc826d0eba3ce436f912c84db10c430b8f9684b718ac12d8b970a42149c2ae425b8c2e18ac218867f06e61be43b287310d661bec12d8567069a410c52e8b5f0b8a09b42d5859f182e2e5c20d81f308ba0acc848843284db262c5af89eb04760db413682b5182d16ae2ff862b0cfe0dcc218856702de2d7c2d58bfd1f6a185c36086f90eca1cc412d90430c5a17e460b8703073e1c7c13d830123f202da38fd0c30ad11c0e15981f3172d1be67cb85b9182d159e315867f06e619fc45688a90ace3ebc5fe45aba4563e54800425b8d8210c431585ff0bf21be4599900d06e60d442d5856704b62ff237cc62b066e19fa2b3c521172d096e80889eb201a096c1b982592086297445492b115ea262c2b3838b06da2f8c24290f68db7176c120838706ca1dac21246d99f2e16e459846c18c561b6c3608bf50af22fda360c6d90d8210c431586170df21c0c57983910b721952381cfb30ede19b42bc900116b614a48fe8bde8df32bc460686f387224a7a36cc62b0db11b6e31585230db3304c2bc8c1686770cec7d146c386e60d42360c62b0d821b0c52e44fb89f61432361c6c10c561b0a360c6d90c561b0436c90430db51b7e1c4838f15851b6e31585790d611b66315852b14611b0e821867e8d832bc40bb90430bad1ac6598817715e510c63158431183919fe57a8177166519a65de8bcb0ae62f12327cbbb168d189e49681771231186e2bc85711831097e12f84348587024416145f7881e0fc22f9c137018637ea2f5c0910301175e59a852b161d1706240850f0a0916c613b91e88b33104c01d804701d6061a2cbc50f233614fc2c7c1631e89160e16d83568abb2ff48fe8be28ab70fec89445559e6e0da40ef92b70ec5141e0ee83ce89f7023c05c44f9880210148ee44f781fe45f222fc41d0e6511263089284884b188c94643eb880649a21dbc197247d0dc632890f085e3189c83f41d983b20bc21a2c04308910c960aa8f8c85bf187c16f431984c60ba218ac573182d09be03c842484d70de418a42398af215cc5514177868a18740798177047211c42f8847317da25d45f983b70afa1d943b18be30df64abc54b8f3b04de2d4211cc61d01e618dc168864f063208e413587630eba1c1439487491eb6493c1b884e32436126c19383250806117c2cc85310a5e14d46ae83eb19c9117e2cc924f1aca14dc29d8d6119d20fae07183eb0f5e3f621f5c36524b90dc632782d10c3a18dc0798319047209ac3b186c50eca1bec81d834517da25d45a88be30b2e2a5c137d04b13b216f45c2423986320d140798bf309c608e41b88c2d16da14c4297826f1ab90dc60798d650a6e30b45b68d6104df11745d442398c9e0b4431b80f3068a0c645f984e30c3a1d243a3867f0d621d4c38182392436126c19183c3185a267c5b68c1d157216ec825862b13ee158411e80a506c209ba18cc1770c3a03cc31b82d10c9e10a42118511063240ec1b884e3076e1d8c38287290e92493c24d921b0a8a35941e1840307960c9c19285370a761abc6b0844719d2038c2e588ab0ced0ede7cb928d0b7226621b8c3450c3a03cc31b82d10c9e25d494683650ec61d743a48f5b0b324a6c379431982ee1444079837109c60edc2a08d650a6e233c468899f183a3cec88883190b96123c55c8f1d0e3d0ede1b8861d01e618dc168864f0e8e19fc3a9870324360c8c6168ab90afa156c60e4371868a03cc5f94345876e05dc24386510c3a03cc8fe84f709f213ec2a48507068a233c46883eb07020dc455c862b08be4a2482d43eb8c82121c26a83eb009a13642a485bb0ca2) (q (ReplayFast.packedGroup 6 0x17ec224830312720aa257ec54b0a9e08bc1084a7b94f6335256fcc990372318255ec0370a9e1534048810700552a9e2dc85bf182d24f630885490a9e17ec3168303060a09d449e4aa395222ae453c836512192a46548836b06ba2cf2548c99f06be24da541cc9b0aca329a53ecd271a0e0c4c6514a7ba25e3342531cd2519aa06648bc8995190929862d7861107420ea41a74a5d945623a2178c2f117a5290652b8d5692df2904670431592de15242a58747062a308252dc409080e357a52cc5490a9a450252bc5651a1929062b28cd0946f100c2048d52946b152c2a791229467152c2a683ee8f131e2463e4a3185f244fa517cad116962dac0bb8b08945728ac59e836d126d28ae1b18361133d281e5038197031a31ea49cc5490a9e24e2514cc4b1a6e10b469e4a27987a334c1318cce944b0a346684a15992a31740d68cb0941b32d465c826318750b866678cd505c23362503cfe518f92816111822719e127c61e184b6887f10fc1ec43f18a96153426683f093db33bc2a98d0893c312a44b949db8a2a0f624e9d14d199d27361728cfc938b0de40fd49a59aae353c2168c4e9313039c03e4985898632724b7c54b12dd25ce20983da92df25bc2be8571184925be2a4854b1e42306a49ec105013509ce2a4854f04e624e611981fa91db462466948d199fe154c6aa48c38b5a183c2a485a10a9a17ec2088413089a12d41ee48bb801a434245bc10d231922b693187ac9157267455b811b17a1202655b8aa90ae62aba3d8cab9133e046c5e946738146418c339479f932626742bc89988eeb0da41b687828d8f06140c084810042480232fc36b0db919561b590410d8e0bba14cc29905e7289c61642998eea0a6417987b089bf012402684de85e70bcc56a838f0a5647f4328865f16e6254c59f86230b8a1e7c54182d321e219545cc42f395aa17e405188090a1e17042768fb70c520bcc82684b29013028c2958885150614ac5b9852b23fa1e7c59f4801859a0c8c87947b18eea0a643d2c5290a562dfa14cc2990f231e445f64299a3fa26645b482990146165c5e78ad501461e923d4c6071e950a665d191fd16d217144cc864915aa197c5e782990f4b2ad43cfc6590ec61b148458746853347f45b488bf11860dcc16990431f5e0dc43a38a61256630841c585730406150c60b829903ee08ec4f9465f890e194428784ed0b2e12d425882d320e2413432f459789020dfc28785c109da165c25a84b30c520bca3c8c52717451dd659c876b8a562c422cbc4ed23fa014c7a2859709ae01c47c242f389da3e1c8fe848705e601e42058f450b5612d2246cfab0ca2028c30a848d0902440401546c3809a470a360c0e90ce3120c1d9466185a61b0a32fcf8909ad16762ed86f88b131b0433883610b3a198432f85888b3b08f41b0864d0cc217242f8859c8ed3171c95147598b8e0db432b4747985614ac5cf4743832e372a3a0c0c91ffe4112206c40d07e11cfe328926f0a191cce15a81f28e4315042df87211fcd196e3ae865a8e57171492b471d85ea12e237ccf930df217a485546f99f4617947c946df8706443236ec5b90cad1b6e31e90f48d830d8c2e3823d0dba1d9c0ba86570bd20d0a358c5e90cad19fe0989145212d19662e290028bcf3ce47d2459586ee48d416990611f36287c91c4591811600aa2c4c5f50bce16542c485908bdf17bc32b462d814600e401b83068c57028c1699063221517be7e183428b27093c1bb8f608adf15bc573458b95f605dc59b456f82ee2c9223bc73f0cda40e2236cfc31fcd092628884230492113c23691ce84b7096c5d4426d8a422ea212dc521181509262118511088d07563b19000814709b412d857d0146092423b8b690c5a2f3c0ea8ba289cb05dc57744a182ee2b6a24dc37306a911de4f6826d04b615f40518437980e10d62908ba287732bf40bb8b3885e32cf40bb8b02849309b412d857d014630b20eac41b04b60f2421485bf04da0b7430b90170afa19fc3b287630e561bec38282f1086a49940ee80df03aa0924270852f0a76126c2508edf08ee065c0a791248493106c051825b079210d404e89991f7e028c31685fd0bf22fb44f984d906f209ec64483ad06010756051862b0c5a17f402883b907ba0f7c7eb85ab17d9074e2908b42814717f42f78f3b0b16028c0e98389071e410c55d41d3814617bc2fe8f3b0a5624e4051858b04da074c2f785fd1e7614ac319825b0c2e405c3ae8f391f46165432c90431609028e30b826d0c6615bc0e9825b079240043b187050e5213943b2872b05e200c42c0857f0ece1a5c3ae8f390df615f42c585bf0bde17f479d852b0c96150416e85ff0d6210642c985050a1a3e8c0b7837d071206dc0e4838f1012092421b80a31f7a19dc368800f0656191c36080a503c207543a48495033e0d647fa86de8d83410c49340a38142028c493901111b509262158fdf01a242dc7af82488d6300c421a842f01be11a437f86a31fbe00240f080a50f211396272864702a212822c5c26d03a6096c2b7852b0c66162c800857d0eba3ce42128a328b1717bc13681d304b617f479d852b0c661ac4512425f871e2832124c5351ad5074e12d826d0a561b02042c6fb0e5616fc2a083c90836162c178843503a6097c2c0808503c21a8c124467f89c61be22f7c52303ea09b4319825b0db6) (ReplayFast.packedGroup 6 0x104421f440d881a17dc39a857f000e164439b47859ab6131c6574737838a32ba39ac0070b5a183c2a485a10a9a17ec29a88c307b60f6425a853908991a8635084c10986329a350cd59098e32b22fbc40d007e001c301860f0a92152c63e802f0aea338c7c480d908ae33847bb8ceb094a339c26a815309822dec5be85710aee3f7a2c8c5490a9a022c221902d236515fe024810d0b2115d652c8cea88cf102c519442b8a92152c5cd8b930ae215dc233440d800e041c09684af19d614f4083812d095e152c7c480ff081904b61ed8079025910364f0860f0c06152c7c484d5020e00ec2a485a10a9e15346b38d5b09822df44278fab1e3a0f6403d85650422344207fc45708b2355a003cd5501fe06ac0038cc2865b180c3078049009a136a155c04720ad0a3e1f984168513421c8aa4203820a3eaa0f3c5490a9624fa0f0c2dd00a504e60238abc8023152c2a6840c800f001c6458037036206d46528c6f009222da003c0071a9207840db8cde800f004400381e119be066469b915d0272313439b810d16bd078629a8d5482730044003819719be06742ba40ff8a6a337a008cb471a56046411382231a321b3467c4007827235445a38d2b02a2001c65280ff03c231340f3811d0d22004435286a083cf2d1c69585490a9e0b7417282e319f234dc13c81fe83c3001c65280ff008204e46a88b471a56054408c802f186615242a780df0022047416e82e505c633e4366830b03fe3464684916b04ba0c4c2f080ad15e60ae457d842b051e0a24390401180822d1c6958151005e1a448b58fbc800f04e46a88b471a56054408c802f0c22152c2fd804903ce15fc36886910e6a001c637803f0cee003c1558cf9060e0b948c8811d198603f400881e103ca164462682631a3224141018573065916462a7854d006a1642155c1391aa21cd401781e7168e34ac0a8800718de00fc33b86830afe1a4402481190b4e16bc2a4854f0a9a00e43668d190bee0b7408e80fd001a04040158cc301163134053825d1ede342415585e1051a23ba2fbcb4702321b3468c803f1a56054401785490a9e0c2c0ff8d0904ba1e12003c1391aa21cd42bf869103ce01245a38d2b02a200bc2a4854f0f0e34640038cf9007222dc6618101023a0b74171830b03fe34dc684825d04f2081462686830bed001e2bf86910f0e346409c8d510e6a079c0248b471a56054401782e5232204746618007002222dc33b8035001e313413181e08f0f01245a38d2b02a204643668cf905ca464408e8cc301fa2cdc45b473581ca038c5898d188aff04e46a886a50afe1a8607280d9161e34646378d090d2b08bc343c29d0e6915fe01781391aa2079c5a38d2b02a23ef40218d09168e34ac2a4857f061633e417287868aff0464308854b0bf6001418341e787ea10141fc8b111aa504e609c8cc302022d1c695815103ce0b7408e86930da6046430885fb060e0c142a580051a1246146a4857f072e337a2bfc1391665079e09c8cc303ce06ac66f44418afa2aaa0f3c3b10d2a33e409c8cc302022d1c69581510afe047434886871a32079c62682630bed079e0f386a1088235520f3c69519f204e46618101168e34ac0a8857f023a1a4c36986910d4a08ac2a5825d03ce24145a38d2b02a2472234ac139198604045a38d2b02a215fc08e86930da604642a486cd061634646848f6d061e0e8c6a445f781060374053457f8272330c5a38d2b0456054408c802f0a92152c2a7854d05ca0b8c67c8d370d9a07f40ff82791a3201ec12e8c4d01ba4564598868482732d1c695857f19be04e41718575875634da09ccb47023218442fd8139060e2cf46958575040623d22baccf9189a16bc2d08d1904fe098c46941398afe337c59e8c4d16ca2d1c695822b02a200bc2a4854b0a9e04e40ff830b04ba342417e80430cee24142ba8902827304e46378b470c2204642fd83050afe337c2d686950bee329234ac10d220e0dcc299876d030917de0e183971a9104e65a38611023217ec18280391a5605440238091116e3eac65280fd0bee04743468695146e04e25b2c0dd076234622bfc57f01b603546268c6f006a011c45b8b5f836232922bfcb471a5605442bf81cc946f15242a5854f000a34241898ca5021a04ec03b89c48aff2d1c695869b0afe33e45af82dd146d2d7e5a38d2b02321b3468c822702a200bc2a4854b0a9e15340fe807b166343245984a37968e34ac08c857f19f21b3468c82270d361a643478151005e047400380ff0cf628dc652457f8d361b3c34c800f0d1e0544017822305ca04741988007002219ec2bf81e4968f0ebc66f839f036e352259fc22921912cf68f18d54966f01ac09d4b35853e3ffa599c1ab19852c3e6a885490a9e039406c80df1a3231bc62680b504ea2c3c69b8cf904ba4602598c3ef1a9d2c9600f813a8bef12f42a5854d0986131c6a985f71a9d0816021821f0ced080e6458afd1a1218442a585fb06420814366820319f20c1c1728904840b081465281b116250816826820496270ec466f420586421b34102830f0742352251bc3f5146e0ff4588c3f11a9d1b3630885fb04e60c1485442059916054410e8cf903a20b9410286a90d9a0caa587c089223902d604480b4961703540708c66961315cc2b88746960b06b462e4adf95be11260d281a718b50aa62d385af0c22))) (q (q (ReplayFast.packedGroup 6 0x15242a685a100c616b422683d908160fd41ee84910136055c09284e70e261c4434d857b18ae356c016818d033601146658d451f7a3dac1158d328af7038c0e64125800e15242a685a100c616b422683d90816049217bcc3f05f6311a092c4c11ab5018e0328007087e018c066c0e31ac5018e2a480070c1e17ec03184b500a2356c6b384c100ca001c21f8a5b00c645fc06685490c1e17ec25a80511ab60114649802f1ace180c26a85490a9625b4092896a819b001c031843f00ca0334144cccb0316324a092c5770ae6472a066cd63192606646a285b1074e0332031c063000e10fc0328125027242ec4ca849100c210a4026857f05fa296c14482f70af61c0438b846b1abe355c8dd8ca88af700f42a485810ae615ec3bc805e8b0300f42a4854b113a1dec2c0805e85ef15242a5857d0af22272144c04d0afe0bf452d82890e021c5c2758d5f18ea356422a846485130134025803d0afe0bf452d854b0512340402f87770efa1dec17b8a40851315fc17e85490a9e09d4144412580c6001c21f812505f61a8c09980530922263c0328bbf14b6001c36683a70d191b362a58cc9196a32540188225008219f425e84c50eae3312351c12500ca0be44c78ccb0d1b063c6a242038092080a092c98f00ca001c21f8ccb031e358c6a283a90199018e003843f14b600ec30785490a9e15342fd807900ee018c038814507b60f640948491096a04940298ff703fa454c144cd6719fe0a246574575880a11947e584e68883038406d8c4287a70bf433b86830152315a1a2c3fd0812356217ec157029232b217bc5e118ce115468d42bd808a010c68541b98372356a154c15702d70554698416981c6462a066d15317ca1d1a055c5490a962d845b1857d16b1019600380ab00ca05ac1d5816901d20e8c29e83b1075e16b42d785a1215e0334065844d05020aa400f812b013509de48b80f3125507865f48bc70af215cc5ef416b8a6a02aa0a3c54b154a110439a406581560194003814718ee129463a8c590c2217ec1d583af18da0c1463482e31561051e63b85490a9a459413b8c3518ba263c0ca83ab18d902ae032800718c215d40b58ccf044a00c4023803b0a96153c6718407028e278467382bd19a60bdc07280ab0d4647ac64c81051f560224513912319a2078484f40ab827232c43428ceb0a921534257916507ba30f4214808301550af60a38ce30a92153415e80df187a459467542bd82d6333c34a8cd103a203ac0a389e119ce338c20382250062011c01d854f0a9a0af461e80890056041464c814d068a0c5c1898cdb073e335215eccd10086338c2038ccf044a00c42a4854d05fa19e435683ad19aa0af404e8cd1044a16b42a485a1089a12bc0288c8912de42c464c42fd93c2339c0ac814d19aa326411b8f7f05fa0f4c64442fd8a92153415ec3dd095e33aa0a3cce3080e31f417e8c3d01be051c15e815102a633542cc8ce6857b05ac667869519a207440218225006200ec2a4854d0cee1a0c34782bd196246dc36690b8857b1a5466880eb008e024445b8c99068a0c5c59a8cda828f338c17e8c3d01be31f4203816b199e08940188047007616bc2d08cd311da289c13f87c50d1a22dc64c814705791b36248842907b91a3661e8a0711c5127e66d8ccf0d2a33440e880fd0112039c63e860f0b5e18442fd8c99022e0c5c2d890d719b20c241a7868d0d3e0b9c8c0811d06c2299a17ec49f233905ae0b58cea85ef335432282f682d705ac66a822b0aea338c20385490a9e15342528ce702b2191417b86cd04ea09cc49c84af027230f466c825d07ba014465880df085233840ca804501590bde476874682d715d467185490a9e08d489b82fb03f60b7417b8c7d02d6339c0a98ceb05fa1a1e221919c85fb00bc66c825d080e16bc2d08c3d0502037c0ce82fd040a1a1c668416b808e00ec2d685490b42153420984a502d60f644c4844c8e6b152c5568aa48b6f102c4ed805089ef1d1c5f08a4917de2a4c59185b7250d0196003806509ee152c0038f890a7a03fa2fbc21b04ca0a3435d44f78a963e2422c8ce0893f110c675442b972a272c1b18b0c881b051c27b406580ca152c4a88549129e15c44a94277895e47da0dccd67098a32ba0bac473093d026e30785490a9a17ec1ee83d9082612d2032c007081a0194658809b19d610fc67180d9007e15242a684a522ca110c6738c7d07b210240a9802f032601d466c80bb04ba09e413b8cd31dba23b415e409b996200fc2a4854d187a00b450380d3032a27846758cd919ce296423384af14623c246718ce107ba335422a842902b219142154065881a001c2fb8535017a00ec03280671186026c08281b9199501962d685490b4215341ec844d0a720f6c248854b1f12183c01f80bd007617ec25a817500ca085c04d81050372332461d8cc5192a0fec01680d3029a131433e41b9837232ba0bac60f07b616842d685490a9a0f6422680f702d2152c7c4850b00763f4439b807d228e332c6ad8d67195e131439a887b02ea20920b4c03b0c1e15242a6807900ee018c038816907b61e1c1ec45f7800e152c7c4840d0bed1e1e09487378c1e17ec1e984b502c6465c09547358b5e184424d45f7800e15242a6873513c24594665860f0c0613542fb47358a6a332c6498193075635122fbc1b9224232ba21fc5490a9a) (ReplayFast.packedGroup 6 0xfd403f800700c629646af80e314b602b466480510b223152028c00100ca001c0318a5914b645fc6488d5f01c600341fa807f005e19dc34790d321a232b407e8ffa80030034003806314b2296c1fa807f00ca055c19085490a9a000421483dd092212bc02880ab025a19f409284c11919049603f815709220c84096867d131e065c2608c4e8157018c0038a5914b600341fa854d0a92000421483dd092212bc02883d900f201d403f806502ae16448ce80b7003e02ac01780ad0cfa331425e84c5027e3252055cc7b00cf069c62c4051800e29640328169233a459a000c00700c62964032805100c6001c52c8a5b001a0fd4000807f00ca055c19080ab024e04b4033867700be1a0c3808231024a323466284af2471049652c8263095e059409290bb08d617841d68cb884c7114c647406780fe01940ab8321025a017c3808066824f001c52c85490a9a45942218c8f191a11548ce8c588157018c0038a5914b600341fa807f00ca055c2a4854d005e017c33d87010d36000c033844307ba124433e8fcf024e11ac2bc80aa80cf001c52c8c5308d617841d68c42800701940cb81cc800301fc03281570642001c52c803b0a921534001849107b60f7403380790886459c096867700be1a0c38084651aae314c1188125198e065c05491c5000231cc26288b7195108c60c691a6825b00bc018802d05ee30da03fca350579000e0328157000e2964001807f024e119437f87010e2213ac0ab85490a9604b428a8bbb1092212c853412d906a20e402f4127800e29642608d56815b062c118407f800e2964032805181a205a48b380892365000e0ab84e70e1a1bb400180e301c205a46ab8d1d07d21a5452b400389ce1c4c2ba80031aad0036003806300fe003403282a914b2296c2a4854d00a2124425780ad1a6234bc6238c8501c6110c01783d9081634b4022867d0cee13143478c9d0d7e15fc65d40ad800e018c52c8051095e049c03f800d00ca0aa452d812d015908c6080917c815b018c00384af0922296403280ad01c605a428a919d18a5049e2a4854b005e32443228126825b001c031807f001a15242a5803f025a19144528b09116104b662a868718e902b60318065000e19dc02f868f0e2e46fc6488c550d7e16446644051800e018c03f800d00ca0aa452c8a5b0a9215341ee80510852110c6278c5518a6311c022864501c614440568c89186e00bc11840ad989e011462a86030c1e136c61c84c5110e472a03fc5af0a9216842a5854f042e08a41158225043e344c6798d0303f609cc7bc400d80c60194003800d00fe065c0c68c85197612bc083812c80ff001c0318a59001a019406d802d0552296c03f91c11a59003603280db005a0aa4003806314b2296c2a4854d001a02b464884af07b60f7402880790852356485d90c919921a140c682f8815b019406d802d000e15242a68645015a06342db8263092212bc7e780451919098e52c85490a9a0f6c1ee8079085214440928231008a452c6448c8c846315242a5805f23961c0423584650462146460042318ae214645fc4125991e42ec66340ad8c8a02b4032400d80ca036c01682a9000e018c52c8a5b032e01fc0068645015b1e8c7ec400d801a356203fc5490a9a16da006c22b00ca065c06d802d000e15242a78045219219dc342868f00fe1244868812123ca003416e8cfd238e029a03fc02d0cee1a3c2a4854f0a9a0f6c1ee807b085202a4056800d04ba04740fd89cc80c701fc30785fb000e049420883db096a12440328063005a036c0c6819b1ace332c6a2815702723dac63b8d33007e1024094c64504563f3a031c06318ad049e4578b09114101fe09280630a96153c093807301f2084403f412780ca08c40ab85490a9a001c092841107b210a430785fb07b612d4031854b0a9e04a422081270422085c62b8d2107a6451c3ab83452296098c09c826687a7049400384110bf6049c2a5854f042201dc30783db096a041409d41278252018c03fcc571a02019403184410462055c2a4854d000e049420883d90852183c2fd83db096a00ec2a5854f005a0f4c8a38757068a0af433b80ad0d06097405491c500fe020c2338fab024e041c0ff8a0c88cf011c63b41298462018c2a4854b15fa04a4024804d065a1e6c3cc8795150613142bb8467189d04a657e8007024a10441ed85490a9a0f64031803b0252315c233cafd00ca08c40ab85490a9a001c092841107b210a430785fb07b612d42a5802d01b60f4c8a38757068a0af433b8683015247140418c770272332a1e9c06501b600b40ab80070076080c03f80a90d06344420482048253183c2a4854f042e45b409481fc84c700b42a480ad0cf6097413186851ede469c65a4267805a152433d80ad0d0a097413191c51ede318a118c60f0bf6001c092841107b612d42a4854d07b210a40318c5500ca036c17c868307ea00b411883452146343c133820485f302a48e2808318ea04e4664426798aa16bc2d0854b177e0aa417c82fb0506350467e826711c108c6092806318aa0fd41a28d59008a019406d802d0a921534003841107b210a430785fb07b612d401d804b08ce31d407681390d2a332468f8083045202a41e9868500a608c4094446781b600b42a5854f238a1a141088231842e08c415490c887eb119c00341259ace01946b180e3000e)) (q (ReplayFast.packedGroup 6 0x42bc02740558a6a111a027d0cd18ce036468e4013801a001c06880010c1e16bc30885490a9e016402a801319c603640728c6119a6022434a803d232609d405a8cd1022e0974667835500ce013c89f849103c5013e66c82e114f6299c1b288f48027001c02a8cb10206003404d8007196200342a4854f007a318406b808719a609d46678afd00c600040038ce1076a013c02b803319a225bc0e880130cca1bdc3559195017e081a02ac007001a015403f8ce280ab0034003805500ae03442a4854f01590166006800700aa015c06885490a9e01640548ce3015b03640728c6119a600f409c8275166a127a054c00d00b2001c03fd1e319d50166006800700fe00f402c407f80fe001c006809b803e45bc675407f800e32c400685af0c22338c06c80e518c2334c34a80b519a233641aa809b19b60c5c19c8ac880cf001c667869519a2074430885fb05ba0c0c84f869f00ce0e6c66d405995be32c201ec0350a9e1534155400d801a001c01e80590a7214b4675405981be001c29d8ce2807b180c30784d9001a001c01e807f015202b402c8c990a6632ba056cce70a66359a054c001078616b42d08531089d016606e80d3000e015402c80010a92152c29e8c6119a6338434a83b5098a25bc1f38b4d17ba1bb41e4870d09cd01fe00680d301be32a463980d1037a3d7c663403d8a9615341f9400d801a314c0728c43000e0ec461e400d800e30f42998c56800f036c0068007036230e2003c0db001a001c8b380d5186a1a546208063189e159403f8047116e00f203fc0010a92152c01c889b0aa630fa01ec0db001a06ac61d400d800e038c068803d02d202d402380890d2a34f4686807f0152331c00681a91a9502a62a7854904ea33ec4ca8c8f230209748f4409b853e45ea03fc0e3007a153c003854904ea33ec0b486951a1a0744023803501123eac07e80b500aa015c068869f0d4a1a4403f8ca921ae019c1898d4b073634ba03fcd3d006a15fc1019169191e0b9c08e406780ae034418b90d6807b001c57e80d5007a019c0318c710002001c2a7854904ea318c2a98c650aca0eb463a85490a9631a43228c0e80cf035401e806318e20004003854f0a9209d46318553006a03442a5841500ce316c57e8c650aca22740c38c6906262bc2033c4150002035401e806318e20ed4003854f0a9209d46318553006a03440248161030e01f4634822f18ca159403286eb07d610a4237406583a2016402b86ad0d4e1b9c1048d750646161a031c54b0a9a2f6a01ec0891f22001a006c29f0191001e07080e31616110468e808922de3482000c06500c6053c017803d000e000425289e1013610a44b98491001a10fc220913b07ea01fc34c869b00ce310c59f8c4e80ff0194003800113c21294006843f227600f42208063029e0732033c6830d1e22ec054400d80fe00f4033800d045608a46894067880e0482006c00d00ce001c000806312e6124408f8064801b019c2d08007000212944f0809b0b5a11340328063029e00bc01e8429001a358c2bf84071a422f94657822908d601047e4407f807a019c0038001094a278404d806500c6053c017842912e6152c09080ad080e13b43ab8be500fe3f32056c03d0157152c2a7821704223402033c03d00ca038c0708d1c80a303840e6403d807a001c00084a513c2026c2148973092201940318c5701b60fd46ad805100ce332a028c065000e0004252803d18ae036c4f0809b00c6053c017805108520ff40558c77238a1a1434190c9040a08ac6888a351a6502ae0038001094a00f462b806312e61244032803b008e1a5445b8d11226a32ba033c6bf20fa08c201ec007087e00042528065019a00f42d880070002278403280ab18f642bc03340ab81e202ac04480ca815700f42d880f10a9e152413a8007087e00042098065007602ac0c38125015a069c64a854f0a9209d4003800113c203c401d8413030e00f42d8914f087e331c30885fb060e152c0b083f100fa08bc65b8cc508aa2a02056c065029e001c00089730922104c6348c5d18e6318c62d822307e231c402283f9015904960328135024902ae0328049015604962248b048157019462d81a7192900f6078854f0a9209d4003843f00a20004209803b00c602ac2cc803d030d04860038121000100f6026804b007a01240328169000e00042528d5b024a31cc0d68ca8824b001c0008973092212941fc8cff195e344410c840c824312946b140ab800e00044b9849100c60144032814f0a9e152413a89e118fe048434986d301e210fc055805701c605a469780890d2a0cac686830f01920a7c6a540ab800e00044b9849100c60144032814f0a9e152413a89e118fe048434791a080c7001c00089e1094a324a028c007000212944f08065227600342d88c93000e0004252806503323512006c007000212944f0828900c9000e6298197191d0006000800d0006014202dc5490a9e340413a916c80a3000410f8051001a019402d8057042e15242a78a35190231048b6913703f60b7412e91b88007000c2a4854f04ea28d468040518002003417d8003946a45b2000c00d000e018c0328001000612bc0b290bb199206946448cac800700041fa8d5900ca001c0318a591abe038c2a4854d22fe324401790c90d36014424883dd0886000c62a405180023244032917f001a) (ReplayFast.packedGroup 6 0x7b600b83210242005408e864b0c6602fc2a081270b8e1864165830d0c5a3e7c2ec87ec8347005c0908015023a3f9c3b187290c9618cc05f8541024e154430c80130ae6191c90d81a30e920b2c0f6862d0c5e1fdc3f883710fe6147c3f641ed80d601b419a81a781460e9c83141a3806e00ec24a84931cbe0e9c73441279e6e0da419182cd24e5048605f811d002a005c30c86330026192c035803b00da049c3b1872903460cd4090886310221fd4191836903da191a090c0bf024208f40d1801504ba3f4c093875d1eb6005c08e80f30fd20b3c1a1816f007200ec2b0855f0bfa168c28682628243068c093875d1e721d8c39486cb0242047400a80170c32004c01c803b0ac2157c2fc85fd0bfe167c2d285cb034e08043f487f9071e44b2100c1270ece1a5c3b18729017e047400a80170c3218cc1b482010c8e0c8c401880507260d5c0b7906f0f15080600a80bf06d201b403581a3066a049c3b286fb0ec6047400b86190c66192c01d81ed1026201440385bd0f1507b63628323059a43cc17584991a51069e319880b10ca1fbc2b48323059a0804323831d09c204d426184d910c1068e00b8013007200ec05190430ac2218c40881771051049e00a80bf0b8e414c00b4121802a02fc2e380170c3204847cb412580d601a4036806f0ee9048608e8015002e02fc31980130c961d8c2bc889f0a8600e401d85790ac2028c40988690ff20da440040bf802e004c08e80bf0f7a069c41080f3101502fe00a8017017e410c0d387b50efe41043b186c521161eda068c36b0efd02fe00b8035007202fc3dc824b057e20ac13f85cd0afa20a205fc11d002e00d401c80f30f6e092c15f881304fe17342be8810802f0054009811d10de188c00b87c9017e069c3a38359105a1b743ae8f390dbe205200bc015002621bc311811d007200ec00b88150c7a1c2c416904307261fec06885ff0c26048444c81250a1a1e842d184230ac6210c33788a2824b00dc1a487a102360e3c733412184ce0472068c815002a004c4378623023a18f400b870b105a410c3fd82cd072609542e386570ece1a5c12e803b06ae05bc3d0811b0caa068c0ef80a51146210c2e582490555005e00a836906c61fec821882c802b231c00a8845117215f408488a6802b004c43988c70c3a0474319864b00d600dc01a803b00da206409390430ffa0cd409080151b8e35ec6228497093243ba00ac01310e6231c0939043024201b403583350ffa00dc01d8017002a00dc01d8e65085a14dc78f4017802621cc463812720860484036806b066a1ff400b842d006e3f842988e60802f00dc01d80159fc2397a009c21905f2004c1398629114e077c05180d10f4e02940358035007201b419a81211b61004e17c86290146086412e80d1006a00e400a837b002e004c41481ed0fd5005e00b850f05f2028c10c80d1023a01ac034806d00de04943f985890f05049608e80170a1e005410c825d05f2028c1bd80d10c5200d401c8125112a07b43cb41258a3e16243c740178432034417c80a30552005431480ad023a097432580170bb2106c292882310fa08f47e98720802f09c408e401584aa047415482f90146185c2ff80d104321724319803700760e4c805835706b2195c3b18729002a143c25984e10c8e14ac0924015802e00540c142f985ee0af4154803900760f3c111811d0a3621f42be888285ef00dc01d847f09da12da170c8a70afa22e210cc11d007200ec10c86290ac6173415e87c10a3e1eea15ec0370076120428784b8843304741548219057a1f0428787bb015a14943df42bd806a00e412581a7057e09fc2d185c1023a209c079880e85771204287850a8433047415e82bb04310af608e851f10a90aee2be82a9823a0aa428782ab84ce2262104c20911110aa60568889023a0826292885881a300dc01a803b04120aa2066c0cd01a10aa608e829f09da20ec08e8525106d0a7e01b803b0966143c41e851f106d0a2619182cd05d109ce05187fc84e3207c079880684cf147c42c4263901e08c628f88068447225c2be88948433147c42942098a2a12cc29b8444823b047445f88cb00d601a401c803b00da01bc2be83cf1f8d081616683230aa907b60ef8db283c7084490541a786ea02fa0c3c1bd1bcd047e72692671d6d047608f811c82d335f4722818d1c7104b60aa8e62824f20640bb882e824b201c42c83230fd9048640c87fd0646231a08fc81b119621d482187ff064601b40358335072600dc00b813b115a39740e38e26823b206c43a88cb02ee20c2084c03900764932081cfc70a4a214a068c8770a4a2142066c0cd0a36146442e40cd911e147c42640bf857e491a05ac53b1db502b601b803b09da12ca054c5290a56213a04dc40b03d901fe87090b32321019e2f084070575018e7c590670419016684d80a30211015e25184ab0c2901562cd899a809f09c48074013926e24cc79180a3002624a42cb892d0a3e249a009c927126a004c4958633014623dc30b85fd0bf2147c49691fd124a3d643b1875d0d961ca479c890f059a0c8c7d9864711d6138426c8135063a080427f85d70af224c2009c0a311ee185c2fe89350a3624b479d89251eb21d8c394921b0646243a006c007002632640068001078616b42d0853d1952036462d80552339004e009853d009e0ec4009404f801a))))) (q (q (q (ReplayFast.packedGroup 6 0x19a19fc5f5067d0f7620e91051eb10f6e326845e878310841e043d9805a00cc6e386451bad0f3e2e283ce87a7022c0c0426f84de14fa01ac0710069080e464852b10ad075631182030e0a07521e7c02d006641e2101c033005e05d20fbc5cd049e0ddc91a81f70b2a488a009c01304050efe00988b68737004c246438780261b0a1a4c0130e9d0d1600986c68687004c213433980263eba135c01304d50cd600992008657004c93e431d80261342186c0130d010c260099216860f004c7d8430580263f42181c0130aad0c06009874c85f3004c54642f780264172175c01309110b0600982c085c3004c24542c580260b12164c013077d0af60098fd48557004c7d542a980263dc2015c013005501f6009807c853f370c78c842d1e2d09ce1408251049e0602138c013082a3f12134c0eb0d8101660b3805884cf0b4c33942638c921c82124c6130f5108ee30e90508463028c81342238146406210cc0a3060508260518308840b028c18242018c464aea0efc0a311e5069e2dd870883470db41b4890c824f0d9418f41258366070c746412181460c1a08ec18b2321042604491b080af059c02b805880df0ed41fb83cc80db00b406f867880d700b4069866a80d3194c1699070807718643118bb480731864312875e806f0afc83382a71f1e478201ac08b244a42da00cc39f20d5005600980490ec1004e01d80130596069c3164013802a206c00c810900260d8c01b4013806e0064009810906ca00d43bf4037803201a40848fe70eba3d6c14b81248033048400a88308027048400a8831007600e401b830106f20d640848069003201ac00980151fd61f9a035c46d067901a601d80a3002a01ac034806d00de04747e34121824200ea084c015119d00d601a8039074e0eb413d403b802a22fc42e81270eca1cc4465801500261f9c01c803b0afa22a4084855f108e17340f982b50f99049e00a88bf119e049c312865f0f5905e60d981c31d09049e00a87fe824b005400987e6810b065c0c58d948033004c120823d0f65005e72a8dbb032e3ba200ac0151172004c0348039007601b400b82c9118e15f492888a6802f005445c8017010a0ad43e5924706ea20bc00c88c6810b005400b88c7024a021439e4125802a22e41708109108a07cc42d411d807200ec2b040d181463d4a042c6d9103100663198359002e005485682cf06f21ff200bc01500261f9200ac019002a005c042811d002603443e981790fa1034600c8126810b185c3118621010a218a00cc0170032004c09080d1024a1f3c1b481a30b96077a092c017003204840688039007604949268200824b005c00c8121024a034600a811d0b72174400987b30f6e1ef43da863d071a188c0688f9e83bf0054009806b00d201b403782010fae1f444ff87cf0f021f74166811b03be1952100c015023a0804840875d1e723ecc3f486b5102108063f786b510c5068e00a801303461f5c3de87ef0c4a08020d1c11d002601ac034806d00de188c36e87630eba1b1479c81a304021f443e7878121161f8a100c11d0dba1d7479c87650d6600e401d8fb304760ad43f482690abe20420d1c01303461eca00cc0350072093c1ba9118802f005c1c8811d04020064402881524ee400200cc01500324a7c08e4201802a006408e85d12012202a00cc6190c4621ba00bc0170242004c3e7811d0faa00543eb90010ec61ca400c8039007601b43f1857d0fba08343e883230af2486c3ef87d90c8215a42cf855e802f005408e8013024e1f543eb87d320021d7479c8016824f005408e81271042200c31186f2824f04742dc8387015a0d9400a8793023a174431190090f15033608d8722815b0e1c10040178dbe1f4200ac015057a0bdc0664015802a005c28a84a7053d005e00b80ad0199005e3148016802b047400a81270c2e3e62093c015023a0af4093851b1f32186444c412785ee3d6430c8888802b00543148127040a005e28780ad04120474035806900da01bc2be8016840b088c44c4127802a18a4118875d1e7204740098fb30fba15f43f140158eba3ce400982f7057a049c3ed88771f660052093c75d1e72004c28d87d91f66203208ec1270ff2189408e8f590eba3ce400987e11f66204a093c12710d2028c17b82bd1106146c44b41a39f661eda08ec11d0346049c01c8869107e1fe43e18f470b9e227c2df8219040a18cc3a3421980261f841c68812840b189400987e10bb61cec7cf882b06b2093c8bb42018482167208ec1a3023a204a0d1c127002600e40d188690fc220fc7a3889f0c421c6c090882a83db0d8c37c41a38b8e004c409863d0fc21fe41c685db0c4a4a8a093c81300261f843a380f31f6620ac3b881210d8a1fe4845879c824300dc01c80a306e63d4a08ec0a3006e00e43a380f3023a3d4c415411d86f20dcc3dc41038ba20e3c80440bf8c7a10c2042c0390076172c2b14017820621f200ac525100d004e08e8013002a005c30c80bf0242021440580f31042410c10287ee810b021409080170afa204a042c0bf002a01ac034806d00de02143ba80852086005405f836d002e0474079878c810b04743258015002e18cc05f81210a82049c0798619050e3f9c3b28763034607b43a4847108ea08048218827103e17640428f3b1039080600a8017023a18cc09085410c9615f405f81270ff1) (q (ReplayFast.packedGroup 6 0x1b561c4838f15910bc61788c2e86d30db44d4436386c60da447b41b3926a06cc4cd456d91e215b4510424d849a00aa1dcc3b9179d06b60d6899c8c5f03cc0bb8bce893f127c3a3461b85a217ba2d9c62f1d21127e498849f1239166e2d98e148367166c4cf41af835e0a2c1488dfe835f38141468eba835b259c49b8177124506960d2861a835306a40d781ad1c3906a675181b31bf506960d481af034a3b5a0d4ce8103523a8a369c61f0c3a2a3a366c02125490a6e04a829a8d231a4491e46c7837e383a361c95912aa249c07989128b23065c6de43bf876a0fdc1f34187877e061c0d885908d6b1ad465981c119b91b06086908e894748ec920412d829e04b21dfc16f09450d160778344863b011c1df4025804a0c7219dc3890675019e07280668d7f012449e426b814609aa186c0a306191ad60d581b719811ac61c8838908611a460d881b51bf515c60d581b51c0d103e47288d701e62352188c40f07dd08962b88224861f0c441878e948a330254284427984f23d9c03981fa884f1464213894d0a4a25a228cc975130214644ac45c38b861a42356d20f0d5a147c28d8b808d5b2e242928bd68d573aa42f08eb2818b031477a466f8d5619bc726818f1c7d19be35581990cdd1aae7378f0103163b32353c15502923a6a352cd47031e3332351c5e11d81076e01081db0e951a7e7aa900f06a51a6634c81ab03623a0234cceb7037a3a4234acd93037a3622349c0ed1ffd1a468c18b5c868b454486d401b80360d12339cf2d08b2388a2dbc5b71c7a19cc75945b78b6e19cc0c68d828b6f16dc72443ff80023f641ff83f71aad1a3e16c802a8cf319e47814085810a3f8a346cadf14291a2e5128c608d0f06440c98dd08d0b173c14044a788ba255a08fc4a7023d1a068ad8c8e83873a440e18e148cf3374c0cb8e708cbf19e432f8d790336394a33ccee71b460674720466ba3fe3eb232fc197033236e232ac57b0bb5192e32586551ba206347664655831e1952252c65f094a158a042c66b010a06346bc417982f2165a339c18b032e36722d9c5b31bc5111e2d085ad088d19be0c98eb686070c0c10244c78a9633546708c9919a225bc263831315c516060b390ba84270104109457b8b0206c42bd4225845608a41128f0e894f3fb471f818d1b0906267b98188894b06746d54169894e05a425292711c6519ae0428e348cbf06640cd8d828cab066c6d0464b9e0236bc0ca8eb68c5f36440cb8e308c5b266c499835f1211186e7488f0503763ada141c5a10b5e0a0a30bc5a10b5e0a0200dc01b03011856735818b1d91176e77385e11df9172e2d190368b93167c94943b78b920edc72645c9a486066c0cc8d84876f0edc6d745c38afa15e45ac45bf9306261a2dbc1911b5516ce0cb8d7284c708f41b18262847308e42be8aa08b6305848cf459d836e06d470d45998c36308c60845758c4a1b7226dc02f006600b46c044b7a36a43142ba40d581aa1662109c04509b5038610b8213096d035607080d48b33035407280dd1b55165e77481c71d0916062f085808a1706c4650442193a6289c21044d189a2142a18bc311062e3c4a2abc5571c211656113821b1dc116060d585808abf01042af4591836a37922c4c0e3080e3f622c0c1b11cfd0ffe01980e307fd158e2b18e488af706ac73c44d1836a13422bbc091235115d62a786148ae3085c89384b687ff0ffc7ec45638bc23902062c5e11dc901ae035868b0189157e021803f1bd11566025822f00f905e60bc84d1836237aa222c22b09a104b6235812c81bf011c22240db8702286a06ac0d501b6038c6df40d59b46037c77640d381aa156406945558aaa38422acc0df01b235aa069cdab01a6384206ac0db01c603546b84557838a3a322aac1251e05039e02380e700f9142e70481c51d0905e60bc81ad1d2d13fe7248e2d035a3782275d05f056d136e01f8df489a310248ba444b8b4216b422544c59b5a065475a44b98ab212b41ef44b7845208ac10f8f1080ab015449a44ab853a0836117820c84930b6c124425f8722097a14acaed0e8e0a5452844a782d2066c36a4327864e0c6c0a68646894b064c0ca8d7682d336640b444a38356061e25181bf030d128e6fe81c51ced127e079899887ab05dc4a442cb8dbe247a100c2d3126a0b4c48789370c7a1234100875d1e723e8c2ec892684030b4c48789370c7a123430982cb093e0f5449482011e7624b21eac49f05a6184c2ff8515202e24bc7a383d50e39127e169892505a640e449944978af2175a24ac52512251236246838909270e04491448d85a6243c1c7893689170d8c11e85c70d620cf2244c24b08eb15242e685b283db08f40f644719eb63ce416883830db5098e20f85d304c511be11e836321f111b6083908e88d7054c0ab81591c85025e04880970559119e03b92b488bf38ec75781971b3511567828e7303163b5a227c911128e0e0c492444d9d9e3b4c2168d9a889306440c68e46888b03ac03e44438a4614ac4a644278a36147c4a5440d881a36a477c819d1c8d10362138199081911061c7839113f110fe1c28391159510c6511838f14150a8e15185c30b65109e3a18e66884327a44dd89eb13ce279420ec6190205105630a84b107860002206ce47033635fa1fac3230c6e191a1f8c19d1b490fae0d8831a87d30cdc14c40678452) (ReplayFast.packedGroup 6 0xfcc8a58b6f0d420e647ec856f055a05dc32d824109ed05b61d3816d0c1e180c26c8611022e00f43e9421f8002154c67b40af8456087c68140618c2e07c4030807d015e0aaa3e9c13f0d191f360a78fd8896f00041e186030c1e18242a4854f0bf6271425b47cb81fa04fa3e1c61102421cf43c491328d0700041e185a10a9e08d482c40e5800e338c0728cd2850b000401986771fb21a0c6718cb1050a30f2110c7cb140a088467942fd85fa1f0a0b5c7cd02d6339a3e8d17f230d1e2600083c30f11063e68b8cb9031e334a275c4eb19cd165600080331ff2165411391728f9f3174630818b18b11f360ac815719a91f2e5028d128f9316b42a7854d02fe0c022f9c60f0c061364000804118f232b424c85f28f8b458c0008033000e19f40da8c748f87339c0a68c988dff010c0208c9a89d3000401984e90dfe357a274c0010066017c38b8fcf093213a464644eb98aa066c6a0419389d645a4658819318f91e8e65f87a3187a06546584431833610c23e0c10d07a51efe6ed819d1ad51eee0c290b51ef515962b288808d932b542a5854f042a1b2453e46e593ea02945b546c9a0622b522aac5e10aa911a63dd86c8831b3a2c6c6818d1cf90fe68af8c3d19b2067463e40178bc2005a0bcc5e102f1049633c84ff024a15540cb8d7087cb0fe41f286e508d1186e30d8e0c8f6b17843da41db8f7e076c0c781991c691efe7738e5303163af23dec07300ee45223cec10707a513163ce84c50336063c6cf479b99ce33240c68c548f2f3dd41f7478f8c66428432345919cae1644775474f8e9e3bba272c4e5165d1d163cd878e8e2b014c8a2909b026601e43a2468b9cd637340cb8efc84ff44ac13f42978d16334a0bbc177052d013e078804e862f0c5c0cd818f1b0d0c5e6c481951ced013e027911e861f0c5c1878e9a896311fc26b85fd09b21c54258464b8732192a1f8c797244e0fc23a2c48709ae136432087448f771ef43dd8da48f7b063c0cd8d968f371e6c0cc923687e30fc477947bb832a3aaa3abc3990ead1d866da8e4f032e3b8a3a7ce59032e370237bc5ad0e9d12d63b086f7096917f62fc85fd09b1175e6e885d71d991ed67978e7509323caa13fc24b0f6a09fa339c7bb0ce513262648e9e8f77114c22b8e208f73176c06282e30ac51ede322926c8807101c20484031e51080e1ec82028f27126427341db83b63aa230ac7930c29119620384648f6b419c7c782a68f531914785478b8c8a3bba096c12d08d61ed21b4c7a91dfd0d861b0878b06d11c6e0ab871a8f3b3bfc3ce8eca8f6710143d947a18f423a22250c4a1162d1ed677b815102aa392a37fc6ff008a00fc70f46ff8cf6487c37f90bf08ae387a3d9c4011e4d1e663cc8efe8f5b1eb472281531dfd1eb60ab814f1cd9185630a8efc8f5349fc76547a7a16e0b1c90447a3997e33621f8c3f11c851e8671481971b151e760c68dce8f3738dc0c78e4283b7064c72041d783ae076a3ccce6d032e373a3c9c793031e066471e47939d66064c724429795660a5c3a341778e8e05dc2c590410ec61d743628f5b25222c6c8458ac48b17162c5e64177943a28fc0bb8a168f1f3b0c72d818b1de5186e6ee818b1c0512d63b08a8686830d0454e4481890212d221cd1570e8d013e078804f0871175e0c88e6e857321ac43382b8891f4514098848f1ea10a5e8178a7514060a5c53642418c3216e42bc8a6b1402175c12083650c350a5e14b8fc32109196e820875d1eb6196c167928f0f250fd630f83f48eff1dfc594436986ca0da22b6c56d06d60d944fd47838f1e1e0a1b0c78b06c229da3c5c36706ba0dac4e041a38f16068c1b589b08f2f37148f88ef28f2b047c1a38ff08efb2fbc1918ae68c7718ec3be4793948e29142bc8a488f1f0dac1b689aa8f1b4274842907513911e2e55c836713ed1e1e1b6836b13591e0e54a836713ad19c630c8782858f0b1c3384783956e189461744e589ca30223c0cbb501e62b723bfc0f315d51df6319863d15c915be5f7856f17591dee2cc8c1e86c30d741b089ae8ef318cc31d8b228eef188c30c8b1c8eeb18cc93c44a1974e12845bb465b9642175c2bc8b2288e3309c6168579185d0e0e1c1863d05a20d9423840ad86ca16e47d280ad0ede19b44d1447188e2436432d476186d60d94538434186d60d94539433f867e0d0220ac603082913ae8b48cd888bf18948f94449844e13aa05bc45f089236a40c58d7e811f144c85b80b7011e0aea035c03f00d5031e7c580c68ebf3b1c73381911b951d5e1ab837a8e9f19442d185a90846447a3a6cead037a3a223a4c7351d5e071c73b47439c1a06fc75645f7810217da39ec5fb0c1e27c4000444b80020f0c22544158bf6184430784148e77443c3a044898912092c89c4737808200fc6fc443f871610fa39ac1bd03823a2a390c65307260afc80583b304f6172c2e4848903b1070e18382048037041c00d41a98352070c8ef471d88ce0eca38dc14d02b23a1a352c6a519d906262e481888e231814258435b926a242c1ad88e68e170e3c1c4890e87730ee43a3470984ee25c236cc8eb07221b6236ec63b0c7a245a36dc6db0db91be64cf81a311d11bde1ae8b148de72a4453c836515711bae4de838113851b768238ad48db70e3c56a44319b92363c1898db681b7036c218444582b2111236cc38b1245))) (q (q (ReplayFast.packedGroup 6 0x1d1c56a862f053103ee5a58b770b7a2752072c39101ca14a452540e587221e343b381b70a521a5c0cf8a3b023627f2070c52b0a5228b2058cf9906761d743bc85e6815f06dc3a440ab815607040db81c91bf902ae05586c71d5d02ae0d581b51c0902266178e8f17a501fe2958529129501ee249893680c317442ec895280b746740c3804b8282492c0a1403d8cba077a009c1ab0e6900461ba8720801b1864369400985a60e6a003c637064d000e2e381ec8003000c2d685a10a96153401e80010f2e004a000c001000e000c0048c570022012c0018609082a001c8fb8ccb169200041e18549001a06546a28a3105fe454c4688b5c8023000c6b38609082a001c0008c9309320044025c42d0a7a358a004c609000610540038345001100f629d8006801b079c4a14007800e003429b832d009a012c02480030a9634446ad81b90ac900360038047009a012400186030c1e1e1433984df109d001e0068537000600342a5854d19d6001c18880030b5a183c2828d5b0006358c22980010786111c2a4854b007a2f9c2e1805b0c9e0f245c98579171d016e001854909da13d427986ad07522984162857d0856351201ec001076a15243a383e50ae62e42008c5490a962d12006c0090c12000c20a86030c1e003400988b30021004e00185491ace180c30784d51ab613040f0400d800614fa004c609000610540008d6719261264004400380060134307860309be01242a4854b0a5e1a84445887f0ae62202005c3a3069d000e298852f000500262a4854b0c9e02aa001c53514b6000c004800b007a018418e80d3001a263c18e8c890922014c7fe82dd02d6000401983c309d6298c1928c61007e04a2006ccd9036a31b2005c0090896000c00083c30c06183c2a4854b0a9a0bf426c803d00c204e41f986a1001624ec4a5896b134a03fc1e283c918ea156c639400b8a9a152c307860309b200f4001800900b601841f986a105fa003452d861109d6004c49c83ad14c6086457e822b228a124400540138a9a152c307860309b20fcc00083c3082e13ac350914b0a9e0bf400680330a9201ec531801303fe0b7422240138c22004c10c878280f704e407d8a5b00020f0c2a482fb02ca48e47bf84210552124410b87c480c31e8c4c7405b8c1e180c26c82fd001a296c00080330b5e16842a5854f0a9a0a0c17d8f790dfe02bc33d869b00b60fcc35084c7039a13ac3db8a6280b7152c2d785a10a9e3de405786ff001a1e8c142403d8012000c1fc898e8027112c00083c30a92152c514821f0b862d6a004c0030012265401e8c890026014c28a808900b60eb435f405b8026022402986110a92153c02d821900c207ec03980ba80c3263c0298611043207c40ad810500c209740b580e51912124452d80010786152c2a7854d031e105c11483f3097a08448b185950f8a0a5a02dc1050c06183c2d785a10a96153417d827d017601d41f784d5254100f600489950006000401986030c1e16bc30886090a9216842a5854f0bf6003417e84d9007a016c13a83ad04323de437f80af00fe14540998079077a1a8426381b1195a1edc64e405b800600244ca803d0b5e168413e805b03e2183c30184d9132a00041e1854b0a9a01fc05880b30556048c147919680b715242a781fd0f7a14548b8403da3261a32004c003001215fc0c9898e8013000c30885490a9e002413a8209075a00f2004c60f0c06000c26c800d0fa21cf400080330786184430485490a96153c2fd8009040a089402d81fd061601ec37f83bd16de320c1ff81990a15016e3088205007b31fc0a340098006002404586110a96153c01e82090d0609741cf906b224606143e8800d0dfe296c000803300b6183c30184d90a961534288919d02da0fcc7ec8c830332128a01ec5af226e00f2055c5490a9619a201ec4830e9500263078611022e00f4346400380064134004400b800200cc1e1867d008627b400540098006002400080330c06169c30785af0a96153c2a6800d05fa13641d38399075202ac09c82ad07e6038410a914b0d42131c6f687b721462f1a055c3150c1e180c26c844b14b618442fd873f0a2e1244055898f02ee14a4291887882ef0bf400680010066017c38b879b0cfa46fc4c240038012112c30185ad0c1e152c2a6873d0a2e14343e48003090a440c1f780791e6105b614b816c80070ea41d38399000602442d385af0a96153c7af8fef00e6078a001c60f0c06136400687d10e7a296c00080330786169c2d7854b0a9a0ab41f980e10d92452c5b78fd902f2000a0b6c7d10e7a296c47687890572334a004c009132a180c307854b0a9a05b464480530a2a0de405d912100ea0fbc26a416da15e061a03fd19d030d00261d4873d0c06183c30885fb074e05b42bf873f0a2e10a4857857f0a92153c00484b704f201dc592400981ca16bc308812104421d5c12e8177007e00243e78c6918b2318c03f8c5c82ef1f4452d80010066017c33d87010d3605dc0e687c282ef1a043e7845708c905b61d3816d02ee10a428885490a9e022c13c822101ca0c54120919306ea0612120c60f0c0613643e8873d14b615242a5854d07e617cc350852b09d22dec2b98b7c82ef0e9c2a4854f02da022c13c82210c2204840b7860f0c06136407287d10e7a0d6452d800100660f0c2d385af0a9615348ce85170f92) (ReplayFast.packedGroup 6 0x41c85d9145247201c40a282dd216e02e470580d302ca08ac32288cd018905ae705864502cb384c0da81b11bf104b60068c890806145c09684870e2a13642fe82dd0c8204e408390bb247201c40a290b70172080c70580d3045605942cc856105fe0014251855f088a463c2188e1282cb08ac0b286190c8a040c39b918e82cb09d419881030da2188c4388fbc825b003428b812d160d04e60c390af031a0e841cc857b0d56176c0ca8694825b32242dc812303be061c857818d06fa0e841cc81e30ca9048e6448403020e42ec8a2923900e2051416e90b70172382c069822b0246010401f87371bee37cc6b485290c8a10b45a74123818a18641ec8103231d031619886d11f7a21b444381d5108102e604884508097439c0f08f98801b012c00680b9044a127a05cc00d009602e411281ac8173012c00680a30a2e048c11280b900aa031c3ae8f39225a12341b88579018902e611280b90247266c063875d1e7208941658932801b012c28b800d07d2127a006c04b0a2e00344ce899f128e259c48680c70eca1d8c37d87290246121c49181ad06460fd40ef879f02fa190426c89591ff611740d384991cc1048e4cf80c70ec61ca432489670f561ebc4ce89750b0a18d423984e306520b7c6ae858919c90036025800d02450316062891a817309dc058c5250d85003600680550e160592006c12d0c66003428b81df0a0205f40bf80b91216248419182cd071e44b42bc87710162264205cc0c70eba3ce489686d90172040c2bc891a825b00344e385290206245a091c99b0072045e081891e8097145c02580fe815b15e44f7404b815a145c025822505e228bc08b816d02de09e400b8123021a0604048812d02ed048e09681b7038e048c77d412d86b20de487386eb0ece029434b81b70341045e1cf839904be08140e182d707a5012e28b804b02da05ac08b801702720bc451786f3087e08843b2875d0dfa3d6c0cc818f0372100c1d383a906f6035412e812c831f190488184a107c2174c20d845d0392116a09cc01702da05fc07d81b7039204e207dc16d02fe05f400b835907520dd40f388ab0f6208843b287630df61acc36285790506190488180fb0612046c0c7825313623d045044117822e1e9a0b5c51702da140c32881290752045c00b81e711561ec42be857904421d943b186fb0e0a1b14141816b06f609fc12585df08ea2bd4554908b178505ae1ba816b01f6046c0c785bd1511045e904837504f1012e28b83a10732097c8ce804b090e013c90490b7046a01c479884d90bfa128c32090bd06d62022027c1df009e0e52025d19d0096128c26885e1022d0a0e557811b1791079e0db8562825b04b426d820b050615e40f38bc885073fe40db8f8084ff09fc1c28a79164e033458f427f941229340668a4284fb06d430d420b8af222d20b5c16b13a9079e2c8874f09321914728416b93b203344d8414195fe15e457b40c58dbe125a056c517015a121c0b5827d009e0504904825f002e0e3c1c481e713662aec05280c5036e369a0a0c0270d9a0afc0a0820b002e09fc1c7838901222b1c0c0857d021a2b0c2fe90bc8283121c1be839f0732097c045823506060592027c6510a1a05042d185a90732013a13ec39502da1ac400b8279a33a1f041a684d10bc216742aa416d82da02120b5c0ad0a2e077c0bf816b045248241c98017044a06dc0e480c5027304e413480ca818b136c1d383a9025a03541c78403036e3e0406282750f1617843d44275902e0cba0b5c16f044a05ac904821f04ea097e1d083990cbe1784252868a843f0594110838f0722110412f87671342283c1b5811b014a49120b5c517044a121c1ba852b043e08d40b58275802e09061c78391143105ae1cf816b07e108d685b80711e6213642fe8641217a166210fc16506fa110412f81b70f4e0dac77d420ba33a42dc153807300c50506042821f0a1a467415f85a920cd02e6320820b06123d3a058c64121d902b628b863b015a02e40a080b1071e0e242948abe816316e42e880b103c617a489e87768173410c0ef839302de08a409480b906b2005c1c780e50a522b9a072c38f04421d9c29481b70d2e26dc79a8acc815b18ec07281410d62174405880ad0eed039628b81df044a05bc05d823506b20e641ba920901ca005a11ac63b02520df41cf83a10a523e945738a950efa1dc416687b90d960faa05dc63b00720884081875d1e7210942948a10817302ec9108073017108a61c9904306ea1e9c008422586e60b4c0688205046a0e7c00c900d04b2169482c422180723e6210fc4fb010b05a42db83a90109005e20686790752005a058c5b9016107fe36e8fa4809f00040b48615009e07ee2f081da810b178404241ed8e9a06ac0d88e7a83cf0e241c786d506da26ca0f1c5d106ca1ddc05841e186ca1dda0efc33907320d22009c0130e9206c473e418d8e9206c40db818c839b250c227912c837306dc77d419996760c7c580419395b6422c544418f95a2422c53f4177836e072409c416da33a02aa0b5cad9150e0c8c5d2416580723e64081875d1e72059205bc0ab215e02dc1c7852b15b10596896852b15ad051e33680c79f32188c30c89628173467405c80bb054e008406341418a5215ba09cc7bf1c1904a624287a7081a071c0db8e89024738940ce8d88822f13fc0cc855681ff)) (q (ReplayFast.packedGroup 6 0x440c318855d1f4901e60428517004e012c3b286fb0b720f0c02d84870a1a106451784a108ba10ba013c02707ae01d403c90b71ebe097c00b817707523cc40bc8124810b124428780a1010a148c0c740a1830a0f0c0428747180e23045b488bd167218640b983dd0b8a0d9432b85f508f211f423d87650ece095c2f786fb0d2e06dc122824723ba067c75a866702a6101406a4085830a05b41cc83a103f6185202dc05b010902362578c890a2e46ac0148187018a135c150919d060e06341cc839f098a07b47cd836d06ca0c5c26189be8053009c85d807907ad004600383370022143c0ef808d053214040b7850f2356029405084d70b563e0c798837100f201dc038815f07be0f5c85b8f5f015a00a412f821120d6087c0fc82550b3e0ac2050c0a104421d7479c85290072040c0b78ae5017629a4896822906d60392052c5010a1e46ac05284d70b563e0c798807900ee01c40af83df07ae42dc014825f20d602b40fc80fb0b4a0d3a056c373046102961e180a104421d8c38280a514fe2dac5a880cd1695029611087630d8a1c143b286fb034e02945d78bf115d2422c54b40a580722ddc0ba823b1155028600091ab06e60b4c82182230c86082410290c3073e413c2b5408da3563224062923921760b741b9904300f201c47ff83df216e128c06981650426382c0fb836d0c8a1f1c22240118a2e12bc2568011011a2d4c5ab8b550c32040c567408d833217140e6875d1e721d9437d83c3034e0234569809f871e4432046c5c5039a1d9437d83c3034e2e32008c0110a46074a008c5210022148c5d140118786148428e85c50a4602343388f990eca1bec8ee907908c2118c000849102e6148c7cc87650df60f3c54480a5013a1d8c39486cb07ba11ec23e85f50be2194c05080110c823edc5d389cf15b6044419183751ff60fc2008c36b013e02747cc87630d8a02b41ba801121ba1eb43cc821509ce1d8438687130086198c7de81d1043a0ba2056c0a5015a1b92050cbf113b202841ba81291ea902361b982d304620eb41cf801906661984046840d1e62197c0db81c70bc23a320e6d003202e41d47ac836d0c32277c5fc81f71535070e1b188d706be234a0dcc52916f106863bf8c0682d70c64219400d839a251a003c007001a143c0b58199980e063e2958b8682d7001c096c5230869001e006850f000e04b44bf8523133d04b62878123130225f430c812782062462091c5230a422562003c00d0a1e001c00ec01d03ea302a00ec52304d9001e0068007003a16e4287812d0c323e643ae8f5b0246049c2e8833b02062b02091c6191f321d8c362850f0246040c381412395de186409180690af2300a096c5b9181217440968b2b06ca0cec1c490e70bca17a48f6412d95da18f4081838f0c4a18847d28a9b17f21dcc821806920421adc14a401d8a1e007430c812d027314a40818ae0825b143c1574127965e049c5774123953e0dac16683230afa0ba42838bfc803b2f5c2948c08800f0034287813902e6148c0b586191f321d9437d852116860f3c1ee80070bea061400e80ab233a11340db8eb11d6610b46c9401d8c3212f42dc849106fa0e7c1d08399003a048c02986f30c2a076c1b4846b0e8a095c3d98463044e20cc33e4123814641347f9401d9f6e07b43208365092d001e0b9852302d618647cc87670d2e04e400e8123000e3d5405581a3233a063c22640078272148c0b5801d024605cc30c83dd0bea3e6429087630d8a148c003822903462a2456d83230afa0ba42838b96800f05cc30c83dd08f611f42fa85f10bda1484291800714720e2c56d401d82e618641ee847b08fa17d42f885ed1f3214843b286fb0a460df41cf83a107320e4c0038231003a413409640078c323e643b186cb097a124400386411f6e2a2456d813506460c6a003c6191f321d9437d83cf0ec61ca436585b90416001c2bc8af8800f001c52f85d50af20f6c557823f04860fd4333840901ab1c4c273401d9f5a43741e784bd0922007403482310056082c826846d012203540b28e0b09a213e438d82270cf905ae2908ba6827305cc09c86191f321d743b387191eb61a5c291851d16a205ac0c28b2706ca0cfc0c7c1b71d62408c759416b8c320f7423d847d0bea17c47cc87630e521b2c36287650142048c54b836b15d20c8c2be82e90a0e2f8a050c891111a1bec30c85b906fa0e4c5268ae90baa001c1ed823f048619940b591dd0e5602842c291a282d7118423185850ced04e6291920c824700741b987bb0cc103ae3ad800101d60a6a044c523097d00360068089024625044cc8961132e1d1c31990010eba3ce421280c511de410c24f41238246022400681190a2e26744cf8967018e15f406287631316028c38285610e460bd44ba83710f3d04ce48a80f31251048e0068c890112174428b8123090e1c5426c86310c8204cc7d1876f0cda031c91841338e16410c36c41238a2e271c06381230eba077c79c870b03fd022600680890e8e3224062812d020e42ec91c8071017205aa096c187215e06341cf8399098a191423440c5991204cc098914500e2007c0658186811304b40068c890a2e022438a82dd0272041c85d923900e242dc05c82031c16034c0b28645119a1112044c12d001a322406281390112041c85d914502ca01c405c40c5825a003464484030272) (ReplayFast.packedGroup 6 0x24da05ec5bb022e02dc800899d0ba61d9439885e30566106c37d84330dfa1e7c2c2815f090e016432084d507c2116c05e80c1018606fc0e488eb0d7612ec2ef8fa1126d057e05b815b8a56149c4ba41478a5602de4ab89550c3202dc4ac411788ba045c4ac4141831e3e1a08bc4a708ba255430c8f5908ba1d7479c809f12250446384897481bb3ed400440038712000a063c533000d02ee326841f0221026e276847f23fa0dfc28784b10136056c79840a98392166a052c239028100ee054895b177202ec51e8add071a2ed45db803b0eea02943b789d10cda1d6205dcbb915ba256c1c78bb30176410c1c98fb920162a2c7d68047011602445db91d70c4a1e1c8f940bb871e0d641b98bb708be2a2a054c0c7177102965dc8bb715ba0294545862512b60dac1c791f3176502965db8add202207dc5d8862106fa4a7c5d9405980b247f401340598152029432980bb09da26744cc87ab0f5e267c4a385b9200215e43b289930df61cc4320805912b211740d381f3083610cc1e3858501ba14dc29d818f1e1a1f3473a40a98bba02940af811709da13c427788850af202a42958950815319040a388eb01520e4c80385df04a606241f6809702fa00aa0a3c633084a051c3b7415f8a46045c31980bb0c3a029432984ed09c225ec0af8647064215e44bc864100b202b448083f51231057e4bf897b028e1d4a08bc0bb1336188c08b8746824b189c4be40a589da04940528954824b13b429581ac817713b44b384ed12c618cc270819312ca186405d88dd0342191c19089610ba204942bc819f00060d642c6895f11fa0804329864102bd06863a987510dae19b479c8f3709161dd447e8567125102ee276896312ca064c27089610c3217442be878f12ba412c05d88fc833f187c3198768832713b41c78914831b05840c641338726410c15f8037215e04ca0c7c5310a6a14bc091411385a20cf2023c0470225048e02381228207011c0814007808e001a06dc04701b5063602382708013011c0044189808e0d220bcc047068505de023833882eb011c19a416f808e0c320b6c0470601059602382f88153011c160407d808e0af2015c04700550136023807c80930e640b44047809a012402384d70151011e2978049008e14ec34840a98152217c293889282bf015c10241538362383a04dd0cf205612cc26a86290135044e089868f030105065428ab6827f07040de8e9c815f1ac405740fb830e413407d4127824e133c819413b85ae081201cc105007204fa09cc5f90e2104ce13d85c90b96122201cc4cf099600e2097c10d204904a620788e881ff0d8407f412780223f02092c6190c6649d2091c0070a7d006e00d848081ab0b5406a41118ba619d2081c251049903fe0e1835a81f703ec6ed81bf1c6503ee0da81ab1bb1013e935893702e62cba025c04f00950396311849d0cb1013e291804e81b714bc00340af887e036a009c0af0025028615780a10a460aba06ac1eb0431034e31b9072818f1e0458c407980f2249205dc3231229029648983d5124d028629581b880033cfc1528000803b007420640078a62001a000c0010545015e000805680b3000402c402580020092046c0011f4d02260008222810b00048634039800204ba008c0010221001e0038511002200e44bf85110a2a256c311897b024e260202dc9670266258a01cc12300230044003851100b600e40fa405b8a46004202ac1a10e8d00e600880070a221454291803b0a562e1c0818ad280230044003851104b500460038515002200e428880850eca1d8c35b86c500b6301c5c68c09177201546048bb909ca0004051865320860b4c1b98a5515de43742bc838b180607bc320862b0656278c11183a10b9e0bac164808b0311016e00380390a2a004404287630d8a144402d852117462e9c2bc8b9d0326190425080010146410c169837304460b8417b826721ba481417583a1073e022c05686851912273c1b684a2810b1d647cc8f97208227cc553826b1569016e2908b7680ab2a7c8458aee8073001c2888515055e02242918039009f14a45ea4039807604e2008c6190c462f42006c3810c7d001e00880070786013c01c81ad00aa127c06387650eba1bec79c800d034e1b0a01cc007009e46ac28b8011011a029488184d70c8248cc1e18c89066e145c042805b0142077c3b2817d0df63fec05680390532069c05bc103122502960468011138e001c008804f011a0cdc28b83c3010a02843b286fb053214a449d81a7129502867cb80c720790236003804f2356145c00883c312ce251c0468975220619043cf408d933a18744cf9281047502162dc85c5128101e648880f31285016e4a08911083a250a027c50f0022009a014c6330c7a247a013c4430246260200ec1c70f41005e0bb840c8023005c0038011003a46ac28b805b090e135c64482f1004e162c3a340278a2e009c02780b6804f00a40134017800e004419b801d2356145c0ef817d00f2016c88184d70276190403890b708e20a6412f8017071e050202dc3c3160e016a03cc51702fe46ac64480c5247242ec16e904300e2032485b81651c16034c10984450c8a231202dcc2d16da30bc5e98bf304761c1c37d81a717510076287801c8097301c28e8bec8023001c008808d010a145c07f80850a2e46ac025875d1e72009c03c809f00b6)))) (q (q (ReplayFast.packedGroup 6 0x9746fd80d70726036406785cf016602342c9806d1f1e1ce40f88e951d361a9c14684490c8a3a9c8608167070e0f02067cc29216e033c8fc40d99d3e3a646c8827b033617dc8618e94819f0e7c614817d02de3d72063c3a31d2102e6614817f0726033a00ace9f1d3230a40bf83371bf606a401b8015014f30a474f826104ca3a4c6c891d1232606a46fd834b00a3402c47590c300a1025e6148e991d3e02041328d912412108c8e7807123a23a4426487270a09020674f8dfb1d320cdc614817f012e005606b8015235a38c46c8819d010217dc0538e950d121b841b782dd05ce08b474940979bf606d47484063820e1e741394051851a3a5201bce9f04ba3a646fd80d7002a38c47518291017203bc94e80970b9e0ebc74d815105c6089c04982b70d7a1b3c7b6805103ae018c35c80370ad9025e00a8e31017237ec74c8ea30522404404b81152022061479d929c817337ec74c8ea305223a7c6c885c9033a419c47540979d3e0f4c0c08d910b92067404b88ea802b163c083801507463a8c0e48dfa816b23a404a851f11b50256289842712f625f47b2857d12ed024e049890111f6147c4864093921a23ec48380b711f247f429288fe810f02dc4cb408383461be203ec795076d00261bb800880f3187c144406f8a5a031a036c10302f1009600f802480cf0e4450c836b0881019648788f506be248202fc2ed13390116097804480a30c3c028405da0363d5488b8046809b474434f404586a20b6c81240418186045c0ce8d6f038a363201fd04d0276409201cc0b700f100ce09f8ec7038e39ea018c1c7039237ba010d0af004100b61cc86a4804713b42584021808a0e8c0188033008a0084016803f209a3b5c01c80410046024c84990df0db61a8c76c853917b6135c0504041a35e0112016c3b10089008607480211b4202d4016904d1d0214f4020814d1db23b0403382872125008614e80c9004212aa022c033209a1a62018c0310c960e8c01840438c02182c26c403180664134026804300620654022405180a23c52026c3ab009901461878ea306263c6a026c033209a0692022c1bb1e49010e6c881951d3d00fe07480950576042a01cc0e902c61984095801f05b641ec0644033823e00cc1d585d70d0e06546c240339c7e368408c809d033a175c1d5811e806336446d081bb1ba900be023900a802b03a405c400f801e327c00a81b119ad003e01c85450a82003c69a8031190e041489084bd007e34e43748d3f0802134c0188c87020a00cc017403f805e00c46439121097a04140078d350a8615041df86ef0d5e01bc019c49121b500c6017800f1a6a00e42a19095097a00c4377870f077e34e42668d3f08021e4a018c02f025e32f4080800f1a6a00cc2a385450a821abc0a48d3f099a34e402283f70cca0f2c0438083085231ac0848c48805f036c6a1400f801e005629a8d42801f00bc65e904d190e005468a803919ae062c007869d00a1003e0078d3b0a8a1bc401f9033097a13348d28d38805f04bc865803e801f003c69f802f0a72335a017c00f1a7e432c0d58cbc801f01b420880151a2a00e42a3854502ba0c1409780f7042e32f484a9025209a007c07e810f190e00bc0078d23055234142048043019631ac06b80870ea9003e10b8c87003e12f42088c310a8a150c204814b0e5a1cbc376800f07ce053c69c8d4319ea009421d84b8802b00c420880151a46013466b8305042e08cc67a85391a7e052c397800f029e4134643404d80620054691805d2242321c02680651a7e06342d88217046632f467a91912166053a02ec031002a348c208805f01f205840c68559042e08cc682805d19e9005611b801480db138401f406589c2017e0e5803e809b065c0c58c49197a478c6a1403f800e350a018c05f0246017c66b83ad1a4634ec209816101c600e42a385450456101c0188cf50466013406f80f118d6312401f802d21aa02040a287cb0cc500c61158031028a16c48908cbd190e053c859811c80bf0eb4691805f1a7e104c03e8147045608cc6828cf52066017601885430a8201740a280650de9017e07a815d075a348c69d80390a8e150c20281550ab2013468282170466010c67a814b00621cb437186e700be1aa403680d9040e3124635828722c105562a2840b1a72052c39686ed07c5005620880f9002905262008148829f151c2a082e503c9052e2a185410c8a08ac2048586829315142a084990799051e117807c828b133469c8045007201741fe91bc80bb15142a184bd099a34e41fe83e68073051c66b8149193e053c643810502aa348c0ab8d3f00ba051461885450a86150489080390dd212f424884a91a720eec69a4147875e348c0a8814b190e413464f41179c5607146ef40c39d3a071470c40c1818206c40da8d8d215e37c2060ce8b1b5207148578e0e817b02f40df81bd1be102f670281c51cf902de01380b7028e267a05bc147016e045c4ce80bd12ce03044ce847720721d8c36287650df616ec2e985e30c32106c474873311d6248c061890d0df20c8c166816a81871864821893714560b4411e84fd0bdd030630c85bb1f321d9437d91db0afa0f0c0bd898a817b16ec05b85d3022e40043b287310bc6106c37d84330dfa1e7c4ce8585017a03041f0815b090e016487f40c186fa116c06080c3037e23ac35d84bb0726) (q (ReplayFast.packedGroup 6 0x194857827c812700a401980930066014c04480c703d900ce1d58089006606fc0e483a31d8d00ce044809f1c0642bc01483a30066063c02985d6813f022401481c1074600cc70c8053215e1d7a046ce1703823802044c029011a022404f8521096902360e783b101fe0d6405280b10dee0232058c5cb0119029655180290a46027e1a0836b06ba2cb2046c18f0a1102261bf808d005202248578093831e047a044c08d005202ac0c780b880f742bc1cc80aa80cb00a40f6874300a642bc0b440298012022406c8093059e019403d81b30c4a16e42ba82570eba49ac0148fe88113026c0014087816202d203fc00900fe021c291809b11d6294c4d1875d1e72027c509408780fe026c52a8521147101fe0708a4d0a4e28e2015c2d9005501a61b9803680ab194c06d404b838e031201dc37700fd00361ba80a48013003421a8008801b148c004c08715aa1d1c179809b001a2a644bd836b0c4a002401d847f180e0e3c02587630eba1b2c3948f3901a60fd431c813509c21c945ff400d81360154004803b08fe0bcc0448069208618c45ff8a4f180e1d1c21286190ae61dbc5fb866d03ee0034025405581360152025c00900760bcc7f3865717ee17147a68b52801b25ec1b689dc8013037400483370095002600480dd05e62b54001838301ba012a004c43701ba2fb400680cd06e62b5401e8137031e0022066c999156a003406e8bed08e61244179836b02361d1c27180cd01ca1c145b487630a22123c8408e6f06ea27ca006c0dd17da0bcc59c8999001a2b5206ec09b025a066206dc375026503260648ef903923832064c1b7252d019606c8aa300ca03cc31640c78732004a05fd0af0177063c1db40b79fde015a058c38f0716269a050d1af003e409204ac0e9204a007c06440878f4a1e4203cc231073a412202ec05d1d45018604884dc80bf06dc74840038006044201cc5711d6e06fc70a400f933a267c2dc80a30006044406c861900c223a452e823d1ed21d747ad8923035a044c23f8579091a264c1b889590072260413180bb0a2a262c875800e800702c4001805f00c3031c4c581ad143e00e202fc0b1133226744cf800301b2024c55191cd0ec6017c2e6892300f206b2001c0bf01b6000c03089450a360252030c0870007036c05f80d900c2000c24888e3016e028205fc1b301b6036405f88dd12c217442378914817f04a406c80db0c4602fc24a40db9332017c0d68f4d0071036606c8925016e24c206cc937124e0364292811081b347f428f892c81af063c0ba40d18146049a067c5770d21032e22a921500f9031e4cc855100bd01e63148078818b07140a940bd84aa404a056c1850f76041c056407f85a60372015c2db0055015e05590af002641340b480571f22007c0a1809b004d015e05580130d6a0ecc7fd801f019609a407680a3024e048a023c15b00fe2562011c66b0122011c083802b004615dc7b18fef0a7e094c321805681730e6433740b5937a02e44db809b016a26e205cc9bd0a4a26d205ac51f1369028605088d8812f0edc1cc8ff080a3025c02840798d8a486403c40a58762002a04dc0a507d2026c0528ad507721d1c317876a8167071c2d940a5814a168c0c7876c814b05048fe80b3253a0294243818f0a7614f439285fd09ae12c48d5921123ee170c1d8829f0f6a193a059c0a5031e47fc0598537031e194405a86910bc203ac9178ef0816b3a940d88f0c8167121c39284d717b6048a052c18f0149029e0bb8397031102968fe8f87025e432c1378f308037006c1bf4035890a41340868f31006a01f2050c0b511b902365a480c48073127c01c808c812f06bc75c82931c01023e2768580807300e424f408d816e251a03dc70b00f5021605e81c7039207046f240818392071c6fd405d838a3872028c1af1d7d002e1278051006e03bc127919900ba07a401b929d011603bc12780811f5a011c00540818dee025c79d405d806e03bc1279199253a022c1d182592022406c86285ff05b600ac1e891b480a30e8c1a9403780ba0144118824f006e181c1a78355209a410c7f7808c80db063c348405d849e00dc13d828100ba063c30383550b1e19fc88a866b027210f4091405d849e00dc303834f20160d5430285cb168209ec0c783a30a0a020486e864103fa12140398fff0d21012e14c804a806f17245a0827b006e15a41859043218500de5a0806d006e48d404486530146021402e85cb246a09ec0f58097011e404204bcf5702da14048ff408f83060244826808d831e0e8c348406d849e2d043bd805d02320a042da827b03ba172c16e862500da19fc1b585c10cae43743b181fd0d8a01dc1778f4520ed017613d8b410b920144118830b0ad202041d19099203601140c7866b0c2614ec02e84d9014102065a080510766063c1be807d00db16fc4c6874680a3093c5a0827b03b20e7c1a74037814a10e200ac18301221a42004c009017230a40bf817d04b247fc0154009985200240288015012e00dc0d4405180120ec40d4400987420144004809680a3002474c80a70101002603680091d32031c7188c29069637ec74f84c901260b9c0288e9280db00246fd8c2902fa0e8c0988f451d2201c41c9808f01b100260048e991bf608c40688393073a430c7488e9509920a3447540099d3230a41d18e9102fe05f4004860505ba) (ReplayFast.packedGroup 5 0x41d881cf000a07040df80a7001e3d54003808d010a41340318ddf04aa403c03f8d6f056a0644474852311bd001e0078001039e0eac39d4005801e00140038085031e0082003c013004d0016000800f000a00741d58044800b0004003904d0076028c016800f076214ec84a9025003e043c00880250c8200dc1d28029024246b400282a700a202bc76a8ebf1d763b147688e051b36056410d845907f601aa016c00f000200b400e8035006f0ebc01f403587560002016c09504aa018a009c0010756003c0c4801d013600040e7803d010a14d428c4007800e003e1d18000800f001c3298651001e013c0b981710e3d003e0008cc1038e072464b80a118bd001e328802680030004329860d0d6a00741cc839f000e0814001904d00b2010a003c001031e00b435a4001801e001c0008038801f000429780ab030e03ec08c9033073219bc02c40018002413402a4001a15e000401a801d001e034402c80490025003e00e809b0146001c815811f0012003c02d8523024900d6857803500de047c000806f1f0e009a01ac00100ca048c02584cd006a02f401b4065800242bc009812300920162000c00100ab063c34c4001800240cc09140018002007405e805500ca0e4c09e406580de1a6202ad089002500060c780550a7e42bc08f800305a6019400980010b4a126a032c18f215e047c0019043027901560c780a3024e1a62025c5ff024d00ee1b98078806f0e641aa4035849202f41ab401980ca012c6f881b51d150036014800d00320e8401b8035215e063c348848501361b0201ac01900520e8401b90af001a03ec0bb8119031e19bc0134019801a01547aa802900320b1c7ff80c900fe063c01a86d9071600ea01acf5520d60b6c01482590c2605d402a8019058e3ffc0258ea3006a009a031c12f0b06409201dc05d00ce0dac581401985a600641bb8063246a05f406a803b0c0a035a031c24f06ee3dec1d082d3246a0064118846d00d101762208a6f07162822014c37906ea007600e83a3003a0eac014403381020172014c033005212d401980290a561bca019c01d0066475403180318062030a031c033025e0076014803300f6018c00e8aa30a5612d200ec0c90bd60b0c85781070039018e01980630f8242bc036406380c601ec01980930051018e1d0807b005202ec03d80330d9a014c7a284a300ee03fc9458062813b041c05d40938bd6041c05f407b805200cc03d809301330e640c78ff10112071c16185b2812700cc0838181013245142e08184811302a47f8407b806642bc3e0809d07320304032c04b036e07246f340338066024c03d8033011207b402980930052))) (q (q (ReplayFast.packedGroup 4 0x3c0028009815a00241a790b5021a00c4043836700b90026006800306fa0b6c0228011003e0022010c37d001a005c1d98023004a181c96183530042001a012c00d002e119c1be8351069e4b0c320919f000d008e1be80170766096410640219ffa1c74798401d801e018400e401f801e020c29187868027022c0488012803b02cc00dc01d1e89005e0c7801f0052000c0108005002e003c00d809100c2060c08380b28037007c01480030042001400b800f06fa006c826808880430eac00fc25506fa402c7dc82db0006063c0c1808b0122004c0318032803b01c47af401b86fa006200bc37d23261b0400c4013801e0064826801680230904532838b1605003e0018026801300c48468003801e00140bf817d0006063c00491ff0055000e1d18002801f000c00e80050d9a14ec00791f70006063c1d783ab040a184c16b8174801f0074051850f00350026001818f075605941a740038136003c002800900063fbc048818f000a47fc0174003a15e000c04e85ea8013003c00290af0012000c2f5810701310026023818f000a0d1c0078577024642bc0048651002201f40e3805e802300140118580801f063c3488009890a0012003d1e7003100060c28000800b002400083a3000e000400281c1037a003c29a8ea2801f00741d58036800f) (ReplayFast.packedGroup 3 0x3a004c18f000a19ac0048091222600ac1d5900a8013003c0e78005025e000c00383ab075e00340268041015a163a003c017000e0014889800f0762000c1be83ab075e002c00440078006005c1be8005000e048c3498019021a007c009400786fa00140018017031e0084003801922f600441d98373003900461be8017000a001c00883a704b2083c0db81c700fe3a0c14585968043432c00240138026060a008c37d0042004400b83af00ae008c7fe801880470df405b4021874e0046008801f86e6005c007800500060df41d5818f003e006436080530111007e002917b00390046001801706fa003401081cf0e82)) (q (ReplayFast.packedGroup 2 0x63c06740018002001e1d18009001500060018001000a00440c7800d000e473c04b4011839e063c008811f00e23cc405980968023001403a807300e2039c0778f3100d9002e0028003030900260c780050012002c00c904d2196048c00680070196003a005c0051fde0014004818f208642bc003801b1fe2) (ReplayFast.packedGroup 1 0x1e0014000818f020e0024242800700060052004c001209a001c000808f0246))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24082 : (runProg 6 (evenMask 217) (s24082,get4 s24082 0) p24082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h15 h46 h47 h52 h64 h78 h91 h96 h103 h112 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s24082 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4312 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5203,Z917,Z917⟩,⟨(R u4 Z1833 4),(R Z5829 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2935 121),Z6920,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4604,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1126,(R Z5368 u103 103),Z1126,Z1126⟩,⟨(R u121 Z2115 121),Z6118,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,(R Z7184 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z392 1),(R Z4791 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1335,(R (R (R Z5507 u91 91) u124 124) u127 127),Z1335,Z1335⟩,⟨Z2328,Z6402,Z2328,Z2328⟩,⟨Z3696,(R Z7449 u46 46),Z3696,Z3696⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4882 u78 78) u127 127),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u15 Z1565 15),(R (R Z5722 u103 103) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u52 Z2681 52),Z6740,(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4382,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R Z5233 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),(R (R Z5865 u120 120) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2951 57),(R Z7018 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z243,(R Z4681 u124 124),Z243,Z243⟩,⟨Z1165,Z5403,Z1165,Z1165⟩,⟨(R Z2162 u46 46),Z6194,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3489,Z7260,Z3489,Z3489⟩⟩,⟨⟨Z466,(R (R (R Z4811 u78 78) u91 91) u126 126),Z466,Z466⟩,⟨Z1394,(R Z5555 u120 120),Z1394,Z1394⟩,⟨(R u47 (R u15 Z2416 15) 47),(R Z6478 u46 46),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3739,(R Z7723 u46 46),Z3739,Z3739⟩⟩,⟨⟨(R Z676 u46 46),(R Z5058 u91 91),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5748 u103 103) u120 120) u126 126),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u117 Z2738 117),(R Z6775 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R (R Z4038 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4501 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5275 u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1965,Z5978,Z1965,Z1965⟩,⟨(R u121 Z3039 121),Z7070,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z296 15),(R (R Z4719 u120 120) u127 127),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u96 Z1213 96),(R Z5423 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u47 Z2194 47),Z6260,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3563,(R Z7339 u46 46),Z3563,Z3563⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4845 u78 78) u120 120),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1471,(R (R Z5661 u103 103) u126 126),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6550,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3829⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z5113 u126 126),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1706,(R Z5777 u126 126),Z1706,Z1706⟩,⟨(R u53 Z2759 53),Z6824,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4158⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4554,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1087,(R (R Z5309 u120 120) u127 127),Z1087,Z1087⟩,⟨Z2042,Z6042,Z2042,Z2042⟩,⟨(R Z3233 u64 64),Z7122,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4763 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1299,(R Z5473 u91 91),Z1299,Z1299⟩,⟨Z2242,Z6322,Z2242,Z2242⟩,⟨Z3603,Z7412,Z3603,Z3603⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4864 u78 78) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1508,(R Z5698 u120 120),Z1508,Z1508⟩,⟨(R Z2610 u116 116),(R Z6657 u46 46),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3875⟩,⟨⟨Z885,(R Z5170 u126 126),Z885,Z885⟩,⟨Z1765,(R Z5804 u124 124),Z1765,Z1765⟩,⟨(R u52 Z2878 52),Z6895,(R u52 Z2878 52),(R u52 Z2878 52)⟩,(R Z4238 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4327 u91 91) u103 103),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z941,(R Z5207 u127 127),Z941,Z941⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R Z5836 u124 124) u127 127),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u121 Z2939 121),Z6934,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4610 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1130,(R (R Z5372 u103 103) u127 127),Z1130,Z1130⟩,⟨(R u121 Z2123 121),Z6130,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3378,Z7192,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4796 u78 78) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1339,(R Z5531 u127 127),Z1339,Z1339⟩,⟨(R Z2345 u111 111),Z6418,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3713,Z7468,Z3713,Z3713⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4892 u78 78) u126 126),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u15 Z1569 15),(R (R Z5729 u103 103) u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2721 53),Z6749,(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4398,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z5256 u126 126),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1924,(R (R (R Z5869 u120 120) u124 124) u126 126),Z1924,Z1924⟩,⟨(R u121 Z2980 121),Z7043,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z250,(R Z4690 u127 127),Z250,Z250⟩,⟨Z1177,(R Z5407 u127 127),Z1177,Z1177⟩,⟨Z2177,Z6210,Z2177,Z2177⟩,⟨Z3498,Z7295,Z3498,Z3498⟩⟩,⟨⟨Z482,(R Z4816 u78 78),Z482,Z482⟩,⟨Z1410,(R Z5562 u120 120),Z1410,Z1410⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6501,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3778,Z7803,Z3778,Z3778⟩⟩,⟨⟨(R u15 Z708 15),Z5074,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z5752 u103 103) u126 126) u127 127),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u117 Z2744 117),Z6784,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z4043 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4513 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1044,(R Z5282 u124 124),Z1044,Z1044⟩,⟨Z1972,Z5989,Z1972,Z1972⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7076,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4725 u124 124) u127 127),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1231 u120 120),(R (R Z5429 u91 91) u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2213,Z6274,Z2213,Z2213⟩,⟨Z3572,Z7356,Z3572,Z3572⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4849 u78 78) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1479,(R Z5669 u124 124),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6570,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3837⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z5135 u124 124),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1729,(R Z5782 u127 127),Z1729,Z1729⟩,⟨(R u53 Z2763 53),Z6834,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4574 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1098,(R Z5318 u91 91),Z1098,Z1098⟩,⟨(R Z2055 u48 48),Z6058,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3325,Z7129,Z3325,Z3325⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4767 u78 78) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1310,(R (R Z5480 u91 91) u127 127),Z1310,Z1310⟩,⟨(R Z2267 u48 48),(R Z6333 u46 46),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3637,Z7425,Z3637,Z3637⟩⟩,⟨⟨(R u68 Z590 68),(R Z4868 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1518,(R (R Z5704 u120 120) u127 127),Z1518,Z1518⟩,⟨(R Z2661 u116 116),Z6714,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3879⟩,⟨⟨Z891,(R Z5181 u126 126),Z891,Z891⟩,⟨Z1790,(R (R Z5811 u120 120) u124 124),Z1790,Z1790⟩,⟨(R u57 Z2918 57),Z6904,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4346 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R Z5213 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1857 68),(R Z5855 u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2943 121),Z6940,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4619 u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R Z5386 u120 120),Z1137,Z1137⟩,⟨Z2136,Z6150,Z2136,Z2136⟩,⟨Z3417,(R Z7198 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4801 u78 78) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1347,(R (R Z5538 u103 103) u120 120),Z1347,Z1347⟩,⟨(R u112 Z2376 112),(R Z6434 u46 46),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3727,Z7567,Z3727,Z3727⟩⟩,⟨⟨Z657,(R (R Z4896 u78 78) u126 126),Z657,Z657⟩,⟨(R u15 Z1573 15),(R (R Z5739 u103 103) u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2726 53),(R Z6760 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R (R Z4007 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4418 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5262 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1947,Z5914,Z1947,Z1947⟩,⟨Z2999,(R Z7049 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z264,(R Z4699 u124 124),Z264,Z264⟩,⟨Z1181,(R (R Z5412 u120 120) u124 124),Z1181,Z1181⟩,⟨Z2183,Z6234,Z2183,Z2183⟩,⟨Z3530,Z7299,Z3530,Z3530⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4822 u78 78) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1420 u32 32),(R Z5573 u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6514,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3799⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5087 u127 127),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5762,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 Z2751 117),Z6795,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4522 u103 103),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1059 117),(R Z5289 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1976,Z6005,Z1976,Z1976⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7107,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z334,(R (R Z4732 u126 126) u127 127),Z334,Z334⟩,⟨(R u57 Z1248 57),(R (R Z5453 u91 91) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z6298,Z2230,Z2230⟩,⟨Z3585,Z7363,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4854 u78 78) u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1496,(R Z5679 u127 127),Z1496,Z1496⟩,⟨Z2560,Z6606,Z2560,Z2560⟩,Z3858⟩,⟨⟨(R u1 Z814 1),Z5149,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R (R Z5787 u124 124) u127 127),Z1744,Z1744⟩,⟨(R u53 Z2808 53),(R Z6844 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4579 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1105,(R Z5329 u103 103),Z1105,Z1105⟩,⟨Z2083,Z6074,Z2083,Z2083⟩,⟨Z3337,Z7139,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4782 u78 78) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,(R Z5494 u91 91),Z1316,Z1316⟩,⟨(R u112 Z2275 112),Z6354,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3645,(R Z7430 u46 46),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4873 u78 78) u124 124),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R Z1526 u32 32),(R Z5711 u103 103),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u52 Z2667 52),Z6725,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3883⟩,⟨⟨Z901,(R (R Z5188 u120 120) u126 126),Z901,Z901⟩,⟨Z1815,(R (R Z5815 u124 124) u127 127),Z1815,Z1815⟩,⟨(R u57 Z2926 57),Z6908,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4362 u91 91) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R (R Z5220 u91 91) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R (R Z5860 u124 124) u126 126),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6992,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4638 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,(R Z5393 u120 120),Z1155,Z1155⟩,⟨Z2151,Z6174,Z2151,Z2151⟩,⟨Z3470,(R Z7234 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z440,(R (R Z4805 u78 78) u91 91),Z440,Z440⟩,⟨Z1363,Z5543,Z1363,Z1363⟩,⟨(R u47 Z2412 47),Z6462,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3733,(R Z7674 u46 46),Z3733,Z3733⟩⟩,⟨⟨Z664,(R (R (R Z4900 u78 78) u120 120) u127 127),Z664,Z664⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5743 u103 103) u120 120),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u53 Z2732 53),Z6769,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4471 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R (R Z5267 u103 103) u127 127),Z1023,Z1023⟩,⟨Z1959,Z5962,Z1959,Z1959⟩,⟨(R u57 Z3010 57),Z7058,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4714 u120 120) u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1205,(R (R Z5417 u126 126) u127 127),Z1205,Z1205⟩,⟨Z2187,Z6246,Z2187,Z2187⟩,⟨Z3543,Z7320,Z3543,Z3543⟩⟩,⟨⟨Z517,(R (R Z4838 u78 78) u103 103),Z517,Z517⟩,⟨Z1450,(R (R Z5583 u120 120) u127 127),Z1450,Z1450⟩,⟨(R u112 Z2498 112),Z6541,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3809⟩,⟨⟨(R u15 Z716 15),(R Z5094 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1692 65),(R Z5767 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2755 53),Z6819,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z4134⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4542 u103 103) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R Z5300 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u47 Z1995 47),Z6030,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7113,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4756 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5462 u91 91) u103 103) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u111 111),Z6310,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3593,(R Z7384 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1500,Z5693,Z1500,Z1500⟩,⟨Z2606,Z6634,Z2606,Z2606⟩,Z3866⟩,⟨⟨(R u65 Z845 65),(R Z5164 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,(R Z5794 u126 126),Z1761,Z1761⟩,⟨(R u53 Z2820 53),Z6885,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4218⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4591,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1119,(R Z5339 u127 127),Z1119,Z1119⟩,⟨(R u57 Z2095 57),Z6102,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,Z7176,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z379 68),(R Z4787 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1326,(R (R Z5502 u91 91) u127 127),Z1326,Z1326⟩,⟨Z2295,Z6370,Z2295,Z2295⟩,⟨Z3674,Z7444,Z3674,Z3674⟩⟩,⟨⟨Z618,(R Z4878 u78 78),Z618,Z618⟩,⟨(R u96 Z1537 96),(R Z5717 u103 103),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u52 Z2671 52),Z6736,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3950⟩,⟨⟨Z911,(R Z5193 u91 91),Z911,Z911⟩,⟨(R u4 Z1825 4),(R Z5825 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2930 121),Z6912,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4298 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4314 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,(R Z5204 u120 120),Z935,Z935⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5831 u127 127),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u121 Z2936 121),Z6922,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4606 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1127,(R (R Z5369 u103 103) u120 120),Z1127,Z1127⟩,⟨(R u121 Z2117 121),Z6122,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,Z7189,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R Z4793 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1336,Z1336⟩,⟨Z2330,Z6406,Z2330,Z2330⟩,⟨Z3707,Z7455,Z3707,Z3707⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4889 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1566,(R (R Z5723 u103 103) u126 126),Z1566,Z1566⟩,⟨(R u52 Z2683 52),Z6742,(R u52 Z2683 52),(R u52 Z2683 52)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4386,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R Z5234 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),(R (R Z5866 u124 124) u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2952 57),(R Z7023 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z244,(R Z4682 u124 124),Z244,Z244⟩,⟨Z1169,(R Z5404 u120 120),Z1169,Z1169⟩,⟨Z2166,Z6198,Z2166,Z2166⟩,⟨Z3491,(R Z7261 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z469,(R (R (R Z4812 u78 78) u91 91) u127 127),Z469,Z469⟩,⟨Z1398,(R Z5556 u124 124),Z1398,Z1398⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6493,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3741,Z7735,Z3741,Z3741⟩⟩,⟨⟨(R Z677 u46 46),(R Z5070 u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R Z5749 u103 103) u120 120) u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u117 Z2740 117),Z6781,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R Z4039 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4502 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1039 53),(R Z5276 u127 127),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1968,Z5982,Z1968,Z1968⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7071,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4720 u120 120) u127 127),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1216 96),(R Z5425 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u47 Z2196 47),Z6262,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3564,Z7343,Z3564,Z3564⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4846 u78 78) u124 124),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1472,(R (R Z5662 u103 103) u127 127),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6553 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3830⟩,⟨⟨(R u15 Z722 15),(R Z5114 u127 127),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1712,(R Z5778 u127 127),Z1712,Z1712⟩,⟨(R u53 Z2760 53),(R Z6825 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4566,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,(R (R Z5311 u124 124) u127 127),Z1088,Z1088⟩,⟨Z2046,Z6046,Z2046,Z2046⟩,⟨Z3317,Z7123,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4764 u78 78) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1300,(R Z5476 u91 91),Z1300,Z1300⟩,⟨Z2245,Z6326,Z2245,Z2245⟩,⟨Z3613,Z7413,Z3613,Z3613⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4865 u78 78) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1509,(R Z5699 u124 124),Z1509,Z1509⟩,⟨Z2611,(R Z6658 u46 46),Z2611,Z2611⟩,Z3876⟩,⟨⟨Z887,(R Z5171 u127 127),Z887,Z887⟩,⟨Z1787,(R Z5806 u127 127),Z1787,Z1787⟩,⟨(R Z2883 u64 64),(R Z6897 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4242 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4330 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z956,(R Z5208 u91 91),Z956,Z956⟩,⟨(R u68 Z1848 68),(R (R Z5837 u126 126) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2940 121),Z6935,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4612 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,Z5374,Z1134,Z1134⟩,⟨(R u121 Z2125 121),Z6138,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,Z7193,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4797 u78 78) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1340,(R Z5534 u103 103),Z1340,Z1340⟩,⟨Z2346,Z6422,Z2346,Z2346⟩,⟨Z3719,Z7474,Z3719,Z3719⟩⟩,⟨⟨Z653,(R (R Z4893 u78 78) u127 127),Z653,Z653⟩,⟨(R u15 Z1570 15),(R (R Z5730 u103 103) u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u53 Z2722 53),Z6754,(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4406 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 (R u4 Z990 4) 52),(R Z5258 u103 103),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1928,(R (R (R Z5870 u120 120) u124 124) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2981 121),Z7044,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z251,(R Z4691 u127 127),Z251,Z251⟩,⟨Z1178,(R Z5408 u120 120),Z1178,Z1178⟩,⟨Z2178,Z6213,Z2178,Z2178⟩,⟨Z3500,Z7296,Z3500,Z3500⟩⟩,⟨⟨(R Z487 u78 78),(R Z4817 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1415 u32 32),(R Z5563 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6502,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3780,(R Z7804 u46 46),Z3780,Z3780⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z5079,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5753,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u117 Z2745 117),Z6787,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z4045 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4515 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5283 u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1973,Z5990,Z1973,Z1973⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7077,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4726 u124 124) u127 127),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1235,(R (R Z5430 u91 91) u127 127),Z1235,Z1235⟩,⟨Z2219,(R Z6278 u46 46),Z2219,Z2219⟩,⟨Z3575,Z7357,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4850 u78 78) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1485,(R Z5671 u127 127),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6578,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3840⟩,⟨⟨Z758,(R Z5142 u103 103),Z758,Z758⟩,⟨Z1735,(R (R Z5783 u120 120) u124 124),Z1735,Z1735⟩,⟨(R u117 Z2785 117),Z6839,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4182 u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4575 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1099,(R Z5322 u91 91),Z1099,Z1099⟩,⟨(R Z2056 u48 48),Z6061,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3327,Z7131,Z3327,Z3327⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4773 u78 78) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1311,(R (R Z5484 u91 91) u120 120),Z1311,Z1311⟩,⟨(R Z2268 u48 48),(R Z6334 u46 46),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3639,Z7426,Z3639,Z3639⟩⟩,⟨⟨(R u68 Z592 68),(R Z4870 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1519,(R (R Z5706 u124 124) u127 127),Z1519,Z1519⟩,⟨(R Z2662 u116 116),Z6716,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3880⟩,⟨⟨Z895,(R Z5182 u127 127),Z895,Z895⟩,⟨Z1799,(R (R Z5812 u120 120) u126 126),Z1799,Z1799⟩,⟨(R u57 Z2920 57),Z6905,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4354 u91 91) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u91 91),(R Z5214 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1859 68),(R Z5856 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2944 121),Z6941,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4620 u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,(R Z5387 u124 124),Z1146,Z1146⟩,⟨Z2138,(R Z6154 u46 46),Z2138,Z2138⟩,⟨Z3418,(R Z7211 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1349,(R (R Z5539 u103 103) u124 124),Z1349,Z1349⟩,⟨Z2379,Z6450,Z2379,Z2379⟩,⟨Z3729,(R Z7584 u46 46),Z3729,Z3729⟩⟩,⟨⟨Z658,(R (R Z4897 u78 78) u127 127),Z658,Z658⟩,⟨(R u96 Z1581 96),(R (R Z5740 u103 103) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u53 Z2728 53),Z6764,(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R Z4010 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4419 u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5264 u103 103) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1948 u46 46),Z5923,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3000 57),Z7053,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z270,(R Z4704 u126 126),Z270,Z270⟩,⟨Z1182,(R (R Z5413 u120 120) u126 126),Z1182,Z1182⟩,⟨Z2184,Z6236,Z2184,Z2184⟩,⟨Z3531,Z7301,Z3531,Z3531⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4823 u78 78) u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u96 Z1432 96),(R Z5576 u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u112 Z2495 112),(R Z6518 u46 46),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3800⟩,⟨⟨(R u15 Z713 15),(R Z5088 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1653 96),(R Z5764 u120 120),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u117 Z2752 117),Z6796,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4122⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4530 u103 103),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),(R Z5290 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u47 Z1982 47),Z6006,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7108,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4752 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R (R Z5456 u91 91) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,Z6302,Z2235,Z2235⟩,⟨Z3586,Z7364,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1497,(R Z5683 u120 120),Z1497,Z1497⟩,⟨(R u52 Z2576 52),Z6610,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3859⟩,⟨⟨(R u1 Z817 1),(R Z5155 u126 126),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,(R (R Z5788 u126 126) u127 127),Z1749,Z1749⟩,⟨(R u53 Z2809 53),Z6850,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4198⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4582 u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1113,Z5332,Z1113,Z1113⟩,⟨(R u57 Z2086 57),Z6078,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3339,(R Z7141 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4783 u78 78) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1317,(R (R Z5495 u91 91) u120 120),Z1317,Z1317⟩,⟨(R u112 Z2279 112),Z6358,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3647,Z7434,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z603 15),(R (R Z4874 u78 78) u126 126),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u96 Z1527 96),(R (R Z5713 u103 103) u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u52 Z2668 52),(R Z6727 u46 46),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3884⟩,⟨⟨Z903,(R (R Z5189 u120 120) u127 127),Z903,Z903⟩,⟨(R Z1817 u103 103),(R (R Z5816 u126 126) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2927 57),Z6909,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4366 u91 91) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R (R Z5221 u91 91) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),(R (R Z5861 u124 124) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2948 57),Z7003,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z225,Z4674,Z225,Z225⟩,⟨Z1158,(R Z5394 u124 124),Z1158,Z1158⟩,⟨(R Z2157 u46 46),Z6182,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3471,(R Z7244 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z459,(R (R Z4808 u78 78) u91 91),Z459,Z459⟩,⟨Z1364,(R Z5547 u120 120),Z1364,Z1364⟩,⟨(R u47 Z2413 47),Z6466,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3735,(R Z7701 u46 46),Z3735,Z3735⟩⟩,⟨⟨Z666,(R (R (R Z4901 u78 78) u124 124) u126 126),Z666,Z666⟩,⟨(R u96 Z1637 96),(R (R Z5744 u103 103) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2735 53),Z6770,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4478,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z5268,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1961,Z5966,Z1961,Z1961⟩,⟨(R u57 Z3011 57),Z7059,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4716 u120 120) u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1207 u32 32),(R Z5419 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2188,Z6250,Z2188,Z2188⟩,⟨Z3546,Z7323,Z3546,Z3546⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4840 u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1453,(R (R Z5585 u124 124) u127 127),Z1453,Z1453⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6545,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3823⟩,⟨⟨(R u15 Z717 15),(R Z5096 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1694 65),Z5774,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2756 53),Z6820,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4146 u103 103)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4546 u103 103) u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z5301 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2000,Z6034,Z2000,Z2000⟩,⟨(R (R Z3182 u46 46) u64 64),Z7118,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4757 u78 78) u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z6314,Z2239,Z2239⟩,⟨Z3594,(R Z7388 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z574 68),(R Z4860 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,(R Z5694 u120 120),Z1505,Z1505⟩,⟨(R Z2607 u116 116),(R Z6638 u46 46),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3868⟩,⟨⟨(R u65 Z849 65),Z5166,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,(R Z5795 u127 127),Z1762,Z1762⟩,⟨(R u53 Z2821 53),Z6886,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4222⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4592,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1123,(R Z5359 u120 120),Z1123,Z1123⟩,⟨(R u57 Z2100 57),Z6106,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,Z7178,Z3353,Z3353⟩⟩,⟨⟨Z384,(R (R Z4788 u78 78) u103 103),Z384,Z384⟩,⟨Z1328,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1328,Z1328⟩,⟨(R u47 Z2308 47),Z6378,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3675,Z7445,Z3675,Z3675⟩⟩,⟨⟨Z619,(R (R Z4879 u78 78) u120 120),Z619,Z619⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5719 u103 103),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u52 Z2675 52),Z6737,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3954⟩,⟨⟨Z913,Z5194,Z913,Z913⟩,⟨(R u4 Z1827 4),(R Z5826 u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2932 121),(R Z6913 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4302 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4322 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z938,(R Z5205 u124 124),Z938,Z938⟩,⟨(R u4 Z1836 4),(R (R Z5833 u120 120) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2937 121),Z6923,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4608 u120 120),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1128,(R (R Z5370 u103 103) u124 124),Z1128,Z1128⟩,⟨(R u121 Z2119 121),Z6126,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,Z7190,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R Z4794 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1337,(R Z5521 u103 103),Z1337,Z1337⟩,⟨(R Z2342 u111 111),Z6409,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3710,(R Z7457 u46 46),Z3710,Z3710⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4890 u78 78) u120 120),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u15 Z1567 15),(R (R Z5724 u103 103) u127 127),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u52 Z2684 52),(R Z6744 u46 46),(R u52 Z2684 52),(R u52 Z2684 52)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z5247 u103 103),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u117 Z1914 117),(R (R Z5867 u124 124) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2953 57),Z7038,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z248,(R Z4683 u124 124),Z248,Z248⟩,⟨Z1175,(R Z5405 u124 124),Z1175,Z1175⟩,⟨Z2173,Z6202,Z2173,Z2173⟩,⟨Z3493,(R Z7279 u46 46),Z3493,Z3493⟩⟩,⟨⟨Z470,(R Z4814 u78 78),Z470,Z470⟩,⟨Z1403,(R Z5557 u126 126),Z1403,Z1403⟩,⟨(R u47 Z2418 47),Z6494,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3756,(R Z7737 u46 46),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z706 15),(R Z5071 u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1644 96),(R (R (R Z5750 u103 103) u124 124) u126 126),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u117 Z2741 117),Z6782,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4041 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4506 u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),Z5280,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1970,Z5985,Z1970,Z1970⟩,⟨(R u52 Z3072 52),Z7072,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨Z304,(R (R Z4721 u124 124) u126 126),Z304,Z304⟩,⟨(R u96 Z1219 96),(R (R Z5427 u91 91) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2198,Z6266,Z2198,Z2198⟩,⟨Z3566,Z7344,Z3566,Z3566⟩⟩,⟨⟨Z546,(R (R Z4847 u78 78) u126 126),Z546,Z546⟩,⟨Z1473,Z5666,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6554 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3833⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5132,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1718,(R Z5779 u120 120),Z1718,Z1718⟩,⟨(R u53 Z2761 53),Z6829,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4570,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1090,(R (R Z5312 u126 126) u127 127),Z1090,Z1090⟩,⟨(R Z2052 u48 48),Z6050,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3319,(R Z7124 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4765 u78 78) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R (R Z5478 u91 91) u124 124),Z1302,Z1302⟩,⟨Z2258,Z6329,Z2258,Z2258⟩,⟨Z3620,Z7423,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4866 u78 78) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1510,(R Z5701 u127 127),Z1510,Z1510⟩,⟨(R u52 Z2623 52),(R Z6673 u46 46),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3877⟩,⟨⟨Z888,(R Z5179 u120 120),Z888,Z888⟩,⟨Z1788,(R Z5807 u120 120),Z1788,Z1788⟩,⟨(R u57 Z2914 57),Z6901,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4246 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4334 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R Z5210 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1851 68),(R Z5853 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2941 121),Z6936,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4617 u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R Z5379 u124 124),Z1135,Z1135⟩,⟨(R u121 Z2126 121),Z6142,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3412,Z7196,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4798 u78 78) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1342,(R Z5536 u103 103),Z1342,Z1342⟩,⟨(R Z2347 u111 111),Z6426,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3725,(R Z7475 u46 46),Z3725,Z3725⟩⟩,⟨⟨Z654,(R (R Z4894 u78 78) u120 120),Z654,Z654⟩,⟨Z1571,(R (R Z5731 u103 103) u127 127),Z1571,Z1571⟩,⟨(R u53 Z2724 53),Z6755,(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4410 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R Z5259 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1937,Z1937⟩,⟨(R u121 Z2982 121),Z7047,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z254,(R Z4692 u127 127),Z254,Z254⟩,⟨Z1179,(R Z5409 u124 124),Z1179,Z1179⟩,⟨Z2179,Z6214,Z2179,Z2179⟩,⟨Z3505,Z7297,Z3505,Z3505⟩⟩,⟨⟨(R Z488 u78 78),(R Z4818 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1418,(R Z5564 u126 126),Z1418,Z1418⟩,⟨(R u112 Z2491 112),Z6506,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3793,(R Z7819 u46 46),Z3793,Z3793⟩⟩,⟨⟨(R u15 Z710 15),Z5080,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5759 u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u117 Z2747 117),Z6788,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4046 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4518 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5284 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1974,Z5998,Z1974,Z1974⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7078 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4727 u124 124) u127 127),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 Z1239 57),(R Z5445 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R Z6280 u46 46),Z2224,Z2224⟩,⟨Z3581,(R Z7358 u46 46),Z3581,Z3581⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4851 u78 78) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1487,Z5675,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6585 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3841⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z5146 u103 103) u126 126),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1736,(R (R Z5784 u120 120) u126 126),Z1736,Z1736⟩,⟨(R u117 Z2786 117),Z6842,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4577 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1100,(R (R Z5323 u91 91) u120 120),Z1100,Z1100⟩,⟨(R u112 Z2071 112),Z6062,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3331,Z7132,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z367 68),(R Z4778 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1312,(R (R Z5485 u91 91) u124 124),Z1312,Z1312⟩,⟨(R u112 Z2269 112),(R Z6336 u46 46),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3642,Z7428,Z3642,Z3642⟩⟩,⟨⟨Z595,(R Z4871 u78 78),Z595,Z595⟩,⟨Z1520,(R (R Z5707 u126 126) u127 127),Z1520,Z1520⟩,⟨(R Z2663 u116 116),Z6718,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3881⟩,⟨⟨Z897,(R Z5185 u126 126),Z897,Z897⟩,⟨Z1805,(R (R Z5813 u120 120) u127 127),Z1805,Z1805⟩,⟨(R u57 Z2921 57),Z6906,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4270 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4358 u91 91) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z5216 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1862 68),(R (R Z5858 u120 120) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2945 121),(R Z6942 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4626,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R Z5388 u126 126),Z1151,Z1151⟩,⟨Z2140,Z6170,Z2140,Z2140⟩,⟨Z3422,(R Z7223 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4803 u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R (R Z5540 u103 103) u126 126),Z1355,Z1355⟩,⟨(R u112 Z2385 112),Z6453,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3730,(R Z7601 u46 46),Z3730,Z3730⟩⟩,⟨⟨Z660,(R (R (R Z4898 u78 78) u120 120) u124 124),Z660,Z660⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R Z5741 u103 103) u126 126),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R u53 Z2729 53),Z6767,(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4469 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5265 u103 103) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1949 u46 46),Z5954,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3002 57),Z7056,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4707 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1186,(R (R Z5414 u120 120) u127 127),Z1186,Z1186⟩,⟨Z2185,Z6238,Z2185,Z2185⟩,⟨Z3534,Z7302,Z3534,Z3534⟩⟩,⟨⟨Z493,(R (R Z4824 u78 78) u126 126),Z493,Z493⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5580 u127 127),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6537,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3801⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R Z5091 u91 91) u103 103),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u1 Z1663 1),(R Z5765 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2753,Z6808,Z2753,Z2753⟩,Z4126⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4538 u103 103) u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z5291 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z6010,Z1984,Z1984⟩,⟨(R (R Z3179 u46 46) u64 64),Z7109,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4753 u78 78) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5460 u91 91) u103 103) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2236 u111 111),Z6306,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3589,Z7365,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,(R Z5684 u124 124),Z1498,Z1498⟩,⟨Z2585,(R Z6614 u46 46),Z2585,Z2585⟩,Z3860⟩,⟨⟨(R u1 Z819 1),(R Z5156 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1755,(R Z5792 u120 120),Z1755,Z1755⟩,⟨(R u53 Z2810 53),(R Z6852 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4206⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4586 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1114,(R Z5336 u120 120),Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6082,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,(R Z7159 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4784 u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1322,(R (R Z5498 u91 91) u127 127),Z1322,Z1322⟩,⟨(R u112 Z2281 112),Z6361,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3649,Z7438,Z3649,Z3649⟩⟩,⟨⟨Z609,(R (R Z4875 u78 78) u127 127),Z609,Z609⟩,⟨(R u96 Z1528 96),(R (R Z5715 u103 103) u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u52 Z2669 52),Z6732,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3886⟩,⟨⟨Z905,(R (R Z5191 u124 124) u127 127),Z905,Z905⟩,⟨Z1818,Z5823,Z1818,Z1818⟩,⟨(R u57 Z2928 57),Z6910,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4374,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z5231 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R (R Z5862 u126 126) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2949 57),(R Z7005 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z228,Z4676,Z228,Z228⟩,⟨Z1161,(R Z5395 u126 126),Z1161,Z1161⟩,⟨(R Z2159 u46 46),Z6190,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3472,Z7248,Z3472,Z3472⟩⟩,⟨⟨Z461,(R (R (R Z4809 u78 78) u91 91) u120 120),Z461,Z461⟩,⟨Z1365,(R Z5548 u124 124),Z1365,Z1365⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6470,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3737,(R Z7708 u46 46),Z3737,Z3737⟩⟩,⟨⟨Z669,(R (R (R Z4902 u78 78) u124 124) u127 127),Z669,Z669⟩,⟨(R u96 Z1638 96),(R (R Z5746 u103 103) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u53 Z2736 53),Z6773,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z4034 u78 78) u120 120)⟩⟩,⟨⟨⟨Z88,Z4482,Z88,Z88⟩,⟨(R u53 Z1032 53),Z5269,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1962,Z5970,Z1962,Z1962⟩,⟨(R u57 Z3012 57),Z7062,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z281,(R (R Z4717 u120 120) u127 127),Z281,Z281⟩,⟨(R Z1208 u32 32),(R (R Z5420 u91 91) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2189,Z6253,Z2189,Z2189⟩,⟨Z3547,Z7333,Z3547,Z3547⟩⟩,⟨⟨(R Z541 u79 79),(R Z4843 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1469,(R (R Z5586 u126 126) u127 127),Z1469,Z1469⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6546,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3826⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z5101 u91 91) u127 127),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u65 Z1700 65),(R Z5775 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2757 53),Z6821,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z4150⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4550 u103 103) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1076,(R Z5302 u127 127),Z1076,Z1076⟩,⟨Z2033,Z6038,Z2033,Z2033⟩,⟨(R Z3183 u46 46),Z7119,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4758 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,(R Z5465 u91 91),Z1288,Z1288⟩,⟨(R Z2240 u111 111),Z6316,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3595,Z7399,Z3595,Z3595⟩⟩,⟨⟨(R u68 Z577 68),(R Z4862 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1506,(R Z5695 u124 124),Z1506,Z1506⟩,⟨(R Z2608 u116 116),Z6653,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3873⟩,⟨⟨Z864,(R Z5168 u120 120),Z864,Z864⟩,⟨Z1763,Z5802,Z1763,Z1763⟩,⟨(R u53 Z2822 53),Z6891,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4230⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4598,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1124,(R Z5361 u126 126),Z1124,Z1124⟩,⟨(R u57 Z2102 57),Z6110,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3355,Z7179,Z3355,Z3355⟩⟩,⟨⟨Z387,(R Z4789 u78 78),Z387,Z387⟩,⟨Z1330,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1330,Z1330⟩,⟨Z2313,Z6382,Z2313,Z2313⟩,⟨Z3684,Z7447,Z3684,Z3684⟩⟩,⟨⟨Z644,(R (R Z4880 u78 78) u124 124),Z644,Z644⟩,⟨Z1553,(R Z5720 u103 103),Z1553,Z1553⟩,⟨(R u52 Z2677 52),Z6738,(R u52 Z2677 52),(R u52 Z2677 52)⟩,(R Z3958 u120 120)⟩,⟨⟨Z914,Z5199,Z914,Z914⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5827 u127 127),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u121 Z2933 121),Z6917,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4306 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4326 u91 91) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,(R Z5206 u126 126),Z940,Z940⟩,⟨(R u52 (R u4 Z1837 4) 52),(R (R Z5834 u120 120) u127 127),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u121 Z2938 121),(R Z6928 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4609 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1129,(R (R Z5371 u103 103) u126 126),Z1129,Z1129⟩,⟨(R u121 Z2121 121),Z6129,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3376,Z7191,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4795 u78 78) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1338,(R Z5528 u120 120),Z1338,Z1338⟩,⟨(R Z2344 u111 111),Z6414,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3712,(R Z7464 u46 46),Z3712,Z3712⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4891 u78 78) u124 124),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1568,(R (R Z5728 u103 103) u120 120),Z1568,Z1568⟩,⟨(R u52 Z2690 52),Z6748,(R u52 Z2690 52),(R u52 Z2690 52)⟩,(R Z3987 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R Z5254 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),(R (R Z5868 u126 126) u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2954 57),Z7042,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z249,(R Z4686 u126 126),Z249,Z249⟩,⟨Z1176,(R Z5406 u126 126),Z1176,Z1176⟩,⟨Z2174,Z6206,Z2174,Z2174⟩,⟨Z3495,(R Z7283 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z476,(R (R Z4815 u78 78) u103 103),Z476,Z476⟩,⟨Z1404,(R Z5558 u127 127),Z1404,Z1404⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6498,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3763,Z7742,Z3763,Z3763⟩⟩,⟨⟨(R u15 Z707 15),(R Z5072 u127 127),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R (R Z5751 u103 103) u124 124) u127 127),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u117 Z2742 117),Z6783,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z4042 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4510 u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5281 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1971,Z5986,Z1971,Z1971⟩,⟨(R Z3075 u64 64),Z7073,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z310,(R (R Z4722 u124 124) u126 126),Z310,Z310⟩,⟨(R u96 Z1222 96),(R (R Z5428 u91 91) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u47 Z2207 47),Z6270,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3570,Z7353,Z3570,Z3570⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4848 u78 78) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1476,Z5667,Z1476,Z1476⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6556 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3835⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z5134 u120 120),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1723,(R Z5780 u124 124),Z1723,Z1723⟩,⟨(R u53 Z2762 53),Z6831,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4177 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4573 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1093,(R Z5313 u91 91),Z1093,Z1093⟩,⟨Z2053,Z6054,Z2053,Z2053⟩,⟨Z3323,Z7128,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4766 u78 78) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,(R (R Z5479 u91 91) u126 126),Z1305,Z1305⟩,⟨(R Z2264 u48 48),Z6330,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3633,Z7424,Z3633,Z3633⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4867 u78 78) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1517,(R (R Z5703 u120 120) u126 126),Z1517,Z1517⟩,⟨(R Z2660 u116 116),(R Z6674 u46 46),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3878⟩,⟨⟨Z890,(R Z5180 u124 124),Z890,Z890⟩,⟨Z1789,(R Z5808 u124 124),Z1789,Z1789⟩,⟨(R u57 Z2917 57),Z6902,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4250 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4338 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R Z5212 u91 91),Z966,Z966⟩,⟨(R u68 Z1853 68),(R Z5854 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2942 121),Z6937,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4618 u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1136,(R Z5380 u126 126),Z1136,Z1136⟩,⟨(R u121 Z2128 121),Z6146,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,Z7197,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4799 u78 78) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1346,(R Z5537 u103 103),Z1346,Z1346⟩,⟨(R u112 Z2375 112),Z6430,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3726,Z7501,Z3726,Z3726⟩⟩,⟨⟨Z655,(R (R Z4895 u78 78) u124 124),Z655,Z655⟩,⟨(R u15 Z1572 15),(R Z5738 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u53 Z2725 53),Z6759,(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R (R Z4006 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4414 u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5260 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1945 u46 46),(R (R (R Z5872 u124 124) u126 126) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7048,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z257,(R Z4697 u124 124),Z257,Z257⟩,⟨Z1180,(R Z5411 u127 127),Z1180,Z1180⟩,⟨Z2180,(R Z6218 u46 46),Z2180,Z2180⟩,⟨Z3521,Z7298,Z3521,Z3521⟩⟩,⟨⟨Z490,(R Z4820 u78 78),Z490,Z490⟩,⟨(R Z1419 u32 32),(R Z5565 u127 127),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6510,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3794,(R Z7833 u46 46),Z3794,Z3794⟩⟩,⟨⟨(R u15 Z711 15),(R Z5086 u126 126),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5760 u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u117 Z2748 117),(R Z6789 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z4047 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4520 u103 103),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R Z5288 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1975,Z6002,Z1975,Z1975⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7097,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4730 u126 126) u127 127),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),(R Z5446 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z6294,Z2225,Z2225⟩,⟨Z3583,Z7362,Z3583,Z3583⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4853 u78 78) u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,(R Z5677 u124 124),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6602,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3854⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R (R Z5147 u103 103) u127 127),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1738,(R (R Z5785 u120 120) u127 127),Z1738,Z1738⟩,⟨(R u117 Z2789 117),Z6843,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4190⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4578 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1101,(R (R Z5326 u91 91) u127 127),Z1101,Z1101⟩,⟨(R (R Z2079 u103 103) u120 120),Z6070,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3333,(R Z7133 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4780 u78 78) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1313,(R (R Z5487 u91 91) u127 127),Z1313,Z1313⟩,⟨(R u112 Z2273 112),Z6350,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3644,Z7429,Z3644,Z3644⟩⟩,⟨⟨Z599,(R (R Z4872 u78 78) u120 120),Z599,Z599⟩,⟨(R Z1521 u32 32),(R Z5708 u103 103),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2665,Z6722,Z2665,Z2665⟩,Z3882⟩,⟨⟨Z899,(R Z5186 u127 127),Z899,Z899⟩,⟨(R Z1814 u103 103),(R (R Z5814 u124 124) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2922 57),Z6907,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4359 u91 91) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R (R Z5218 u91 91) u120 120),Z970,Z970⟩,⟨(R Z1865 u116 116),(R (R Z5859 u120 120) u127 127),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2946,Z6973,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z218 65),(R Z4634 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1153,(R Z5389 u127 127),Z1153,Z1153⟩,⟨Z2145,Z6172,Z2145,Z2145⟩,⟨Z3456,Z7229,Z3456,Z3456⟩⟩,⟨⟨Z436,(R (R Z4804 u78 78) u91 91),Z436,Z436⟩,⟨Z1358,(R (R Z5541 u103 103) u127 127),Z1358,Z1358⟩,⟨(R (R Z2399 u78 78) u126 126),Z6454,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3732,(R Z7663 u46 46),Z3732,Z3732⟩⟩,⟨⟨Z663,(R (R (R Z4899 u78 78) u120 120) u126 126),Z663,Z663⟩,⟨(R u96 Z1635 96),(R (R Z5742 u103 103) u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u53 Z2731 53),Z6768,(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R Z4018 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4470 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5266 u103 103) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1950 u46 46),Z5958,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z3003 57),Z7057,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4708 u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1203 u32 32),(R (R Z5416 u124 124) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2186,Z6242,Z2186,Z2186⟩,⟨Z3540,(R Z7303 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4825 u78 78) u127 127),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1447,(R (R Z5582 u120 120) u126 126),Z1447,Z1447⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6538,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3806⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z5093 u91 91),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u65 Z1689 65),(R Z5766 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2754 53),Z6813,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4541 u103 103) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R Z5299 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u47 Z1986 47),(R Z6014 u46 46),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z3180 u64 64),Z7110,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4754 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2237 u111 111),Z6309,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3591,(R Z7366 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4857 u78 78) u103 103) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1499,(R Z5686 u127 127),Z1499,Z1499⟩,⟨Z2605,Z6630,Z2605,Z2605⟩,Z3861⟩,⟨⟨(R u65 Z840 65),(R Z5163 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R Z5793 u124 124),Z1760,Z1760⟩,⟨(R u53 Z2817 53),Z6858,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4214⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4590,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1116,(R Z5338 u126 126),Z1116,Z1116⟩,⟨(R u57 Z2093 57),(R Z6086 u46 46),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3351,Z7173,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z378 68),(R Z4785 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1325,(R (R Z5501 u91 91) u126 126),Z1325,Z1325⟩,⟨(R Z2292 u124 124),Z6362,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3651,Z7439,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z615 15),(R Z4877 u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1531,(R (R Z5716 u103 103) u127 127),Z1531,Z1531⟩,⟨(R u52 Z2670 52),Z6733,(R u52 Z2670 52),(R u52 Z2670 52)⟩,(R Z3930 u103 103)⟩,⟨⟨Z908,(R (R Z5192 u126 126) u127 127),Z908,Z908⟩,⟨(R u4 Z1822 4),(R Z5824 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2929 57),Z6911,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4378 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z5232 u124 124),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u53 Z1885 53),(R (R Z5864 u120 120) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2950 57),Z7017,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z237,(R Z4678 u120 120),Z237,Z237⟩,⟨Z1163,(R Z5396 u127 127),Z1163,Z1163⟩,⟨(R Z2161 u46 46),Z6193,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3488,(R Z7253 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z462,(R (R (R Z4810 u78 78) u91 91) u124 124),Z462,Z462⟩,⟨Z1367,(R Z5550 u127 127),Z1367,Z1367⟩,⟨(R u47 Z2415 47),Z6474,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3738,(R Z7719 u46 46),Z3738,Z3738⟩⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4903 u78 78) u126 126) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5747 u103 103) u120 120) u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u117 Z2737 117),Z6774,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4498 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5273 u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨(R u57 Z3015 57),(R Z7064 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z291,(R (R Z4718 u120 120) u127 127),Z291,Z291⟩,⟨(R u96 Z1210 96),(R Z5422 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2193,Z6254,Z2193,Z2193⟩,⟨Z3550,Z7334,Z3550,Z3550⟩⟩,⟨⟨(R Z543 u91 91),(R Z4844 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1470,(R (R Z5659 u103 103) u120 120),Z1470,Z1470⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6549,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3827⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z5106,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u65 Z1703 65),(R Z5776 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2758 53),Z6823,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4154⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4552 u103 103) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1082,(R Z5306 u127 127),Z1082,Z1082⟩,⟨Z2034,Z6040,Z2034,Z2034⟩,⟨(R u47 Z3231 47),Z7120,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4760 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1291,(R (R Z5469 u91 91) u120 120),Z1291,Z1291⟩,⟨(R Z2241 u111 111),Z6318,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3596,(R Z7407 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z580 68),(R Z4863 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,(R Z5697 u127 127),Z1507,Z1507⟩,⟨(R Z2609 u116 116),Z6654,(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3874⟩,⟨⟨Z882,(R Z5169 u124 124),Z882,Z882⟩,⟨Z1764,(R Z5803 u120 120),Z1764,Z1764⟩,⟨(R u117 Z2845 117),Z6892,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4234⟩⟩,⟨⟨⟨Z175,Z4600,Z175,Z175⟩,⟨Z1125,(R Z5362 u127 127),Z1125,Z1125⟩,⟨(R u121 Z2112 121),Z6114,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3357,Z7182,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z389 1),(R Z4790 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,(R (R (R Z5506 u91 91) u124 124) u126 126),Z1331,Z1331⟩,⟨(R Z2320 u46 46),(R Z6386 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3691,Z7448,Z3691,Z3691⟩⟩,⟨⟨Z645,(R (R Z4881 u78 78) u126 126),Z645,Z645⟩,⟨Z1564,(R (R Z5721 u103 103) u120 120),Z1564,Z1564⟩,⟨(R u52 Z2680 52),Z6739,(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R Z3978 u78 78)⟩,⟨⟨Z915,Z5202,Z915,Z915⟩,⟨(R u4 Z1831 4),(R Z5828 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2934 121),Z6919,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4310 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24082 ok24082)
