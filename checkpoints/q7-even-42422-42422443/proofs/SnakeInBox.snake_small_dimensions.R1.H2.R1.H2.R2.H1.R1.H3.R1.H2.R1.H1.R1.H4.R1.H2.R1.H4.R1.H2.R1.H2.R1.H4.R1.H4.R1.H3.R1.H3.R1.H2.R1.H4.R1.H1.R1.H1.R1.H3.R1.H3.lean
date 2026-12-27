import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s33533 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 158331889188880) (lf 102266661453878) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819341489) (lf 15235317828) (lf 12819341489) (lf 12819341489)) (node (lf 123709890961617) (lf 101166881374256) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1006739467) (lf 98967589584901) (lf 1006739467) (lf 1006739467)) (node (lf 3288670245) (lf 1144050657277231162) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 104463000387596) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 8560226107782356140102) (lf 909355) (lf 909355))) (node (node (lf 1812111379) (lf 131956697260144) (lf 1812111379) (lf 1812111379)) (node (lf 91277957943850287122169894) (lf 1044959917515800588) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418129) (lf 101165002326036) (lf 62127843418129) (lf 62127843418129)) (lf 2056439)) (node (node (lf 12550660251) (lf 1144037461258649696) (lf 12550660251) (lf 12550660251)) (node (lf 34638441930791) (lf 1022420480244023328) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043081) (lf 7674638256163890004000) (lf 136903762043081) (lf 136903762043081)) (lf 3227925))) (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 15100813457) (lf 15033860192) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 138003475005528) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040516) (lf 103366441533496) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 9887652990688889487364) (lf 102266661453831) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8560118009301034123428) (lf 16644784218) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 84671925010446) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 14899970142) (lf 1663147) (lf 1663147))) (node (node (lf 12147925139) (lf 136351120080942) (lf 12147925139) (lf 12147925139)) (node (lf 8781505959783715651750) (lf 1022405086275698708) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579145) (lf 7969714098252183502870) (lf 132505178579145) (lf 132505178579145)) (lf 16577781975)) (node (node (lf 10403094669) (lf 12081004588) (lf 10403094669) (lf 10403094669)) (node (lf 136901614280857) (lf 1022431475628900388) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610379350219) (lf 990900780410650656) (lf 122610379350219) (lf 122610379350219)) (lf 3244321))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 1315075283132653572) (lf 131956697628784) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8412634141899923931268) (lf 7674485122781442850828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 104466221613116) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9731956875) (lf 963872583899070522) (lf 9731956875) (lf 9731956875)) (node (lf 1417261) (lf 17047683198) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 990896381156114446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523751535)) (node (node (lf 963857191877664902) (lf 131951999451190) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132503030849705) (lf 1022407285433204758) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106488855) (lf 104463671476246) (lf 48934106488855) (lf 48934106488855)) (lf 210015244632126)) (node (node (lf 846764701211852940) (lf 119858310889516) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150619963546) (lf 16845684774) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 103365099356196) (lf 69825498701911) (lf 69825498701911)) (lf 3211569))) (node (node (node (lf 598041) (lf 94568604295212) (lf 598041) (lf 598041)) (node (lf 56628540203047) (lf 136353803845686) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 6493974566855176880140) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 990906279982137406) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288604689) (lf 1867911) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511117) (lf 1022395190134030348) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966939791) (lf 82473304375316) (lf 14966939791) (lf 14966939791)) (lf 62129722499121)) (node (node (lf 14563877015) (lf 1867934) (lf 14563877015) (lf 14563877015)) (node (lf 12550824083) (lf 1022408385213284378) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 990895282449776666) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 87421577519247) (lf 1035923578652377134) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 16845832248) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 990893084231794726) (lf 140202699579551) (lf 140202699579551)) (lf 3277117)))) (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 1297089471455625232) (lf 131953475846198) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819243169) (lf 124809335324742) (lf 12819243169) (lf 12819243169)) (node (lf 8302034753247350751392) (lf 7969876242132420296752) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9597722763) (lf 136350985674796) (lf 9597722763) (lf 9597722763)) (node (lf 7046832169) (lf 126457528238156) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 107761535320076) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 14765572166) (lf 1941731) (lf 1941731))) (node (node (lf 12013707411) (lf 1080990363466727526) (lf 12013707411) (lf 12013707411)) (node (lf 105015240155307) (lf 1022405085873045518) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396716465226405969936) (lf 990899680093700116) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2056419)) (node (node (lf 12550627467) (lf 136354878177382) (lf 12550627467) (lf 12550627467)) (node (lf 1396149973103861798) (lf 1022435873407041568) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 1117015867454570696) (lf 7969822190140798730272) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3162391))) (node (node (node (lf 1597579) (lf 3457383) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 2031796) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 16846094424) (lf 14161584323) (lf 14161584323)) (node (lf 1062975421309026468) (lf 104465953177656) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9887797121270329483268) (lf 126455917895782) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3154468875) (lf 131956428636256) (lf 3154468875) (lf 3154468875)) (node (lf 112713566560397) (lf 990879888481452046) (lf 112713566560397) (lf 112713566560397)) (lf 7584194605)) (node (node (lf 47832447000599) (lf 1474718) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959233624260750) (lf 1022421578950361108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353737) (lf 7305658333195195957270) (lf 132506252353737) (lf 132506252353737)) (lf 136904835801273)) (node (node (lf 14832328845) (lf 1035926881885274156) (lf 14832328845) (lf 14832328845)) (node (lf 1531963) (lf 15235055652) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 118757993938976) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195173))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 12482723894) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 6051198665889813790732) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 990906279847919676) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 96217938911371) (lf 1080966174210916410) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941055082509) (lf 8855446079352376918102) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 107761669537806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523735087)) (node (node (lf 2214797335) (lf 981886983952089146) (lf 2214797335) (lf 2214797335)) (node (lf 11879686313) (lf 1022420479572934678) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 114359276273686) (lf 119311441748167) (lf 119311441748167)) (lf 140203773386943)) (node (node (lf 990895282450497676) (lf 16644407340) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4094124077) (lf 1022431476434206768) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195679) (lf 114360215797796) (lf 123710025195679) (lf 123710025195679)) (lf 3178809))) (node (node (node (lf 1253511) (lf 112160790339660) (lf 1253511) (lf 1253511)) (node (lf 127004935774371) (lf 139654620758070) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047028807) (lf 8191102043237306908684) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803273) (lf 14765506622) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10805715087) (lf 2031623) (lf 10805715087) (lf 10805715087)) (node (lf 6936768500368374268044) (lf 1022405085738827788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845455) (lf 7010483405318030360596) (lf 16040845455) (lf 16040845455)) (lf 13577312605488510795824)) (node (node (lf 12416458905) (lf 981902377114878038) (lf 12416458905) (lf 12416458905)) (node (lf 101716973740181) (lf 1022425977399590938) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 108861986488346) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 122606218076303) (lf 1116994973846683694) (lf 122606218076303) (lf 122606218076303)) (node (lf 69823216672815) (lf 1130522266342981692) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018385) (lf 7674701309857208188966) (lf 53332690018385) (lf 53332690018385)) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 15100813471) (lf 981886985428484154) (lf 15100813471) (lf 15100813471)) (node (lf 12416589985) (lf 16845946950) (lf 12416589985) (lf 12416589985)) (node (lf 1013430876934635680) (lf 108863462883376) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 10403045515) (lf 963865986829303854) (lf 10403045515) (lf 10403045515)) (node (lf 12416524455) (lf 123159664394326) (lf 12416524455) (lf 12416524455)) (node (lf 14698520779) (lf 14765096972) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 999920077514719312) (lf 1958115) (lf 1958115))) (node (node (lf 14161207443) (lf 94568603631660) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221927) (lf 1022425976594284558) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948557) (lf 1044956069761974292) (lf 16174948557) (lf 16174948557)) (lf 1859763)) (node (node (lf 102815008776331) (lf 810743601981407276) (lf 102815008776331) (lf 102815008776331)) (node (lf 171527639580696) (lf 15235022880) (lf 171527639580696) (lf 171527639580696)) (node (lf 9150593986187843141784) (lf 103364830920736) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3293463))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 125358688338006) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 2056412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1612349146718330918) (lf 114361557975096) (lf 1612349146718330918) (lf 1612349146718330918))) (node (node (lf 11611021453) (lf 117656804573238) (lf 11611021453) (lf 11611021453)) (node (lf 12550774955) (lf 16107995248) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 6936723447322287325198) (lf 114912724033677) (lf 114912724033677)) (lf 16175177933)) (node (node (lf 10256777044238889312262) (lf 15302295710) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 62125695672361) (lf 1022435872601735188) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 96767089967126) (lf 14430134467) (lf 14430134467)) (lf 1121531562716496056)) (node (node (lf 14832378005) (lf 11543167020) (lf 14832378005) (lf 14832378005)) (node (lf 1414164371814563866) (lf 1022420480646676518) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956382669815962) (lf 122056528871456) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227943))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 13690830902) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858438) (lf 8559955859918876213260) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 132506789404901) (lf 999920076172542012) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187857) (lf 1035940073541779532) (lf 1187857) (lf 1187857)) (node (lf 90673421238057828838834188) (lf 1026943874973302874) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966988999) (lf 114358739402766) (lf 14966988999) (lf 14966988999)) (lf 16175194287)) (node (node (lf 3825410069) (lf 136351925387322) (lf 3825410069) (lf 3825410069)) (node (lf 132503030833297) (lf 1022435872735952918) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881943) (lf 122055857782806) (lf 122610110881943) (lf 122610110881943)) (lf 1148555359906676926)) (node (node (lf 105014166282395) (lf 12081020974) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548475) (lf 1044959919931719728) (lf 1548475) (lf 1548475)) (node (lf 15101321375) (lf 14765293604) (lf 15101321375) (lf 15101321375)) (lf 3309881))) (node (node (node (lf 1253521) (lf 119857371734106) (lf 1253521) (lf 1253521)) (node (lf 1035920284480454790) (lf 123157785346106) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973352521) (lf 7674638245168773726220) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 990900782826569796) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879456909) (lf 125358956388442) (lf 11879456909) (lf 11879456909)) (node (lf 8707709974640019669132) (lf 1022418279878557708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978771065159822) (lf 7231862348601457147924) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 132507057856689)) (node (node (lf 1269787) (lf 1144031963700510806) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 124809334964250) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 122056126218266) (lf 53332287348809) (lf 53332287348809)) (lf 3326221)) (node (node (lf 122608365592727) (lf 15302246446) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819226783) (lf 1022431477373730878) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457315920) (lf 108862791794726) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 15100813471) (lf 1144016572014116922) (lf 15100813471) (lf 15100813471)) (node (lf 104466222547104) (lf 1044959922079203408) (lf 104466222547104) (lf 104466222547104)) (node (lf 1859747) (lf 999920075367235632) (lf 1859747) (lf 1859747))) (node (node (lf 13624369291) (lf 1080959577141149742) (lf 13624369291) (lf 13624369291)) (node (lf 15637749925) (lf 123159932829786) (lf 15637749925) (lf 15637749925)) (node (lf 1663115) (lf 81373390077966) (lf 1663115) (lf 1663115)) (node (lf 1859787) (lf 999920078051590232) (lf 1859787) (lf 1859787))) (node (node (lf 1220629) (lf 95668115259438) (lf 1220629) (lf 1220629)) (node (lf 96218744414351) (lf 1044959917650018318) (lf 96218744414351) (lf 96218744414351)) (node (lf 16175079633) (lf 84672461881366) (lf 16175079633) (lf 16175079633)) (lf 16712130791)) (node (node (lf 10805797013) (lf 9371729710346070769708) (lf 10805797013) (lf 10805797013)) (node (lf 12416622761) (lf 1022418281489170468) (lf 12416622761) (lf 12416622761)) (node (lf 190221820583962) (lf 7969876233336327274528) (lf 190221820583962) (lf 190221820583962)) (lf 3244315))) (node (node (node (lf 565253) (lf 3457393) (lf 565253) (lf 565253)) (node (lf 8338730055520019054755) (lf 1144034164200161370) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342723) (lf 15571116136) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805189808295) (lf 1044956072177893432) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1171471) (lf 131950455947318) (lf 1171471) (lf 1171471)) (node (lf 11745452171) (lf 16644882534) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 96766553096206) (lf 121509793800333) (lf 121509793800333)) (lf 15906480301)) (node (node (lf 118208171532435) (lf 117658348077110) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526761) (lf 15234924564) (lf 97318524526761) (lf 97318524526761)) (node (lf 981902380672499858) (lf 101165136543766) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056379)) (node (node (lf 12684796045) (lf 8265060173910305767468) (lf 12684796045) (lf 12684796045)) (node (lf 105015911276699) (lf 124809335062566) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160135155916) (lf 96768029491236) (lf 123160135155916) (lf 123160135155916)) (lf 3359023))) (node (node (node (lf 204817) (lf 3473791) (lf 204817) (lf 204817)) (node (lf 8412526040113556504708) (lf 1867830) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036163) (lf 82472767504396) (lf 14430036163) (lf 14430036163)) (node (lf 132506789404841) (lf 7305793463174249873470) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5435957263) (lf 14630838362) (lf 5435957263) (lf 5435957263)) (node (lf 103915460059277) (lf 1144039664308437082) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966988943) (lf 127552879132686) (lf 14966988943) (lf 14966988943)) (lf 2089199)) (node (node (lf 5973155865) (lf 1080976071359070284) (lf 5973155865) (lf 5973155865)) (node (lf 12550840499) (lf 15234940950) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 90170288537626) (lf 122609976631447) (lf 122609976631447)) (lf 3416479)) (node (node (lf 122606352326807) (lf 1144013273076580398) (lf 122606352326807) (lf 122606352326807)) (node (lf 12685058221) (lf 1022431476971077688) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 6936768496512700645414) (lf 17114587355) (lf 17114587355)) (lf 3506491))) (node (node (node (lf 1646745) (lf 16644292743) (lf 1646745) (lf 1646745)) (node (lf 2751782949) (lf 16644522042) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 101164465455116) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 114362363281476) (lf 909421) (lf 909421))) (node (node (lf 14027202705) (lf 136354072682586) (lf 14027202705) (lf 14027202705)) (node (lf 34637904994343) (lf 1022431474018287628) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750395977) (lf 91269397528596) (lf 53331750395977) (lf 53331750395977)) (lf 1085498367919587504)) (node (node (lf 1270064576834265106) (lf 1080983767940464730) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 846777897163571348) (lf 1022407286104293408) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1549291054346862616) (lf 7010510433512864399392) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3260687)) (node (node (lf 8191210140627843104918) (lf 9371954891426951331886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866543) (lf 15235268670) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025212113) (lf 14765309990) (lf 123710025212113) (lf 123710025212113)) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 1297089471455625232) (lf 112162266251318) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819341473) (lf 16845930564) (lf 12819341473) (lf 12819341473)) (node (lf 123709890961569) (lf 103365904662576) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1812045835) (lf 125355869397036) (lf 1812045835) (lf 1812045835)) (node (lf 3825541157) (lf 119860458373196) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 7674728317161321299980) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 114362497499206) (lf 614443) (lf 614443))) (node (node (lf 1812127763) (lf 16644866183) (lf 1812127763) (lf 1812127763)) (node (lf 91277957943850287122169870) (lf 15234859020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192777) (lf 103364025614356) (lf 62128917192777) (lf 62128917192777)) (lf 2023651)) (node (node (lf 14698143899) (lf 126459139309670) (lf 14698143899) (lf 14698143899)) (node (lf 34638441930775) (lf 1022421579755667488) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043033) (lf 990888685782564896) (lf 136903762043033) (lf 136903762043033)) (lf 3277077))) (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 1843361) (lf 1867956) (lf 1843361) (lf 1843361)) (node (lf 5033746499) (lf 1022439175700070488) (lf 5033746499) (lf 5033746499)) (node (lf 1062977070778040484) (lf 7674701319752812838968) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9887797105876965343236) (lf 1474693) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3154485291) (lf 139652607492186) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386380) (lf 6125039686479826386958) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224444023323630321834) (lf 15571058792) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12147957909) (lf 1144009973467955246) (lf 12147957909) (lf 12147957909)) (node (lf 8781442908838841073806) (lf 1022408384810631188) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353741) (lf 990879889018322966) (lf 132506252353741) (lf 132506252353741)) (lf 1144050661371723990)) (node (node (lf 12684845205) (lf 981883686356729900) (lf 12684845205) (lf 12684845205)) (node (lf 16711622825) (lf 124809335046180) (lf 16711622825) (lf 16711622825)) (node (lf 122610379350171) (lf 8560181050895361425440) (lf 122610379350171) (lf 122610379350171)) (lf 3277089))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 99517145063587) (lf 16644866228) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026930679425286276) (lf 78074720927756) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 990899682778054716) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96217938927759) (lf 981886982408585274) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538124898341) (lf 1026940576169934934) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707800064226900869260) (lf 104463134605326) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584210991)) (node (node (lf 963857191810515078) (lf 16644292662) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11879702673) (lf 1022408384944848918) (lf 11879702673) (lf 11879702673)) (node (lf 52232641372183) (lf 107762206408726) (lf 52232641372183) (lf 52232641372183)) (lf 210015244501054)) (node (node (lf 990879889287708812) (lf 123156845821996) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9224218816401005428890) (lf 1022418282294476848) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 104464611000356) (lf 69825364451415) (lf 69825364451415)) (lf 3260721))) (node (node (node (lf 598057) (lf 95668115922990) (lf 598057) (lf 598057)) (node (lf 88858040197222780681601030) (lf 1144037459110920246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 7674566187574735667212) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388457) (lf 114361960628286) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5436088337) (lf 15436144742) (lf 5436088337) (lf 5436088337)) (node (lf 130304007577741) (lf 1022398488668962828) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845511) (lf 84672327663636) (lf 16040845511) (lf 16040845511)) (lf 62129454063665)) (node (node (lf 10805780629) (lf 16107421808) (lf 10805780629) (lf 10805780629)) (node (lf 837768498751226002) (lf 1022413882771505178) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798002144061571270) (lf 103364428267546) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260681)) (node (node (lf 105014032031895) (lf 136351119228974) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148527) (lf 1022424880169648188) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587295) (lf 8560118003799113007142) (lf 17114587295) (lf 17114587295)) (lf 3309885)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 1297089471455625232) (lf 139650057355318) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685090993) (lf 1022439174492110918) (lf 12685090993) (lf 12685090993)) (node (lf 1013431976714764448) (lf 8560172052492199690288) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10403029131) (lf 95666571755566) (lf 10403029131) (lf 10403029131)) (node (lf 7046897705) (lf 131955086458956) (lf 7046897705) (lf 7046897705)) (node (lf 6107537483) (lf 108861046964236) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 122059079008326) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 136354877988966) (lf 14161191059) (lf 14161191059)) (node (lf 97318524510351) (lf 1022408384407977998) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716473473078722576) (lf 107762072190996) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2056403)) (node (node (lf 14698111115) (lf 1144040759793533030) (lf 14698111115) (lf 14698111115)) (node (lf 1396149973036613654) (lf 124809335013408) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1008925627905540248) (lf 990893083829141536) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211543))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 17047126142) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 124809469722718) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 990899682509619256) (lf 1892455) (lf 1892455))) (node (node (lf 11610988683) (lf 131953476034672) (lf 11610988683) (lf 11610988683)) (node (lf 3959775243) (lf 16644833376) (lf 3959775243) (lf 3959775243)) (node (lf 121509793849485) (lf 8191075022739054264334) (lf 121509793849485) (lf 121509793849485)) (lf 893005)) (node (node (lf 10256632912558071889926) (lf 117659825061974) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1450033) (lf 1130507970007253012) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 7674593214670058078230) (lf 132506252353681) (lf 132506252353681)) (lf 136905708339416)) (node (node (lf 14832607387) (lf 1080962878159061036) (lf 14832607387) (lf 14832607387)) (node (lf 34638710399003) (lf 16845668388) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029675162) (lf 999920074293493792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227941))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 1008908577555300406) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664485213765386246) (lf 7231790286609372577804) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1621357445551800360) (lf 114361826410556) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 10671480971) (lf 1144016568994218042) (lf 10671480971) (lf 10671480971)) (node (lf 33538393350157) (lf 1035953272982913110) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027415751) (lf 990900779202691086) (lf 14027415751) (lf 14027415751)) (lf 16175194343)) (node (node (lf 3825410071) (lf 1008908581716361274) (lf 3825410071) (lf 3825410071)) (node (lf 132503030833321) (lf 1130507970141470742) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748119) (lf 118757322850326) (lf 119311441748119) (lf 119311441748119)) (lf 1148555360443678942)) (node (node (lf 990895282853150860) (lf 139649520484396) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 173726931304492) (lf 1022435874480783408) (lf 173726931304492) (lf 173726931304492)) (node (lf 15101321431) (lf 118758262374436) (lf 15101321431) (lf 15101321431)) (lf 3211577))) (node (node (node (lf 1384583) (lf 1294341) (lf 1384583) (lf 1384583)) (node (lf 127005338427555) (lf 112162668904506) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 91268860657676) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803241) (lf 122058542137406) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11879456911) (lf 2031751) (lf 11879456911) (lf 11879456911)) (node (lf 8707709976289488486564) (lf 1022407284762116108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978771065159878) (lf 7969714097152671875092) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 132507192074417)) (node (node (lf 14563942553) (lf 1008923974879150166) (lf 14563942553) (lf 14563942553)) (node (lf 103915996995749) (lf 1022431474957811738) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061472918) (lf 114359544709146) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244301)) (node (node (lf 122608365592731) (lf 112161863598126) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 124809335242812) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018337) (lf 990896382766727206) (lf 53332690018337) (lf 53332690018337)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 10805829785) (lf 1008908583192756282) (lf 10805829785) (lf 10805829785)) (node (lf 855787295642878112) (lf 1022435876628267088) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1876195) (lf 990906279042613296) (lf 1876195) (lf 1876195))) (node (node (lf 11476787339) (lf 981880385338818606) (lf 11476787339) (lf 11476787339)) (node (lf 15637749927) (lf 15302574166) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 122055186694156) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 14765654096) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 11544018988) (lf 12013756563) (lf 12013756563)) (node (lf 105015240155279) (lf 1022431474152505358) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432081) (lf 14765162516) (lf 14027432081) (lf 14027432081)) (lf 1728691)) (node (node (lf 120409073901723) (lf 783720896786710572) (lf 120409073901723) (lf 120409073901723)) (node (lf 1405154423445192728) (lf 16845635616) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1117015867454455960) (lf 990896382364074016) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3326231))) (node (node (node (lf 106501) (lf 3285391) (lf 106501) (lf 106501)) (node (lf 11476983971) (lf 1144031965176905814) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1044959923018727518) (lf 1613893) (lf 1613893)) (node (lf 1612349146650951718) (lf 990910677626060856) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 13758505101) (lf 119855827861558) (lf 13758505101) (lf 13758505101)) (node (lf 11611234443) (lf 2031844) (lf 11611234443) (lf 11611234443)) (node (lf 130306960662733) (lf 91268994875406) (lf 130306960662733) (lf 130306960662733)) (lf 16175177901)) (node (node (lf 87421443301523) (lf 139650057617534) (lf 87421443301523) (lf 87421443301523)) (node (lf 11215841098488869093392) (lf 124809334915092) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 7674674279463350894614) (lf 14430134419) (lf 14430134419)) (lf 136904768684216)) (node (node (lf 12684894349) (lf 1144008871808253996) (lf 12684894349) (lf 12684894349)) (node (lf 103916399648939) (lf 1022425978204897318) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305051) (lf 127554087092256) (lf 15101305051) (lf 15101305051)) (lf 3309863))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 14362001462) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512067) (lf 81373255860236) (lf 13490512067) (lf 13490512067)) (node (lf 136904835916005) (lf 14765490236) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1140973581) (lf 136353133158476) (lf 1140973581) (lf 1140973581)) (node (lf 97318390292645) (lf 8855446081551400173658) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730823) (lf 118756785979406) (lf 16040730823) (lf 16040730823)) (lf 17114718439)) (node (node (lf 5972893717) (lf 1144016570537721914) (lf 5972893717) (lf 5972893717)) (node (lf 16174686377) (lf 124809334931478) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415303) (lf 127553416003606) (lf 135804250415303) (lf 135804250415303)) (lf 9408965512754617893054)) (node (node (lf 122606352326811) (lf 963869287981432878) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399665325) (lf 15235153968) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862815) (lf 122056797306916) (lf 140202833862815) (lf 140202833862815)) (lf 3359035))) (node (node (node (lf 1384593) (lf 126454441230343) (lf 1384593) (lf 1384593)) (node (lf 1035923583082487942) (lf 15302344762) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047094345) (lf 96766418878476) (lf 7047094345) (lf 7047094345)) (node (lf 9150634525732254580904) (lf 8560181070686570725444) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14026940557) (lf 125358956404826) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488437388) (lf 1022420478901846028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978771065127054) (lf 990882087907393556) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 132507057660081)) (node (node (lf 50031738707979) (lf 1008926173902405722) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916265447573) (lf 1022439171539320858) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348761) (lf 127553684439066) (lf 53332287348761) (lf 53332287348761)) (lf 3162383)) (node (node (lf 122608365592719) (lf 131953073193006) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 1022435875420307518) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457250336) (lf 114360350015526) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 1319065) (lf 13691682892) (lf 1319065) (lf 1319065)) (node (lf 104465954111648) (lf 15235416144) (lf 104465954111648) (lf 104465954111648)) (node (lf 130307766132933) (lf 14765391920) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7453250302387237781643) (lf 136351119892526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416589993) (lf 15302606938) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 6124994650483552600078) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 14765719640) (lf 1859755) (lf 1859755))) (node (node (lf 1243006692703223812) (lf 837765198806204462) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015105904783) (lf 15234875406) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101206673) (lf 6125039690877872898070) (lf 15101206673) (lf 15101206673)) (lf 16712130775)) (node (node (lf 10805797005) (lf 98967589666860) (lf 10805797005) (lf 10805797005)) (node (lf 12416622745) (lf 1022420480512458788) (lf 12416622745) (lf 12416622745)) (node (lf 190221619118106) (lf 990899680899006496) (lf 190221619118106) (lf 190221619118106)) (lf 3277083))) (node (node (node (lf 1155205) (lf 3482023) (lf 1155205) (lf 1155205)) (node (lf 10773096719422698307588) (lf 1080987067951743072) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125907840311491) (lf 5903597691702104670220) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 14765457464) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1215980696489771014) (lf 16644104246) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12550758563) (lf 139653412798566) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 101164599672846) (lf 130305886822541) (lf 130305886822541)) (lf 1080994217999302828)) (node (node (lf 711652314142883974) (lf 119857371365430) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702701) (lf 16845537300) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 103364159832086) (lf 1761367) (lf 1761367)) (lf 25502253116)) (node (node (lf 14832279693) (lf 8855355984270085161004) (lf 14832279693) (lf 14832279693)) (node (lf 105015911211163) (lf 1022439172344627238) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 7010591500505180471332) (lf 1826911) (lf 1826911)) (lf 3408175))) (node (node (node (lf 335889) (lf 3506559) (lf 335889) (lf 335889)) (node (lf 8412526040113757855876) (lf 16107044918) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15503777987) (lf 6493947545257412608012) (lf 15503777987) (lf 15503777987)) (node (lf 136904835915977) (lf 107764890763326) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731789) (lf 15033491552) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511141) (lf 9372026973210245202010) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730767) (lf 5903633724897170210836) (lf 16040730767) (lf 16040730767)) (lf 17114718383)) (node (node (lf 10268893333) (lf 14362591318) (lf 10268893333) (lf 10268893333)) (node (lf 12148170915) (lf 16845553686) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 91269800181786) (lf 118211661586583) (lf 118211661586583)) (lf 3514795)) (node (node (lf 105014166282383) (lf 837765192095285294) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548469) (lf 1022435875017654328) (lf 1548469) (lf 1548469)) (node (lf 14967070879) (lf 8560081975002093977638) (lf 14967070879) (lf 14967070879)) (lf 3522875))) (node (node (node (lf 1646761) (lf 139648581017726) (lf 1646761) (lf 1646761)) (node (lf 3288670247) (lf 139650460008506) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 103363488743436) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 118760409858116) (lf 893003) (lf 893003))) (node (node (lf 7674638256168252850316) (lf 1144034161180262490) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 26941189316623) (lf 1022435872064864268) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 96766955749396) (lf 62127843418185) (lf 62127843418185)) (lf 1085498367919390896)) (node (node (lf 1270064576834265098) (lf 1144034162723766362) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 828761849185206420) (lf 1022408385615937568) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709622509769) (lf 91270202834976) (lf 123709622509769) (lf 123709622509769)) (lf 3326223)) (node (node (lf 8191210140627843104910) (lf 1035953270298558510) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551768223) (lf 16845881406) (lf 140200551768223) (lf 140200551768223)) (node (lf 123710025212065) (lf 122056931524646) (lf 123710025212065) (lf 123710025212065)) (lf 3342663))))) (node (node (node (node (node (lf 548869) (lf 3260753) (lf 548869) (lf 548869)) (node (lf 158336117121048) (lf 1474614) (lf 158336117121048) (lf 158336117121048)) (node (lf 12819308721) (lf 1022431477910601798) (lf 12819308721) (lf 12819308721)) (node (lf 123709890896033) (lf 104465416306736) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1812062219) (lf 1035922481355735084) (lf 1812062219) (lf 1812062219)) (node (lf 7046766629) (lf 123158993305676) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 990899679556829196) (lf 14564335817) (lf 14564335817)) (node (lf 1630363545496010794) (lf 8560262136579375169606) (lf 1630363545496010794) (lf 1630363545496010794))) (node (node (lf 10134659219) (lf 139653278638206) (lf 10134659219) (lf 10134659219)) (node (lf 91277957943849737030778894) (lf 16845471756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192721) (lf 990896381558767636) (lf 62128917192721) (lf 62128917192721)) (lf 2023635)) (node (node (lf 12550627475) (lf 16644866206) (lf 12550627475) (lf 12550627475)) (node (lf 31339772698647) (lf 1022425977802244128) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930377) (lf 96767761055776) (lf 136904298930377) (lf 136904298930377)) (lf 3293461))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 15100813465) (lf 15436513382) (lf 15100813465) (lf 15100813465)) (node (lf 13356277955) (lf 1044959922616074328) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 990896383974686776) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81000834017446539126980612) (lf 15302295685) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959791659) (lf 15302656096) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301387) (lf 6493974567954688507918) (lf 121510062301387) (lf 121510062301387)) (node (lf 925805) (lf 127558247841886) (lf 925805) (lf 925805))) (node (node (lf 810731505810817156) (lf 12080889910) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8781505959783715651726) (lf 1022413882368851988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556881) (lf 87970996813846) (lf 123709085556881) (lf 123709085556881)) (lf 136905775456473)) (node (node (lf 14832328853) (lf 1008905284121002028) (lf 14832328853) (lf 14832328853)) (node (lf 16711622809) (lf 1022439172210409508) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066907) (lf 108862389141536) (lf 122610245066907) (lf 122610245066907)) (lf 3326241))) (node (node (node (lf 122887) (lf 3375485) (lf 122887) (lf 122887)) (node (lf 99517413499043) (lf 1080990366486626406) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026932878448541828) (lf 5682263784414951669772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 107764756545596) (lf 1908841) (lf 1908841))) (node (node (lf 10671497359) (lf 125356808904762) (lf 10671497359) (lf 10671497359)) (node (lf 33538124898317) (lf 8855419057754612645974) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132620) (lf 7305793436785970806798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523735143)) (node (node (lf 1253401) (lf 139648580960310) (lf 1253401) (lf 1253401)) (node (lf 16174686383) (lf 1022413882503069718) (lf 16174686383) (lf 16174686383)) (node (lf 1540282755446259734) (lf 990900779739562006) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 1720444884026638398)) (node (node (lf 990895282853200020) (lf 15302230060) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9224227823600260169882) (lf 1022420481317765168) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321435) (lf 107763145932836) (lf 15101321435) (lf 15101321435)) (lf 3309873))) (node (node (node (lf 79791760605869320014184452) (lf 10604306486) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 88859811084653856798556166) (lf 126459138850870) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 87970325725196) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899593) (lf 990910678028714046) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436219409) (lf 16107233392) (lf 5436219409) (lf 5436219409)) (node (lf 130303739076749) (lf 1022399588180606988) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907023) (lf 6493974571253223391252) (lf 14966907023) (lf 14966907023)) (lf 13577312605488510992464)) (node (node (lf 12416393365) (lf 2031774) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447603) (lf 1022420479841370138) (lf 103916265447603) (lf 103916265447603)) (node (lf 8191327264458147414166) (lf 990896381961420826) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293449)) (node (node (lf 122606218076311) (lf 102266258800686) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216705591) (lf 1022431477239513148) (lf 69823216705591) (lf 69823216705591)) (node (lf 9371954918371161194654) (lf 101166210285606) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3178841) (lf 286731) (lf 286731)) (node (lf 10805829785) (lf 12483723322) (lf 10805829785) (lf 10805829785)) (node (lf 12685090977) (lf 1044959921408114758) (lf 12685090977) (lf 12685090977)) (node (lf 1013431976714698912) (lf 107763951239216) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11476770955) (lf 837765197262700590) (lf 11476770955) (lf 11476770955)) (node (lf 11342766245) (lf 16644669516) (lf 11342766245) (lf 11342766245)) (node (lf 1679563) (lf 114358605185036) (lf 1679563) (lf 1679563)) (node (lf 1941707) (lf 127556637229126) (lf 1941707) (lf 1941707))) (node (node (lf 10403111059) (lf 1144046255808168048) (lf 10403111059) (lf 10403111059)) (node (lf 105015240155303) (lf 1022413881966198798) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432137) (lf 108861583835156) (lf 14027432137) (lf 14027432137)) (lf 2056371)) (node (node (lf 14698373275) (lf 1144046257351671920) (lf 14698373275) (lf 14698373275)) (node (lf 1515577) (lf 1022439171941974048) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570648) (lf 101165807632416) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3227927))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 981902378591273046) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 127558584336488) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 107764488110136) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13758472331) (lf 16644472967) (lf 13758472331) (lf 13758472331)) (node (lf 11745468587) (lf 139653010145376) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 87970459942926) (lf 121510062301381) (lf 121510062301381)) (lf 892973)) (node (node (lf 10256777027746147745798) (lf 119858848317530) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 62125695688749) (lf 1022425976996937748) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609772716176) (lf 990883187553255446) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 136905708339384)) (node (node (lf 10805747853) (lf 1144013272942362668) (lf 10805747853) (lf 10805747853)) (node (lf 33539064422427) (lf 1022413883576811558) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029609626) (lf 1044956070567280672) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260709))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 125905692598437) (lf 1080966172666970166) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736542807803314182) (lf 990873291277369356) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960348811304) (lf 990910677894496316) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11745353871) (lf 13691314252) (lf 11745353871) (lf 11745353871)) (node (lf 33538124849165) (lf 1144039664040001622) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966989003) (lf 8560181040999756775438) (lf 14966989003) (lf 14966989003)) (lf 17114734831)) (node (node (lf 5972893719) (lf 125356809109562) (lf 5972893719) (lf 5972893719)) (node (lf 11879686289) (lf 1022425977131155478) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881991) (lf 999920073622405142) (lf 122610110881991) (lf 122610110881991)) (lf 1148555360443678910)) (node (node (lf 88521357615255) (lf 1080989266438127660) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107381) (lf 124809335144496) (lf 12685107381) (lf 12685107381)) (node (lf 123710025162911) (lf 999920074561929252) (lf 123710025162911) (lf 123710025162911)) (lf 3227961))) (node (node (node (lf 1646727) (lf 1294471) (lf 1646727) (lf 1646727)) (node (lf 783718705347707014) (lf 117660227125306) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286981) (lf 7231916387398939181068) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579048063176) (lf 127556100358206) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14026940559) (lf 17046757502) (lf 14026940559) (lf 14026940559)) (node (lf 8707655931444491223180) (lf 1022408384273760268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 999913480043151502) (lf 990879888884105236) (lf 999913480043151502) (lf 999913480043151502)) (lf 132507191877809)) (node (node (lf 14564139161) (lf 125358688157782) (lf 14564139161) (lf 14564139161)) (node (lf 103915996995733) (lf 1022435873004388378) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 118757591285786) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260685)) (node (node (lf 105014031999119) (lf 119858445107246) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325087) (lf 15235252284) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 104464745218086) (lf 53332689952801) (lf 53332689952801)) (lf 3260741)))) (node (node (node (node (lf 548899) (lf 3342681) (lf 548899) (lf 548899)) (node (lf 123705863954585) (lf 125356809289786) (lf 123705863954585) (lf 123705863954585)) (node (lf 104466222612656) (lf 124809335406672) (lf 104466222612656) (lf 104466222612656)) (node (lf 1892579) (lf 114361021104176) (lf 1892579) (lf 1892579))) (node (node (lf 13624270987) (lf 125356003598382) (lf 13624270987) (lf 13624270987)) (node (lf 11879653541) (lf 131955757547606) (lf 11879653541) (lf 11879653541)) (node (lf 1663171) (lf 127552744914956) (lf 1663171) (lf 1663171)) (node (lf 1958091) (lf 122059750096976) (lf 1958091) (lf 1958091))) (node (node (lf 14161240211) (lf 1144008873956327468) (lf 14161240211) (lf 14161240211)) (node (lf 131404458762415) (lf 1022435872199081998) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101206729) (lf 122055723565076) (lf 15101206729) (lf 15101206729)) (lf 1126035161941164210)) (node (node (lf 120409073868939) (lf 6862972516317008347180) (lf 120409073868939) (lf 120409073868939)) (node (lf 1405154423445192728) (lf 1022408385884373028) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1794139) (lf 104464342564896) (lf 1794139) (lf 1794139)) (lf 3162395))) (node (node (node (lf 172037) (lf 3375473) (lf 172037) (lf 172037)) (node (lf 12013854883) (lf 1008926175378800730) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 15235530846) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777063) (lf 118759604551736) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13758734477) (lf 123154362794038) (lf 13758734477) (lf 13758734477)) (node (lf 11745452195) (lf 17047519358) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 6936768483318561112078) (lf 121510062301325) (lf 121510062301325)) (lf 15906676941)) (node (node (lf 118207768879251) (lf 102265185058870) (lf 118207768879251) (lf 118207768879251)) (node (lf 11216124826914795094032) (lf 1022439171136667668) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 7969822184643240591382) (lf 14698569923) (lf 14698569923)) (lf 2089211)) (node (node (lf 14832377997) (lf 9371783753541599313964) (lf 14832377997) (lf 14832377997)) (node (lf 103916399648923) (lf 1022431475763118118) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853197) (lf 8560036937906308562980) (lf 14832853197) (lf 14832853197)) (lf 3326247))) (node (node (node (lf 139271) (lf 3408255) (lf 139271) (lf 139271)) (node (lf 8412490009117514285188) (lf 14630469686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430052551) (lf 990874390789013516) (lf 14430052551) (lf 14430052551)) (node (lf 128108608659657) (lf 122058407919676) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214731791) (lf 1144026464598868044) (lf 2214731791) (lf 2214731791)) (node (lf 97318390292621) (lf 1035953273251348570) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027382927) (lf 14765113358) (lf 14027382927) (lf 14027382927)) (lf 1958119)) (node (node (lf 3825475609) (lf 13691502668) (lf 3825475609) (lf 3825475609)) (node (lf 16174686353) (lf 1022439171270885398) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 6493974574551758274586) (lf 119311441649815) (lf 119311441649815)) (lf 3195139)) (node (node (lf 88521357582479) (lf 125356406587438) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685107381) (lf 16845766704) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 127554355527716) (lf 14967070935) (lf 14967070935)) (lf 3391803))) (node (node (node (lf 1646737) (lf 126454441500774) (lf 1646737) (lf 1646737)) (node (lf 1035923583015338118) (lf 126456320278586) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159881) (lf 990893082486964236) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579047833768) (lf 108864805060676) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11879587985) (lf 1035947770123173978) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 1022421578413490188) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 8560027921910960783380) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 132506789224625)) (node (node (lf 1270046982567772170) (lf 125358956593242) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 101716973625493) (lf 15234973722) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438467608) (lf 90170691190816) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211535)) (node (node (lf 7010483411371519295630) (lf 16644423726) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325151) (lf 1130522266477199422) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401054597152) (lf 118758396592166) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227975)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 14362771542) (lf 15100813465) (lf 15100813465)) (node (lf 103366442483872) (lf 16846028880) (lf 103366442483872) (lf 103366442483872)) (node (lf 130307766132901) (lf 122057602613296) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155085) (lf 1144009971924451374) (lf 1155085) (lf 1155085)) (node (lf 15637815465) (lf 126458467762266) (lf 15637815465) (lf 15637815465)) (node (lf 14698504331) (lf 82472901722126) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 122060286967896) (lf 2056395) (lf 2056395))) (node (node (lf 1243006692703223812) (lf 11678236718) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015105872015) (lf 16845488142) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948497) (lf 6789122477532624715798) (lf 16174948497) (lf 16174948497)) (lf 17114783975)) (node (node (lf 12684894363) (lf 837768498280611884) (lf 12684894363) (lf 12684894363)) (node (lf 16711622837) (lf 1022421580024102948) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224209946) (lf 8560172043696106668064) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178785))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 1315073083908046852) (lf 1144037462735044704) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 125907840344261) (lf 6493893502061884063756) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 122058139484216) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961448974183116652550) (lf 918836587625283642) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550758539) (lf 16644964464) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 990895281644470286) (lf 130306960629901) (lf 130306960629901)) (lf 1957999)) (node (node (lf 7895918115861830975622) (lf 123155906297910) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 1022401787874983958) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775721031) (lf 7674701301061115166742) (lf 52232775721031) (lf 52232775721031)) (lf 2089087)) (node (node (lf 14832607381) (lf 1117004869317263404) (lf 14832607381) (lf 14832607381)) (node (lf 9224227824150620029098) (lf 1044959919260631078) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034775) (lf 990893084097576996) (lf 53332690034775) (lf 53332690034775)) (lf 3440943))) (node (node (node (lf 598033) (lf 3539327) (lf 598033) (lf 598033)) (node (lf 1368103) (lf 2031670) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 84671790792716) (lf 15503909063) (lf 15503909063)) (node (lf 136904835915945) (lf 990900782423916606) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288473613) (lf 1867781) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 1144039664711090272) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966939847) (lf 6789077440436839301140) (lf 14966939847) (lf 14966939847)) (lf 1958063)) (node (node (lf 10805780631) (lf 14631026778) (lf 10805780631) (lf 10805780631)) (node (lf 12148170899) (lf 1022405086678351898) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 96767358402586) (lf 122609976533143) (lf 122609976533143)) (lf 3178761)) (node (node (lf 122606352326799) (lf 11677384750) (lf 122606352326799) (lf 122606352326799)) (node (lf 1548461) (lf 124809335210040) (lf 1548461) (lf 1548461)) (node (lf 17114587351) (lf 96768163708966) (lf 17114587351) (lf 17114587351)) (lf 3195197))) (node (node (node (lf 7379454317793767374980) (lf 139648580960263) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3825541159) (lf 9371954898024021098554) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 990896381021896716) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 14765555780) (lf 892971) (lf 892971))) (node (node (lf 1204243) (lf 1144037459715145824) (lf 1204243) (lf 1204243)) (node (lf 34637904994319) (lf 124809334849548) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 7969822183543728963604) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367650955440)) (node (node (lf 10671579283) (lf 125359359246432) (lf 10671579283) (lf 10671579283)) (node (lf 846776247694688404) (lf 1022413883174158368) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 136904298930391) (lf 7231916398394055458848) (lf 136904298930391) (lf 136904298930391)) (lf 3178773)) (node (node (lf 8191210140627843072142) (lf 8855473078959908634670) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1144019321196232862) (lf 1022431477776384068) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025179345) (lf 127554489745446) (lf 123710025179345) (lf 123710025179345)) (lf 3375437))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 158336117121040) (lf 126455917625398) (lf 158336117121040) (lf 158336117121040)) (node (lf 12819308705) (lf 1022435875957178438) (lf 12819308705) (lf 12819308705)) (node (lf 123709622460577) (lf 7305793455477668479024) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5033287691) (lf 1080958477629521964) (lf 5033287691) (lf 5033287691)) (node (lf 3825606697) (lf 15302492236) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 8560172032700990390284) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 118760544075846) (lf 1958125) (lf 1958125))) (node (node (lf 10403094675) (lf 139653278654590) (lf 10403094675) (lf 10403094675)) (node (lf 97318524510375) (lf 1022399588314824718) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396644407632368042000) (lf 104463537258516) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2023603)) (node (node (lf 14698111123) (lf 139653278843006) (lf 14698111123) (lf 14698111123)) (node (lf 34638307581975) (lf 1022431475360464928) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930329) (lf 7010591498306157215776) (lf 136904298930329) (lf 136904298930329)) (lf 3326229))) (node (node (node (lf 1335435) (lf 3424615) (lf 1335435) (lf 1335435)) (node (lf 15100813457) (lf 16107602032) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 15235481688) (lf 13624713411) (lf 13624713411)) (node (lf 1044961022799544484) (lf 8560145035292481929272) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9887797121270128132100) (lf 15302295687) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959808043) (lf 126458870415456) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 7674566188674247294990) (lf 114912724082829) (lf 114912724082829)) (lf 7584194637)) (node (node (lf 1237015) (lf 102266662273082) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715618958) (lf 1022420479438716948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 90170020102166) (lf 132505178579089) (lf 132505178579089)) (lf 136905775325369)) (node (node (lf 12684845197) (lf 125356406571052) (lf 12684845197) (lf 12684845197)) (node (lf 1116994424494424216) (lf 1044959919126413348) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610245001371) (lf 114359947362336) (lf 122610245001371) (lf 122610245001371)) (lf 3178789))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 1144046258828066928) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878649892996) (lf 5903624713299868942348) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243913) (lf 108864268189756) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11745239183) (lf 125356808921146) (lf 11745239183) (lf 11745239183)) (node (lf 33538393350181) (lf 1026943874704867414) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 8560172033800502018062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449927727)) (node (node (lf 1677910037) (lf 12483543098) (lf 1677910037) (lf 1677910037)) (node (lf 132503030849681) (lf 1022418280549646358) (lf 132503030849681) (lf 132503030849681)) (node (lf 122610110882003) (lf 108861718052886) (lf 122610110882003) (lf 122610110882003)) (lf 1720444884026638398)) (node (node (lf 990895282853200012) (lf 131952938975276) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1548349) (lf 1022425978875985968) (lf 1548349) (lf 1548349)) (node (lf 140202833862875) (lf 108862657576996) (lf 140202833862875) (lf 140202833862875)) (lf 3424567))) (node (node (node (lf 1187975) (lf 102265185689658) (lf 1187975) (lf 1187975)) (node (lf 96218610196643) (lf 136354877718582) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286983) (lf 90169349013516) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899561) (lf 118760007204926) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731956877) (lf 2031749) (lf 9731956877) (lf 9731956877)) (node (lf 130304812884109) (lf 1022401787203895308) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040648847) (lf 6789122476433113088020) (lf 16040648847) (lf 16040648847)) (lf 13577312605488510992432)) (node (node (lf 14563877013) (lf 17046945918) (lf 14563877013) (lf 14563877013)) (node (lf 101716973740197) (lf 1022421579353014298) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 104463939911706) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326217)) (node (node (lf 105014032031887) (lf 8264979110216524578862) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705583) (lf 1022435875286089788) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 103365233573926) (lf 1843297) (lf 1843297)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3211609) (lf 548875) (lf 548875)) (node (lf 1319071) (lf 963872586918969402) (lf 1319071) (lf 1319071)) (node (lf 12685025441) (lf 15235334214) (lf 12685025441) (lf 12685025441)) (node (lf 1013431976446263456) (lf 8560181059691454447664) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 13624254603) (lf 918829990555516974) (lf 13624254603) (lf 13624254603)) (node (lf 11879653543) (lf 139651667968076) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 118756651761676) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 118761215164496) (lf 1941675) (lf 1941675))) (node (node (lf 12013723795) (lf 98967590518828) (lf 12013723795) (lf 12013723795)) (node (lf 97318524477583) (lf 1022418280012775438) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206733) (lf 114359142055956) (lf 15101206733) (lf 15101206733)) (lf 1859795)) (node (node (lf 102815008776339) (lf 139654621020286) (lf 102815008776339) (lf 102815008776339)) (node (lf 1405154423445192728) (lf 1044959918857977888) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1117012018962432152) (lf 990895282852429856) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3277079))) (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 1008923976355545174) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1859804) (lf 14161633475) (lf 14161633475)) (node (lf 1612349146718330950) (lf 108863999754296) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 112711552835723) (lf 112159246352438) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234467) (lf 15436906598) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323589) (lf 90169483231246) (lf 130306155323589) (lf 130306155323589)) (lf 16175177957)) (node (node (lf 84023517546404981246148614) (lf 123157383200864) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 62125695688745) (lf 1022431474555158548) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 91269531746326) (lf 14698602707) (lf 14698602707)) (lf 136905708208312)) (node (node (lf 12684894357) (lf 837764092583657516) (lf 12684894357) (lf 12684894357)) (node (lf 1414164371881812010) (lf 1022418281623388198) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 9224362949183415074970) (lf 14765260832) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309861))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 136351924568118) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 8191020978444014092300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621357445551554600) (lf 118759872987196) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 6420178585566483398790) (lf 125358016864332) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 59927477723173) (lf 9372026971011221946454) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027415695) (lf 108861181181966) (lf 14027415695) (lf 14027415695)) (lf 1974511)) (node (node (lf 2214797333) (lf 1080966175754420282) (lf 2214797333) (lf 2214797333)) (node (lf 16174686381) (lf 1022431474689376278) (lf 16174686381) (lf 16174686381)) (node (lf 135804653084887) (lf 14765178902) (lf 135804653084887) (lf 135804653084887)) (lf 1148555360443547838)) (node (node (lf 88521357615247) (lf 837768498414829614) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107373) (lf 1022439173015715888) (lf 12685107373) (lf 12685107373)) (node (lf 17114603743) (lf 1044956070835716132) (lf 17114603743) (lf 17114603743)) (lf 3277113))) (node (node (node (lf 1253509) (lf 117658348478550) (lf 1253509) (lf 1253509)) (node (lf 8486285992611741450374) (lf 119859250413626) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 7305703363693911605260) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579048063144) (lf 7674737355146901635140) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10805715085) (lf 981902375571374166) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486540) (lf 1022413881831981068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071971074081079438) (lf 87970862596116) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 132507057856721)) (node (node (lf 7969822190145161576596) (lf 1080981568917209174) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 99517816152213) (lf 1130522264061280282) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 14765211674) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 122606218043535) (lf 123156980039726) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 16845865020) (lf 17114325179) (lf 17114325179)) (node (lf 53332287299617) (lf 107763280150566) (lf 53332287299617) (lf 53332287299617)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954577) (lf 1080966177230815290) (lf 123705863954577) (lf 123705863954577)) (node (lf 104466222612640) (lf 1022439175163199568) (lf 104466222612640) (lf 104466222612640)) (node (lf 1859779) (lf 118759067680816) (lf 1859779) (lf 1859779))) (node (node (lf 11476885643) (lf 125356003614766) (lf 11476885643) (lf 11476885643)) (node (lf 12416524453) (lf 16644751446) (lf 12416524453) (lf 12416524453)) (node (lf 1794251) (lf 8559955861018387841038) (lf 1794251) (lf 1794251)) (node (lf 1958059) (lf 127557308317776) (lf 1958059) (lf 1958059))) (node (node (lf 7748434236364146507923) (lf 98967724736558) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403519221903) (lf 124809334865934) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948553) (lf 127553281785876) (lf 16174948553) (lf 16174948553)) (lf 17114800375)) (node (node (lf 8043618172539877081226) (lf 1116988376642601004) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 171527639466008) (lf 1022413883442593828) (lf 171527639466008) (lf 171527639466008)) (node (lf 190221820584010) (lf 7305793446681575456800) (lf 190221820584010) (lf 190221820584010)) (lf 3195163))) (node (node (node (lf 303109) (lf 3408241) (lf 303109) (lf 303109)) (node (lf 12013887651) (lf 1080983769416859738) (lf 12013887651) (lf 12013887651)) (node (lf 1459205866317692932) (lf 16846143582) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 128108608413863) (lf 999920075904106552) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 126452897726518) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550791339) (lf 131956831289446) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 990888684574605326) (lf 130306155323533) (lf 130306155323533)) (lf 15906676909)) (node (node (lf 118208171548823) (lf 1294390) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124826914660876304) (lf 1044959918052671508) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 990893083158052886) (lf 14698569875) (lf 14698569875)) (lf 2056411)) (node (node (lf 14832607393) (lf 112161729380396) (lf 14832607393) (lf 14832607393)) (node (lf 105015911276715) (lf 1022435873809694758) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305037) (lf 91270471270436) (lf 15101305037) (lf 15101305037)) (lf 3522861))) (node (node (node (lf 598023) (lf 3441023) (lf 598023) (lf 598023)) (node (lf 8412526037914533249156) (lf 15033172022) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503794375) (lf 8191029985643268849676) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803303) (lf 127555966140476) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288473615) (lf 14362402902) (lf 3288473615) (lf 3288473615)) (node (lf 95119232770189) (lf 1080989269525135450) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845521) (lf 122055320911886) (lf 16040845521) (lf 16040845521)) (lf 16040911023)) (node (node (lf 5972959257) (lf 1008918477321011276) (lf 5972959257) (lf 5972959257)) (node (lf 8855234388183685070992) (lf 1044959918186889238) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415255) (lf 87971265249306) (lf 135804250415255) (lf 135804250415255)) (lf 3326211)) (node (node (lf 105014166282391) (lf 1080962878293278766) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685107373) (lf 1022421581366280248) (lf 12685107373) (lf 12685107373)) (node (lf 122610245099679) (lf 6789194543922755797030) (lf 122610245099679) (lf 122610245099679)) (lf 3473723))) (node (node (node (lf 1384601) (lf 131951999639664) (lf 1384601) (lf 1384601)) (node (lf 1384489) (lf 131953878499386) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 8191183108030599725068) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052578913616040) (lf 8560226106682844512324) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14027071633) (lf 1080983766396960858) (lf 14027071633) (lf 14027071633)) (node (lf 26941189349391) (lf 1022425976460066828) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 90169885884436) (lf 1712209) (lf 1712209)) (lf 1085498367919587536)) (node (node (lf 1270064574753816586) (lf 1035947771666677850) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 846777897163571364) (lf 16845586458) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1549287205854838808) (lf 6789149504627947126816) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3244303)) (node (node (lf 8191075032088930599054) (lf 139649654702126) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911243935) (lf 138003474792510) (lf 105015911243935) (lf 105015911243935)) (node (lf 123710025212121) (lf 999920074696146982) (lf 123710025212121) (lf 123710025212121)) (lf 3260743)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 1319057) (lf 14631207002) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 124809335472216) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 127555160834096) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42334217707533) (lf 102266661453829) (lf 42334217707533) (lf 42334217707533)) (node (lf 15637881001) (lf 131956025983066) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 6493947546356924235790) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 127557845188696) (lf 2056363) (lf 2056363))) (node (node (lf 151734215417860) (lf 1080959578684653614) (lf 151734215417860) (lf 151734215417860)) (node (lf 7010555477762724118670) (lf 1022399588717477908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556937) (lf 7010483406417541988374) (lf 123709085556937) (lf 123709085556937)) (lf 17114783959)) (node (node (lf 14832378011) (lf 918833291573428268) (lf 14832378011) (lf 14832378011)) (node (lf 136901614280873) (lf 1022425978070679588) (lf 136901614280873) (lf 136901614280873)) (node (lf 122610379350227) (lf 107762877497376) (lf 122610379350227) (lf 122610379350227)) (lf 3211553))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (node (lf 1315075282931302404) (lf 126459139489894) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 918844288368394372) (lf 7010402336126691033100) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8781695141208057757862) (lf 127555697705016) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1215997189231337478) (lf 12483354682) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 6862972516324592599178) (lf 139654083887216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 103363622961166) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584211047)) (node (node (lf 963853893275631750) (lf 15302115382) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11879702697) (lf 1022405086409916438) (lf 11879702697) (lf 11879702697)) (node (lf 52232775720983) (lf 990896381692985366) (lf 52232775720983) (lf 52232775720983)) (lf 210015244632158)) (node (node (lf 14832607373) (lf 117659287601196) (lf 14832607373) (lf 14832607373)) (node (lf 9224227824150620029082) (lf 15235072038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701915) (lf 101166076067876) (lf 69825498701915) (lf 69825498701915)) (lf 3457327))) (node (node (node (lf 335897) (lf 9060139013) (lf 335897) (lf 335897)) (node (lf 30239724216359) (lf 17046683702) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 6051252709085342334988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 108864402407486) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5435957261) (lf 1867783) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577765) (lf 136354878750822) (lf 130304007577765) (lf 130304007577765)) (node (lf 13624729743) (lf 990874391325884436) (lf 13624729743) (lf 13624729743)) (lf 1974385)) (node (node (lf 12416393367) (lf 15033679968) (lf 12416393367) (lf 12416393367)) (node (lf 12550824099) (lf 1022407285701640218) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 101165404979226) (lf 135804653068439) (lf 135804653068439)) (lf 3211529)) (node (node (lf 122608365609119) (lf 1008901980485500974) (lf 122608365609119) (lf 122608365609119)) (node (lf 12685058221) (lf 15235219512) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 7674674288259443916838) (lf 14967038111) (lf 14967038111)) (lf 3244349))) (node (node (node (lf 1138699) (lf 139648581034110) (lf 1138699) (lf 1138699)) (node (lf 7046766631) (lf 1035953271103864890) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 8560145011103226118156) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 127556503011396) (lf 909387) (lf 909387))) (node (node (lf 1543675923) (lf 126459139104870) (lf 1543675923) (lf 1543675923)) (node (lf 34637770711055) (lf 1022439170599796748) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395921) (lf 990893083023835156) (lf 53331750395921) (lf 53331750395921)) (lf 1085497268139327664)) (node (node (lf 10671579275) (lf 1080987066475348064) (lf 10671579275) (lf 10671579275)) (node (lf 846777897163456660) (lf 1022418281220735008) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 123709622509721) (lf 7305703374689027883040) (lf 123709622509721) (lf 123709622509721)) (lf 3195157)) (node (node (lf 1318945) (lf 1144050656471924782) (lf 1318945) (lf 1318945)) (node (lf 12819341497) (lf 1044959921273897028) (lf 12819341497) (lf 12819341497)) (node (lf 123710025179297) (lf 8560118009296671146032) (lf 123710025179297) (lf 123710025179297)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p33533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e74561c8410ee528561018811134f20f43d048cf90861da2441c16b00df03d403e401b919e1c24380869300de006c32f86f90dee18843968623053603e4020807d00420a6c1ce834f04a5006e46786931106006c14d866b0df1233e38086930cd21bdc463c4850e55006e441806f00361a7c39c8bef073a233c50a48c581ee01f2441c06f00361c04396866b0cd2220a44bc1ff0839220e5f788830d261ce446388c5112e269c03e48838e1a1a7c467888306f1269e37d80f70839220e1e4803d134e220c03e8fab043e10724d3c69f069e10740d682ee919f229c45283c900fa3eac4d380b105dd01be00d870d0e021ce4037865f17de0e94397816b02ce0de450a841d07920d3c4d3406f8e021cac0b6872c8037006c5c981b71861006e380801b0e5e3ec4349806f15861bec46787010e5a19a4335869d0d260d5403e8eff009a13ba601c76910861e2a561c7371862180428885b8920f16fc561406f8e02006c39686690e5e3ec439b86df00de161c0b38b3b006a241c28885b91861241e60e80e31862307439b869d0b7206ac24f81bf16ee2c1426180830886028c21287691822210c23288010a11241628e86fa91e323cc478807c912f231c4628faa912b1ea43af401b9f66195c334829f1f621a7c34983ff08160e945fd86fb17aa147400d889717820c8417c8894912f1cd41d289050e723b8c48388c707ce225a3b1c763023a20cc3c1463580ca18d4409435186a201f2467cc1d0d3a010401d84c318062c1425088ce9f671a4c20586f8920f1a7c3498f0700fa013419447ab907a1eaa482c905120e01f27d8c7010d26197c37c840b0e593ebe076807c9f5b05b403e4fab86aa0d4c03e4fa99f2616bc35185370a6a0acc7d3c2af00613b360c08ecc9f4b06740d58d929f470d841af8f4c9eaf1cd436d8f569f431cd438e86d30e993e7e1f287429efb3df43a64809907e20227cec16d05363e6e07c807c8fb71f9c3ed4829907620a2756c5d31d593e661f283ae909321244104f9787a23dda7cac6c50e7d3e4e34c870f0b5d3e4624b86a29f1f14442774f8d891a12fa7c5c48300f93aa639c8ea707863aa41af83611ea11e5642087949f131e8c7c3c63500c93a9e39c86a105760af47534f858f421f3641e87cc9f071a9437447d1903a1f427c0c6b10ded3dfe3608f729efb1c1c1de48318da21bea342c8310d093dee38f874a9e9f1ce4389835f06c23d3c2d847598eb2211a7bcc48b1e7d3dde39c82b707d60f027bac0cd09e13dce40c873e9edf1ae47b74f7185620f5c7b7c0b505dd205e42988169edb1ce415e819507853dae36786f690471b343a8481990aa1d6440c85988eb71d6c4114f69821a050a7b3c6c10e7d16363568f590e7d16262c480790b1915ae41a86e88acb15ac38285649ecb1b241f487409ec71b3c3514f61893212540184f5f8d8a1d027aec6150daa117439086429eb712347874f5990a21cea7abc3f90e993d56149828d0c4520be30a861904dd1eee3428301105e21243dd481b8eb6206a7a9c84910313d4624e8f4f893600c27a6c493091e00c2769ced310313d2e41388569e93185c30c80309e8f14bc2eb85b09e8b211c42488369b770a2c1428dba9e873aac41a4f418d523ce437387b910a620d2787c6b91e1d3cfe42a87591032165a79ec6c10e813cbe30986b71e1d21467978850904f20fc4134f3b854e0c0279cc2a3065a0c02757ceaf0d093cde3a38f2d9e5a0c0279ac0b505e13cce15383b09e63083c0fa4f2f90a621123dfc83b0f7d0c1615383e7060a1d1c796c7bf10762162795c26d0dae09c2794c10502493c9e1ca80650f9e18d641987628623014431a831104dd3c96020808f095202da791c051051e0c34136411b829e040408d82051e431dfc78fc8430f3d05ee29785aa82f305ec00581789e3b036c1004f1b8216042438a4f1986b20ef278bc7070e26158a2a7c5470a9e1c5278ac1150b4a14e2789c03d02ca01f2780c63708fa3c026d1c22d04a9367635a86b10ce1365e6cb8da308c636726cbc46908de365a788c4dd1e22117c2688425097d3c4623b8479097d3c3e39c82b10d453c3636a8f0b891a1a8a784c03b05ca12dc05b4f0180a23c02783c051052201f2782c287071d3c0e0068001050608ea780c271005e117a77fc05308fa01f277ecdb30dc6369a77dc4051b093be630a87350e3a1c5277bc199033a0df277ac1ad03660df2779c407082238123d4c8430f513bbe1468eee9de3101c6f64eef80a208b41384eed861a3baa00dc051052209c400d807c9dd701441478272800f003c003800100ca112c3ae87f190821fc2774c7350e2e3b92773c51f00f93b9636d83f30e993b8e1d183a500f93b86243807c9dbf0fb47674edd80e2162a76dc6dd09e91f4e42987d29db30ec476bceb30e813b5675d85f09da71d6442a466f8cde16c2768c45900613b3e39c8ecd85620f3c1e04ecb8e6e16d40c185db092e16b2764c6130c413b1e3c6883d0eed3b1639b84910b5d3b0e06681fa9d831cfc33f85969d7f0e741bc4ebd89021caa75dceab103d3ae621d80309d6f1cdc29785d5092e16a275ac7370a5e175424b85b09d6721543eac8490fa93ac63b988410ffd3abe424882e9d5b1cd41fa87509d57214c4284ea98b5e1c4c1e14ea78b5e19be29a8537006119b6336807b0cdd) (ReplayFast.packedGroup 6 0x18ec32086870dae41d67aa907504d941e61188252a0ef06341e88ea8a0eb08b431150738da61c7423d84890c7541c62c2865b0e551e5e3f98797086941be149826ca0db088c307506b886a1f94032506988f611f439550679b5236942a08d248c43199431050658446184221ec6b5087a3b22831cf53206d418604880cea0bf043482ec15f0275416e28d860ea0b305b42c95057844e3b8a82ac29f0ce1414e15883c2a0a30f541e1504f864a0c9c15a8270a09b09fc3b047c5856e0ef219ac75f0f8a0cd2825c25106ed41262db8610a08f16d425f50458052033a821c12f0f121d5a820c50f091a13aa81fc343067e01f281ec3f320771b6c3a850398e3e3b9281bc48b0b2d40d636c85cf0e9540ce38f85dd1e2940c614a825a9fbf0a743384fb7869a0d2403e4fb3821a04ea7d4c75f0f8a0cda7bec5650ac614cc09d4f41853a19d279cc7171e2913b634a84ec9e6b37d43168e869e67109422f4f158db21d2a788c0331fbd3bee39b8fa8812b013404a4ed9803a3eca421c32d1e8119be39b866e8c43184c310483d8e6a3df2182c6c9060920ee0298f1090730f9476c4833808e3eda416c6c31e7120ae35c8f34904b0f8c799481d8a8e3c5240ac4071df508fe01b823e847b00dc11e423b806e08ea21ac039086910de01c8436814b00cc05240a78066029a050c0330141028e01980a2815300cc054412f808e04ba096c047025904c602381308257011c09540bd808a02f205dc045017502fe02280be84cb012413242638092098a08fc035023d090601b8240823b00d408e444d80961132227c04b089d112e025844a88a3012c22847ed90661fb23d6c8330f591db6419876c8f8720cc3e1477990661de2402c83310091fde41987f68feb20f441547eb907a1faa3d8c83d0f611e3641e878c8f0320f43c047e7907a1fd23dbc7e70f6d202e412880a8d0b20ec34247ef907620e23f2c7e50fdd201e3f288148ff71f9440347e98fca1fea3f1c81d10591f7640e87e28f8b20743e247b3903a1eca3d7c81d0f5d1d5642187548f2f210c3f4476790861f723b2c8430f2d01963b380648ebf1d94032475d8ebe01923abc75d00c9005e3ab80168eab1d5400b500d8c2e40327dac04f1f69400639a90009fbb1cd47ee50098a2240227f3c6b11fcd3dc635c8f709d9b1ce476648238e6a208a7bdc7351ef50c4614783109e5701447954f558c263d52794c03d1e513da60278f689e8f1cdc7a3417b8e6e05ea78cc7391e31368e1468da29e030a4c7804f0981e63c22772c7351dc909b6028826c84df0144137427180a209c213ac05104e9117e029845e8e9f1cd43a7474d8e6a1d323a8c7350ea11d2e39a874a8ea71cd43a9427380a209ca12ac03f04a916b639b85ac8b571cdc2d543c58e720f122d8c7370b6116a639b85a88b5f1cdc2d742398c3208e2218c6170861190e30a8642827b013c09e413f809e04fa0a1c04f028505060278140819f013406740b7807602da092c03d024904ee027813a8c47184c31146278c26189a320c6150c8118fe30a863e8c7b185431e463b8c2a18ea129c03f04a5096e01f825a84af00fc12b4259807e0962220c041088110fe020843e888b010422244438082110a223c041088d0ef639c83bc877f1ce41df43c18e720f021e1c7390785189630986248c53184c3145003807e400a7e9c6af1fa53fa63598fe89f271cdc7c9482f80a220ba817c2cb058e319a04ac0cf01260254351502d9bfa1b8c6f9502b88be185c2168714a0471c5408b9022a0531a6c15e82bb0e2a409e2988533006140966c88e4b0bde393a811c69b20453f060a980391f81408e34c809b1e9140860e581c5011602da80fc6c50c614076381872aa03701340288322a033197c395501780a6159280accc305f637b27f8cff11cfd188675e8620a0271c6c3974fb3805212647d950119f8e1842807c4990196026a806c47b090210c27e3c5851f8d402e0b0815f0e5d4026367848d09e1401e2c18564a00701ac01082569fcf1b3c28886fa920b1b3c48248a58d9e19a428b86f6909300f401f8fe71149211e36390028beb17d44248846a00b086420d500384c218c2452c0411fa622927ecc6151fb1400638b8fdc9eaf1c5c7ab4fff8d9e14642794fd98cae1c647ec4ffd86560c027fdc6cf0a321bea7fcc6571fef1b2c37c45998b8616627fac5c30e7d3fce2a487149fe337bc3168e749fdf0d8c38a4fed854e0f8c1d74feb807a00fc7f34fe9807600fc19e82ad05d93f9e1ce83db06fd3f9634b86fa9fc71efc3eb48538b96183a3dcc8530f713f8613c8bbc9f773eec0324fdf80ca3eec0544fdd8d9a1d327edc6cf0a321bda7ecc6cb0c793f5e38d857d0e553f5636883450df13f4e309865f0c413f465ea8bab05922c127e7c5bf0b1921062e8860e8ee70114420877301753f363d182088c5f1b143174761907a1d8403247a5900e080c3f287a4912b019444a823a9f97057c03e4fc98a9a15540fe406f910601bc397480d901a1e2642087889f8f161c03e406f82d201ba7e2cb5b070a2f023b1c76300c93f0e10189a7934e1e327e0cfbd023a3efe407877f90861dfa7dec46d0af13eee467875e9f731e841054fb781fe04b27dac16102753c7e10087699e3e1da27d9c45f09e93ec6295807c907f215c3e3c83f0f8d204641e88109823)) (q (ReplayFast.packedGroup 6 0x155409f48e982c2155446fc47b0b1d18e621284428ab70124659804b199e2c7458d855b02c2155423d813f005a464431c845e8ab70124659855b05220a4c39988e88ab72c6c58e804b199e0124659855b195a057446f813f0056464431c827091bf05740258ccf163a2c6c2b09191041e04ea2adc1ff009232cc0258ccf163a2c6c46f855b0ac21c548c8823523ea09c413a8077051e0a4409d83f1083547d6025845d199d47be10491270f3d237e0248cb30096333c46f91ef11d13ee63e68fb891bf0124659804b199e3ccc7778f010c4e237a8f9c29104e147c6082815b027d47be31b86390e553ca60ad8f28a3db08b41294dd985fe37628f5c28f053a19028f4c35f05760ef2837c64320de18ea8f3c62905323b228f2c6b5087618a28f1c6b905e106560ca90b8a3871c5c8e151e181ee03e420c51df81e203e426151dd831a16d475451db81d241828ecc6f30dda1a8a8ebd1d507853d3e3898f4ea3ab1a8415d82bd0cdd474e3078225044e473c33491d18dfa104439951cf9dc601f43358732a39b0d3c37c51cb891a144484351c9892216a286cc72121b1471e36586570ded1e6e3bc879a8dff3eac37ec6ff0d0e1bf28e2c6b10a461bda753c7130b3e169475383c4a3870fbc3a651c182be05027a7c5b1093a3d3a8dfc45d0e42158a8dec7611f7146ee0c983be9e1b185478647c181ba0ccc05088cf0f8146e63a08681075d46de390863aa36b194436586f6842b08542bf860e842f085c82d4ebd888e120c75e51b38532096a8d8c6c10d4e13f437251af8c8a0cac37351ad8a1e3e328d5c70706ed46a612886b705d5469e1ae812106f1469635a84bf098e3b2407986670cca01f28d1c2f305de09141598030a3433d0c39f519f8c5a3a8a860c6b72181436639c90d8a33b46647da48498cd6212403e519b8a5a03b427a5199821e04448cb5133a26610fa8cbc7250e29098e17f8262a32b03541005193827e4646088810f0e29463e225918d8fd21dea8c5c6870d2a130a264c671219e19da260c4c90d1a13028c4c4bd09561a8a3d2c0e30f4a141a8c3c35f05760f0a8c2c11d071e460e3e88784a303118c210811d22b610d28bfc62d04c945f635b86228f6b18b413284510fd21ed2785c443087e1ad4785517b8f1204aa864c5890b2601dc8648674a2f300cc06f87568c37186c2578440a2ef036c019804701fe1d8a8bac68f0d4213128b9c06300be016c50aca150ae945c61ba8124a2df1ca48aa86af0ce513ce3f4879289db13b42794e9d8bde3a728b6c4350fca1dc28b5c67522d301dc2c8516781f214b28b2c0710b213cd679a8e9ea2c712d42965161a29214b28afc12b0022098a8aec6870d2a13128adc7e50f0d45660b58590a2af1b8c75251558e5219d28a9c0850ee5454670e85ed1c29453e2348760a29b1a3435082eaa2970e642095149894e12dc3515147850600dc023814b1f0d0e4e02c805b0fa20e4a8a2c48d0989450e2a6858aa283111c21f858b0b1e008c3338fc6a27f039c886513d8c3e110a89dc1130e2944e607f811ca1ef03fc87b51378462095a89ac6010b1544ce287858a8f5f0a34136476f80c20174031823b0f5e1e143b79131823a002c050512f8a76162a896c7af0edd44ae256843ea253040408e51278efe0472892c00b0145448e3d78784a243109479986530885445e0409116a23f233c3ba50f7823a43dc096511d884a15b288dc0810179445e05d91170ee944660818177025a1e343cc5117919e028a88ac7411d660eba7a5c4970bb616c2768d0271e96158c09c8ed0a2270a5412b50bb8b7e42ea888c1492212040c3bb878d02593e2e0208f8aa21f187c223510d811202da568c5c10b862b42885c1030255442604280ba9c1311c42358e08a20f1e340955105806a00e401b8cf0a20711c460c5101980e2edc3168c24a1ff16d42f24f5f8ebe1f8c3274f4ba04e159a317cf5f1e9618ba799c4771e652b36115823a958f0b7412a4907959a241c56350fd9d9210f479950fb82ba050287cc11d21ef1dfc3c550f5850a3e1a879c3ef07a243c61df83c10e0e1a5c3a650ef8eda1e0a41ecf8721dd0fe61fc883ca1df204c2bb50ed8d561cea875c10d02793cde3648f36a1d31b54390845d0c75439e2448676a1cb1a0c1d8508f879e423a871c2ad05dd43861568324a1bf036c05449cd8d5a273286ec25106f9436e1ea90bca1b30d648148f18876b0ed438a47518db21d4286bc48d210f1b5484350d58d6a3b22869c7170e9d43460448030a19f1c6432149fd8d9227f2866c719218942de1f590b6a1971c6c86250c98e42190a863c717218b0e7439750c382b604ea860c2510c4542fe7a58846a17b0d641df50bb90321d0a85cc2bd078142de15b9084a16b02d435c82ad06760bba859c7df0f020472858c0e31f133e2410050af80f601dc2c950ad84c237b2855c6d90e9942a635082eea14f05840a050a5852209ca41ec6db056e20f2851c0710a5942861ac8378a13f125c2d4505387ae414a84ec15d0275426e3bf875ca133094484bc6b70c5142560388592a1271ad42215091831a3aa2847c2b1077942361ac8714a1170ac48425089848a0baa83dc71920f5421e22e84eaa10b0f3478c5083885210fa840c71d0da61d2a3e2c3eb0f8941fe35c80b5098941f61ce872c9d833aac760507b8ca6) (ReplayFast.packedGroup 6 0x26689d8099032d4ca61ae93289f473d347d1818507853efe0a98fbe9f4f02d430984911df6131c3518187031610ec7d35369867a438a9b3c2511056479415982af00620d74090837c950b2a1435689c2950b1a94554834f0d563f9c54253659da61d1a33ec6790cfa44529b1c1811eed4d862448592908f211c5534fad85363eb29afc6d70c7d4d762208029016d4d6e14a8252a6b3155c09f5357887e4bec2215355890a163a9a9c07b00ea0b745638027016d4d463908640a69f01ec03c826d005604fa9a6c047029a1d829a5cec904a94d2613f8acca68f1bc416f8356a68b177c2b2534380c6016c8b680a8a68315f42b2533f8dba13ba887c483221d4cf614581590ec14cee07590609d63034c04085ed01763ac428353398d2e1a8427a53378ed23c7299ac6870d2e0baa999c3370f871f0c3d15331846e0afa997c71b0ad94c1e07993069dc30a7477040978132025c35144cb89961a8a996c0f9053a1bd41ab532b8dea3d02994c35b00614c9e01782548ee71dcc10147af845a1eba992c42522554c8e367848d0d621a8a462c15d11894c8638f8fdca11b1ce484643fb8db60fec3a6531f831206147a4531d8d621234804931ba4ee4c6607580949e8b3d1437453178e0a1cba98ac7350db61d2c38186a2a2cb2b0c3c480bb001604aa193c07522c90c7e1938697063d4c4e3618302a6230d641e68ebea127424c262530f815e0acc04d530d854e20e295bc0ff256d4a8e23592a2a273051c89c52998aba04f2401c80325314c2e21f92c9084e13aa984c8cf25494c1e25880b6a60b1ddc8845303a57204aa980d29108bd44ee08a913aa5fb020497e52ff8e36164a97ec0d301454bee35a862285af0b5c35152f988424b0a97bc03908d63e1a97ac20322a61e72912d22501454bce23d807ca5e300cc071929782924a5a977c7271e354bb624f92a4a5d71fec28352e98fd20192973c7f108a14b9624f80a2a5c7020c96252e1893e10fa96fc08301be3eec96252dd8f0a1f441cb52db8c060bce0b5859285d30ba434782f2a5b313cc22752d78f1e1fdc22552d58bde08222bbc577224e203a969c42108954b462418442a59f11f422f52cd84a647dc12b52cb82da1ca4244858ea447488c10052aba5560472964c42508ee10fa963c4810b154b1606f84a101454a9604180a2a53b053c9524803900620043f388cf253a4b0e232844aa58305247e1812ca57f0a7c03e52bd82564aee1ca92b98fa21e4295bc147249b43e4926511781a6445a95ac68d09e94ace04080d301754ac632f92af8d5e1be2956c2011f0b3e141ca52ab8efe4aa63cf8200a54f1e7c10552a581fe47ba951c4210a86112a950c2991dfd1dce3b9879c90f721fc43d807ca53f12143038590a53b003c051514f8096453a94dc23106c5006600c801d00f94a662328506a1d707948755131919e44c28c1d183023d4a5e0238f88a52b109c220506b80961084835529386ce095a1b4c12506d21c52948c6d50c794a3e2878588a51b053c894408d811a023c35150eb8aa243aa945c48502c215442c552898c3e110289ec48322794a1e17f80bca3db0a348f652858f4208023b1c0350ec54a0e01a815308e21d8a940c4210c5a113293fc1e720c143ae0b090ea81df00ec077807ca21b12dc886527d899e136c351527b89da1234275915d0dba492293cc6af1fb549de18583170d4549d60f290eaa4e71504096512d81e6129c04780b6814f029c8968acca47709f491d5271888600b4092526f806e0534023847521e949b60a481031f8604aa7dfc11d1f7e15d2935c10d1f693b7603a8edc847b09e4115823ca4d30a7c14b8622a4cf051c87b52658d62131a770c0f91dc144ae23f912aa4c7021405e526183e6025292fc0911e91444606a911096db2db42f78b6aa4af1a6c92b525d809e04347a4817f0275496e2f78bdaa4b30354589525785e2490417752559642054c5c452538942037c054525182a20472927c147249b03fc095523b87020e3a60cc4850b252ffe3098a4297fb2ff45ff846b18313f8691d8fe1174d2cc60ab814f1661492e07392498112033a923cf870f9e0e5a922c0db2487020c05052418c261864889523f82ce164a91ec0e501ae2c4a91dc28504fe2e525fec47308de2ff244ac22b112948e6919875ca46f036c0718af8a46b1d843ae876b22631dfc89852338efe047a918c4b9088948be1ba920297a330642f78c24975b2eb45e8827b17792eb6144827f1759485623d92149847308c5c48b8d0bd22e1a611cc23182617ac60b4c238bde17b4611522d966217bc597522b8f1e04b2914c1011f812036096880d0ae9489e06d8083014248963b48202a44745ec3ce52038c2618649015221829204b290fc04b008e2d327d4c0e11f514876381870f0ad213442b3521b818a13c290ccb8b242f30542f78c1e8b371a0c2cd47e38c26185c221475f8fc61d7a90ac6150c2e153422f5213919e0282908cc27183617bc5c8520f895a483623f844086970d2c14f86f8a4170e1459f520988fe03cc258852ca40f184c30a806d00d619c28b1c0f322c5481633486f6918f1c0c24388c6a0d31c0c8345203852e095a900cc0b184615045aa51ff8c2618548fec07900ee19c28fdc18b030e00c22adc0470ab6327231ac6350ae947e611a8362a3ef1adc76451f582c2))) (q (q (ReplayFast.packedGroup 6 0x527e10c860ca93b0ab4191549ba92205b4305549989c21a8aa4bc6c11dad52560398071074d524e1118416a923182c9aa860ca91f0b4c16f86a2a91b0ff420c548b84461072a44c2991f61521e20e8f23082d521608393a0a90704dc091839b02dd08562e682150c1e15ec7d55481871a1072a3fc5b70a461832a3ec34507f94c36364930ca8f705f409c81f8a8f302b40bf81c6a8ef02b424984c4a8e71ad47a6947300613ae61f88eb8a8eb06349ea5473887612fa8dbc6d7236d51b6367931ca827007ca3644bb8bb2125c25d9412a8e31acc37c544f8d96513aa37c1711049505e2da9416a8db01a4092546b9fce144499d84eea8d30a6c789546780e20d5aa32c34f1ee110e62908439097d518e22c8430a8c3013c02681f4a84f0634a1383c0a3530cec8d4545f854a3b5a99ac297266a0d2aa2ec7f12585081e0b09360840b081402c82069e97060c7a5545b83063ad27c0c5111f0151668c88142a8af1b74874845d1db64ce4276848d064a121c1a29166a35f0ad48d7545582be04faa27c6af289d46fe29785d51d6a060c8df51a9855a46a22cdc59b076146fe390845d237e49ac2b64ed38b323b4c7fa5453871a106a418c345106151461f386c9054e4452a27c6510df151361ee944b869e1062a24c9a70261511e1458f88a88b16d475b54438d2e0bbaa20c5b5239150fe3578ec88b5b060c2d6543d887610c2a1dc6b305dd4e661e893988c671b14319496b8b8625aa9c2c5b5270950e60809184a86f07140e5808b032d50d61478356a86706348295431830605eaa17c71f0e2916b624b85db0b5905ee2eb817aa85b0dac38a542b88fe13aaa14c5a9035616c2a13c6a10b5d509601f803d06f94e2e0ad938aa847117439086d520dd1eee36382610f7550861308632a83f2b0c05f541d819a07f2a0dc1ab034e1312052c08101a602929c0c6d1270150662408592a82f02d40e3531da63a3f9aa0ac18d21b5504e2ec8f148bc317843a7541187aa4772a07c6b10a224512a06c51128171234261540988fe111aa03d3c1098d50162408446a80707fc0e0540182ca04929ffc1fb1e5244fc0e053fd8302436a9fdc0e1051246f228fc4c50a3e131a9fcc6990e294fde38d8359205241427a8c35b1ea14fd60c193d58b664f529c4c5b707be4e227bac5d11ee94fce9948714a7e3055c91353ef892e16b28d7c26b235d41461ac9050a7db11cc3b053eb8dba13c27bac50f1ee94fa615b83f707814f9e22d93e58e3218ea9f1c7070e614f863d5876b24854f7e02880530c854f763b2817489471aac24584a2905b098441653db845a09ba9eccc110405489604180db24494f5e08091eea7ab125c2e285ac9fdf00b40178fee848b09141bb53d3818603ea9e8c12106fd4f3e05a91751edd4f362978714a4d30f7c84c90c104a24374825926909060ba40588f12a79700bc21d93929f231b747c853c98dba13aa33bc07900ee19da9e3c64521814f160838124a787120421f53c18d1a1a8417853bf88524efa9cbd397032d147e28f8442a77f42648608483087d4ef60168196a77744ec0cb53b981e202da9dbc1a105e14ed60d0837505d147568ea8f4f078512ee38285b0895312a425d86a29eeb12347ba53b38d0e4ec634a84be884f109c22253af8902110a9d6c6c30dcd4eae32993a98e3218f29d3c1cb01e24082124c6b51d92092431153a5884e10fa975d2eb00c94e8e329907b0c46189c23b84250d6a10fa9d0c16702494e7e03d858ea73b1b74190539b809e01340fe442f885e14e278bcf171f6a15b28f3d1e70cea3b229ccc181077d4e5e0148538a72b47547a783c49d731744761424984923ae29c9c62923ce094a7bac6dd1ee94e4615b83f707893cfe7fa85c31e7d4e3e6e182cd190142261579088827b057c09e51af8dae0c848d7863ca71b031427651d78326475a9c5c10502794e2605a8211038d3d46389835d1ea216c22d5d38723f616ac2d68537093a00c29c3c535093616a29c2c491016a4dae35c84c6885b00bc216936a9dcf0d6482945258a4a3b9a9c1c6b305620baa9c0c2ad0d661a8a889c6b923c6444c17747b78f6e213a7d8c5291f614dfe10c83f1083145860799160a193122486448498cd221228a0c48122813b462ef8ed081331a7404c480381be200a2bbc1530aed4df6231906a814f09e4053436982ca0da28f7c14f23dd44ce23c9132a30b05448c247b588d21ed2814c739205140ae029902aa6cf0f7c9b3533d88ea4cf2960c10325814dee0a48202a2ef05248bb519582aa46528b5c48922d543f635a90fc90871b0c421411b806a046a9b5c6d326d54d1e14e9346823f054408f48c5809e23129bcc15122514dde06c9108a6eb036405d528188de4a02939c14d24e50d2e359834aa2ff09fc8bf5373850608ea8b7c48922dd455614f9154842b173410a42178ba2085a890c483224141c638c9070a6e312042c7535982c24d6230dc4870c354cae243932aa53f05ac94f510d81ce4432987c493261d4a4e14b9292a51717f4945528989064a22566c2791599495e3449256a2e305948b851b58d5e46d29b7c0d322352b1e14a8ac6939b1a944e650b587ba42d2419c14710652076214881c8ab701142ad463988ee18e27ccc4810fc5006e345801a9b4700fc6d14ed787ca3b5c7cc536d854a3e629b5c71d20dd) (ReplayFast.packedGroup 6 0x482c5bd5593977e564c5fc4b8f971e2e12881d10308ea11cc6095103a2063092907c6130c2e483a5c7cb7b0c5a2e3aacdc6150c3247caaccc6150c2e175422f55978c262ad2acacb3924522dd2ac1d22916c5286634d87112b05282e50589d993b22862ac9c2f917a501be14f87030c26185482a806f2b1d56464d683c91431563e34886890df52f8e5798be309422f92ab9c6130c2e1f8c22285b72ae5563612a837105dd09be149826eab170a0c1438b96ab13185430c8353068a09baac3c7030e5d0d461ec841c866f0a1c0708336807f184c30c803f052a0d4412a55858c2a185c2aa845eab074c7c1e15581850646f2aa2c6990d125512569c29915a612242644f938c32185c7c9557f97522f4c1648b02aafb0a4c417557b8c261854abcc07500e619c27c9d1fb1f252b662de8ad8aaef1b8c5e942db8c26186416d9575852a0952ab9c6990c261a2430b847f098a1112ab8c72f09123f7a92fc10d24bd19b638186130c2a19b4149872f2adf1224338556d890e19caab5c68f0d2e1be2ab4c0db2acf053c1005565890a3ec42c94faf890a3ebaab1cd7518ca0b246c255619b5e3a4c2f68ea0aabf36bc74d85ef1d2555760c081f4aab71adc3298622a617120c98555598cd219ac03e52b58d0e4ad28e4c52f2391167624b859ca0c71b6424684f49043418c4104f8f80da01a42c5471d8d9e014c026848d1f1d1b4e369871d27bd555e367868d099a1bda950c47b090a13aa8ddc65727c92b4e01f92a095930d648dd4ac5958a17042e18ad2958b2b242df8ac492ff013c029856c92df25bc2e0897e9e2f1c1c78b5075a7561adc3299074aaab060c7a35553a4ee02523b9c0810ee5132e26984caa187041486152f380a64bcaaa8c3d123b9553e0f1926aa4eb057c93a554d891a143c277554b8b9e1d42919c6c7246555261e482a507ce1b2488a536387a24d8a9fcc29b06ad1a0606790612171167636c84f48763170c3ec859d076221543408746a7d712349f553f388f2117a24ec7370d3212749f945b18e6e4fe42d851f98c2a1c8422e86d529421c54321919123f1551e24c80cb09e9551605684c6aa87211439d46738c2a184c339554181620ba2a9fc3c926d954f61f28f3ca4670f8c7f682611fc60c027fac29904a9205e0a7820b24661e7a33fceab102e170c33f8ff4aa770fb47665425811600c29e6c7372799486e289921aa1b30d64a1290d8a4d31adc93454db891a536a44ac0491129501e35c9406aa73134421855038b6e540a9b4c6b326d154de11782beaa6b54d425f4fa985923ea2a9ac1bf0985411e24886b1208d473635991ccaa671a8425f553192ba170c4ad552f8d9e13aa760c8171d8152be2db94aeaa4f0f9ca93552d841e1072a95c45909d554a60aa8f850415549e1538f36aa4b1b0436489f2a9bf0fc4a6f485190a21d124f4c9e307ca27a2a91c3ef1fb941262919048a1f303fc0a390f8aa431744276551f872e1eb43e751bb879a46eaa8ec6c10e89546e0809519829e4aaaa8bc35708351d3e1fa874ea9170f6ca4546338096012431951bb87da46eaa8ac4590ad9524e1ed94928db71b6c3a655138aa216229b2c0e9019d16662e193650b311d3e2e9874eaa233d0c3a0475f8cbe1bf2310c6cd0e2e1882326c75f0c99543e36c84eaaa1b13aca85c47b08bd4eee1a7943a9f3b3de43a146218d5e197c95890190c421bdc7ce872c812f025c9dd550985963242a83c10d2a0b02440cb52bf890e4afaa81c22329a554062e08f66a9ff0a2ca7ec1551f11434e1fa85e321a553ee1fa9000a88314bc2eb9440a9f3121427654f788aa13b2a7ac4eb09de03342f254f3851e08cc183826c912b09e444a515f8f1a1ec48af54f1893e4b22a77c14102761c6c8c854ed8a961c52a75c783023953a624694e78a2212faa72c0ff0ec51a1624586848873123c21c54e388de10d29e5c6b5279546a61ec91a8a7330fb49cc540d8d6250328aac48922a94a4e1189292a9b30e64a6c54e187ba0cec20e54ab867652aaa6fc20f0825537620e834f2041471629184c50982457424792d1238952be1078523295d536e28884eaa9b30a641bf5335869e4cd29cfc16d273e0e9a756c6d91d59535e1078416a9ab0d5c20e54d38a1e1832a68d49b0839427e2ec909ea99f116c8375489852a1072832c5230b6e41928a6c3e3123d425603a9094a037033476d4821904217c24ecc3e313b1178638f83f50bc13fa60c181f6867b1acc9c082ad1fd20cf480d86f90df652248a654a18e425282a66c425088116763ea8f530b39532e06280faa9931b3c27754c787e2531606681f49d87083c1f885df1d85530e19694c189fa1a9c37454bf8d821b92a5ec0db1f1152ee24684c6a907083ca4147c38f860802872c4970b6120360a6880c8b3b43942ce4f918e6e125c7c885af030e3d22a5cc5190c1d52be30686110b9a4ec4a57858ea96f1a5426354b5854a1aa434254b381c23e22a58c5190ba21832a57c16d02ce105c0f581c4a7631ac4291848909024ec48e2516f8a32183c20e8ffb0dfa1a34843829f22dd52b689f93b9093213c2a55c2ad05d5438606683f106761b7487054a988ea1d8275cc2191d711f663ed885d0fb2206c2e187470cff19fc2ce54a78d420c8aa52c0cd0645528e3c49220a94311742b64f818d9e3e02a4bc2a5292d)) (q (ReplayFast.packedGroup 6 0x22461284d909aa034409a882f00821c0c348869b0e2218545b08b5f167a2da4940822b15aa18b43fc8753078a2d9c53a87b32b2e0f9c8bf41358c322e5c3098ac71faa0224026803b1e9203f461284d909aa29fc38887030e1e16c4068869113c22b543a981732b2e033c26a84d9009a00ec0448f490e061c3c30989750b8616fc4b6897d0ac604d42878faf067244fa56ac1ed0626033a4f0c70f0e22045c0dd8b5282e7033430c8b970c262b1c044804d00763d2407e84d909aa1c44381870f0b6220bc0ff80590d221a6c3a981f9078a565cae18173165a2ecc5cf8755847a1eb4a754173809a00ec0448f4901fa2e5c41786190c262b1c02a8bbf0082108430a862d250229d43f98173173a0f9c1f289e082e7010401c86130c2a08ac3aa817315a929fe38887030e1e16c45cb882f00aa010401c869b0c2618545dd8ba516e62d546058c3304561084316928113062b543f981ed0eaa0f140b98a7e9fab121caf04c258112013401d8f490e1e1c44093811701fa06ec5eb4c01a5ae04b25ebc12700b2017402084d909aa5764604812d08424b5a5cbc0e101c61c3c3888fd52bde2f24026808900763d245cb8127179a06a45e8c1bb022d2e5e026803b01123d24ad98b452baa2d8c08d8b4509b2575438887030e1e16c42f38bcd096a16e2591c27705120a2c1428b231785095e309861904ee0a0412b8ba296d703841054afba1de4a92578c4651f0d017e2348f86808330047cc8c012bbe2bec020805f184a09fcacd8bb680bf300490b86130c2e48c40208bd104fe2bc46009217241e48045b58bb50bde017a5b5d59b15f52c8e34d86130d1218645cb958d2405017e02f805b04ee184c30c8b2315da3f8412a82c116d52f46578804100be016c13b8afb1802485c90792010c2618645e88b3724b209541608bd716022dae89892a695f303acade4af180822bec91792588083309c6009217241e48040ff92110081141e984875c8083300430986172be2485c600920f22062bec9268bdb2402055c1c68c01241e010430986170fc6111403684b9246e2bc43ae8065119e1fec2838c0515f24a945b580a325fa001c589854124be2d3a578c035006e00cc5788ae297b7566caf44bd79802485c309861724612db6080876295f7300490b8b6d0e061cc4900920f0c26185c22284b915f62be42f785b715552db65b6809d0e061cc4600957315552db69008bd71802485c90791030c262f4492d922d16da2f6caed8639180d576e145920101b600cc600804b229e1dac019875d0efe184c30b8445093e028c005811c96db48046009217241e2f4492d922d01b600cc5eb9103008217bc5ec828b16da4934602804b0eba1dfc348869922722d3c027925f09dd4936aed8c0096db48046009217241e036c5b6924d2bb63012926c0830066184c30b914f0ed6493292dd20101b600cc5eb8c01242e483c3098617088a18e424f81a516da020c051876b24b6453c60385ef1809496eaf9828b24b557d614f8f8a95e32bac9178af0abe70a2c1428bd9245e2e82af1c7030e562a5aae1c04f2b85485e60086130c2e4b4460095e3242d57be07080db15dd2d460ab814916a1485e90b9200abd3012c0248bb2abbb055c3d252e5abba302292cd59b1fc1485e90b81ff0c2240745554bd782ae05545ed4baf81c649625a3cbaf168e2f5a406c10310194936972844497072e0c4178b7b01fa2c8459f838724994806af49201172157b614f8f12a40330047cc8c012bbe3004af68b1b2402184c30b84e5185e067c0d881b52bde57c624f8444abdf440c6078c1b184e30e45818b751672012c01980df254a054c3b58761267a0a245ef841117a54806111901d24022aaaaf6d5e3180157ae1f29596aadb1a44344956d08221be2af4cc012bc657a2ac4c17d2b1157a660080b90d221a64aed84eeabcf1db405054e5828e5392af2c6910d3213baaf0c6130c2a5782af1c47f0fc5578637a8fdeabbf184c30b92d0abbb307c2a08b52aaef30e4abb8c1aabb7184c31c55d9985630242a18b52abaf0f9cacb5201983630d42f48c26969b4804aeb853d0a7e2d32aebcc070a862d42aeac04f021a5092ae9c0812ba34accae7d11f0141573634c869109e1561623d9584ab97036c96055c98e061c3c02780530ad1434602690d0a44705240819222ab431e24ad055c7890a162aae2c485247d570e0828f48a9cf1a6434494e6ab570134ad553f38c2a185c9f954258c32185c01d9424905f0a3c187882eab83020c06e80a0823f1e7c3bf811eab7f020405055bd862649fa170c6990d120b840df84bf227d56ee2fe858aab7314ec419556d853e1ca4ab655b7801a0282adac71105b60de492055a9859a2b32ac4c17f1e9155f60aa833381c21f0c1994fd581aa038458648318d221a24ac488312afa1be2418d5a90d123f5441882932ad956a6381959b2b521cb2336c7030cda1cb241fc83f071556ce5a28105164956c6348869b009a01441944b47870e2d1aad7c7030e5a1cbc0b39558ab5b1a4434486fb01ee2122ab8c7030c261854ab8872ca417185430c828f04e12dfe9058b7eab5700f430c86170122041c018500587e24012ad4c6150c320a4c13855a781aa5696ad180bca4c7035493195a3958656863ce8200ab3f2d0c5ab862d16995296348869b294956761e48914a417) (q (ReplayFast.packedGroup 6 0x3fe48e394f3091a476232cc6591fed2e7e4518ee2972f228c95f4b8f8a864b025c2c0eb20c2123493b45078066141a225c151023e3c72007c7790fee02ec007844a886f10842318436970711ac01c80e302aa1d725bfc03301a61d5a5b9c16722e212042c792cb0e4e4d5c214836896d3059c24085930b161c9c39492ef06d245c4298935696c3036c0718c8c96bf228c36e872108ba190c80d954704d63d8481381390ad9029e16680a696af036c9524b5588d611cc7394b4f806a00cc6234b4d84fa0e141ca92b90261252e0a6814b1c6524f64c0893d07ca252a5a3c1e320bd2d1601b90f4967b0d741be41cd82ba04340e6813a966f05340964b2f856e0c82596c8a30a4a41fa590c8a300fa3eb414e872c9633228c07c8ee11f5a1cb258ac6af0cbe188a589c8a3009e3f2a587c0d9017d2c362aa91f5005a117a585c383249d2c26202837f06f20a541188254960f00cc06d9296960313440fd4af78c8a1cb257ace6d05fe37f2576c6a109852bae0d58e1a95cf1c5c3a64ae58e2e40d2571ce0318e60b346dc4ae1854e48ca56ac3dd06ad2b2e27e8e9294ff1b2c8dd4a6787924452532c8590fde52fa530c5550b1528fe322907c93f71ad431449e189ee52fa4eac6c10dcd26fe1f583d10831260e12e8fd891cf011ca7248a391463fac473497d89163cfa4bac047208525b6352873a91ff06340e047f983563ad23d9c15519f91d5604080d32b9e446a3a9c051009a1a8434a83288ad3108403287e9225e112a227c0eb28690f160758356867311dca6642e1831e0d849c842dba6e6448c9bc41358dc611cc19a403b802e0b6c01d8b3f036a2d4a01dc2db0076005c0d68b9080770b6c00b803b033606a45c5403b85b6005c02c870f0e22184c30c8117067200ec5908b0901fe035c5be8ac724162de43aa8b7a80771c3c388811700760b6c02c816b036a04d406c8c150c0e12142c5853b21ee2cca09ac1b506722c5a01dc71105b604d401d82e10c32184c5638ef50c26288a170c01700b22e245908b0901fe036408e8b870efa48749f9878924e62e1201dc2db0076005c02c80d10e1e1c440268339022e066cac4906106262e0a09ac017026a2df45c480d701ca2c245c384d5243a2e142a082e0826b0b6c3878711036a066c08b8339078a113c58a85410269113e29d80d901ae2f245e593f30a822f1a1e2c3c5026a035c5e64135961a2c4409a923c878b1c3c38184490ad20b8219cc03b0c32185c86842e18c262a4a16dc01700b2010434d86891606037416d82e1243a4fcc19c8bc716fa2d145e58541179a06c40db8b2505de03fc8c0809f137d0ce617082db243a4fcc00b86130c2a3f5419c920b08222cfc5c48b8f170a1504565433985c23f5416d921d27e62c0c06980170e061854398920b06720f14acf8a66878b482c3818fd50e6248749f9861514ce29848808541169a13645884339a4162dfc19c8b59070a2efa19cd20b08122d1a170c2e116050b6e58180df18360f1458180dd01a62c3426a833902d6121416d844e878b0ce416d8b0301a60f1426a8b1a878b0f147ea920b0ea62c64588862d16150f169058411078a1d4e0b58485089f1c0c38784d90ada162a1e2c6130c2a2c1c5858b0f070a299219ccb0301ba034c00b8b0916fa136426a80171faa20bc5c78b85167e1c0c38786130c2a2e342b6854315950b6e581801705b60b84303860117150b8606f8c1a85b71c0c38782db0b96159a16dcb03002e0b6c17083c506722cfc3028b52878b2e243028c1e8673037406980170c26185419c8b0916fa2e147ea882f0a822e3c56543398c0a30ba170c2db1606037c00b86910d322e1c60a85fb09d50b6e58180d301be185430b93f3259e2d3c5898c1309ca305c29f95e2826b48749f94055884205ca01ec10302e5005e02e804101b603545cb8135246e2b847ea882f16022bb426a8af7084218b400b8ae5007a2b9c0818055089e13cc910405589aa2bdc2a184d915fd00f602084d515ee1084ad584d915c62bfc2a192d91065005e06d8135172e48dc7ea8b0101aa2b844178aed09aa2bdc316803d009a497c00b403d8c26185447f4017826a036c5cb80d515c220bc57692371faa2c0426a8af70c5a1a6c38886130c2a2b9c00b8af3078629d41d58af503da260a00bc017007a570c09a80db172e0354570882f15da48dc7ea8b0109aa2bdc31684010e061a4434d87110c26185457a83c514ea260c0f780c90ea6575c4fd401781b604d45738b9701aa2b844178aed246e3f5458084d515ee18b406887030d221a6c38886130c2a500c16d801715aa2bd41e28a75130607bc3a995eb14c9005e09a80db172e0354570882f15da2bac1158041246e3f545808ae30202135457b842100aa00e403f80170fd24a0209ac0e30c322e5c3098ac7026a2e845d7882f176a013401d80891e9203f402c82e117e208f43d387ad0f060ce45a795c3023a2cba19cc059070e45ea170cb97080a04d40718b97175e20bc5da804108660b8430c8613158e2e8402c805b0e2218545ec8377147e08f43d487cb071e48ec1308bf1062627520b9c05900ba300209ac0d5163604d40d4804d2baa00ec0448f4901fa2f5c5a94135984a013401d80891e9203f45cb882f1faa18643098ac700b204d45ab8bbd174e570c3aa8b36826b18645cb8613158e) (ReplayFast.packedGroup 6 0x518e07480eb0835516624686d509dd50d61f3891c92e30f9c4b8542f846e0afca15c02506c5508654f89c1292e29527bec5cb1ef95046028829300f9413e066904ea8070a741ab4339867250ac2234fb99daa547274ec23104b128f60cb802706c528e60f585e4946b079c0e78418945f146c28a807c945b28bc2df85c1145928be51a85c3145d25ce51e8a390b7a28ca4b5c96b12e535ce74e8e9494fb0a2c0aa8fb9072d298e50b83e51411292e16689c493f301d403d835693cf35746b5897b8dc635ca4b8c3e513b925a64b4897b0b7a25c24b4c5c10b7e25a24d7c5ed0bd63a3a4ccc92507d2245a4cac99507d226ba4c9c9931331277e4ef8a7d14c60f8c4fc49df93be279c1f48a4a93bf0f9c1f289dea7ef4f6c49a53dd87ca248a9edc3e707c625129ecc029005e0afa9e5c02d005e0d8a94bc463252d474629c9196a2df01ec03b858a936711bc7af431b8636133c351499993660f8c4cc499387ce0f944c94bd78cf6165a339c67317ae51b2113c35b04a90896113822522de482c2c286070dfd45be113822522de482c29491d0893b0e74a4943d586b20f5224dc49b0939063e1b0818f077d4f061f693fca76f1b1ca1053b587ba0702851c07921454eb66a484a118b14e9e62984a11a1d4e5628e8347018e28465f886fa9347268c1e48a10a7230f6c75f49fd8d8a1b044fe538386e2094a9bec4830852110a4ecc1f12185273e4ec83e507d2273a9b4c37706b609b25ddcbbb25094d9e07f9250a68300cc06e8f86a65f053423385410ae908261c18209134e43d2994c0df254945b696284a122d94c7e0818176a3bb06348ee531d8c261c5209ac28902694c660b392c6a61307649c552f3820614fc09652d981a64f649b752d7882a4b4e14a8376856f0adc1f58324a59f1c64329872ca57f216c95cc5bf0e854a9e1f894d6a4f34f743ba525f851a4f6a763cec72565023604680b685670acc055817f201d4376243852c87a70f4c77382b106b2437435b8251276d497619693aca0ff02d49e0907ea4b70e149114cf18d6a1ce43518f0f057a4f2c018489f806600dc01c803519e6312425c8cf091030fbc80046ad843e086c90542d1878e0f441ed83dd110200cc01b86ad05a2227a7acc6a51eb25402168c2a505a21cea92cc65f0ded493638b872e9c87197c86047b798b2323c2a08c8a85a31edc1684c8580723214721524981e20d5a82bc2190ba2085c82b860ea47b529c99f523b9e364e8282bc515173d3df62be871b0e561cbc3328667074a3df402990571dfd3df638d857d26823df410b8b12a0b716dc3065057a0ae416a91bc65f24f148ce394841ca4630e74a454c85806600e401a8c85037234223a7c7170e9d05d60818174a45b0e1495b4fbb81ba09ec7dd95c0a4572b343d687832271228e45195aea437228cac44faf91463eba90bc8a3263d28664518a1880df228c0374f9391463e4a907c8a32ac9482e4519558893b228c24e520191464bca8fdc8a32aa147764519394a123228c84846219146188237fc8a30dfd476e45194dc9f23228c7c84215914608528ebc8a328e5475645191d4a3a7228c9fb51cf91465042124c8a30491471645193a68a4b228c29245ab914616aa7a8c8a31ea146ee45191d69f63228c7d848c5914623127d1c8a31f4546964519366a347228c9944fad91463eb27d3c8a31f4d41de4519076a303228c8ee517f914647ea8bdc8a323a53b864518ee0a2df228c8e7515f914649728a0c8a3234544ce45191a49e9f228c7a7512f91464502768c8a31da1409e4519026a07f228c81f50579146415a814c8a3205140864519020a047228c8114fb791463eda808c8a320213f1e4518fc69df7228c77d4fab91463eaa754c8a31d513d864518f609e9b228c7a64f4991463d22337c8a30cdd3c1e4518f069dff228c77f4031914600c203ec8a300f916663648598a2470744201840703323afc850837f0e0e1c4c1ad835d218a1cb40b582990cd2197c7fa821f0032065c0cf819b26d2427c1fe511b805e4b3a88ac4630ad1293e63d82c91b8127a64f483e907ce293a881c735285d440613990a505261cca87fc13703f90f561ea8376a1ef1c3c382870b28b13e6e45184851f3543d60a5812aa1df1c6ca7650d18b9645ba785c48d1e152bc60258af097770e1c5dd4f178e263c5a44ac0371129410e2df8f9c96d33e645b44b5f8bbe2d7a81ac48d2435406e23192d2961b11ec586444f861e113a805c53128c516762ec859c88731ac421c4ff7808e35427f5c1cf23b53f760b281670e653f2e1a783cf27053c2e367946a9dc71ac48e24ea78fc63c2a739c3df2769026634c80989c6700e49be4cfd884a44ca3dac27f0f69220e4518489053a220a623d3750bda4f62563c8a305ba2b1c04593b9035251ca578c0e315e130ce2508b56984b051c07f8543001e48aa60bc33b29bd3006451818d1d4e4e525f8c6870d1a13ba5ecc053009e14bc9974bd79f023f9c28886b1091a1b3c30b86150e060104967843309d613bca0691df29ce49241898fdd0b6e43fa339c8a31f023f9c14e85110d9e123480484eb263a03ac23e8eff0e1e1c0c33985832016159a530c16108f629825e3c22b05b52ef6274949897770be413d915e976b15448534baf82be04ec0a0855f23212e9e274931897431ac47ec86150036))))) (q (q (q (ReplayFast.packedGroup 6 0x59061c183871bc158fe1c19222ac7b178c925563ba772376c84b56398056065aa99c68f2a6535de04294e892af0a1c13d8d7689f7140c27d8956ac6f045c7a44fef8c2e3fba7e6c0e3008e052497b8fcc807b150c01e4c9b808e326a11ac235006158be36c84f109da125422f4b5581c6080c3d087a30ec22bc45aa56298072038cb174d29808e34a2a17d42f0e295696ad0922099bb053c66e5449829251241005213870650e2608cf1d18224aca643c0811e3a56943cf832d2425320e64386e31905382e04080330ec258a43b5832d0141381e7038e0b08c6383a703c46f08d2381ab1ac0d10a5a31c274ece9d04b258ce30c8714ac6300a422f562f88d646f2b16c2c71389460e1419182ac5706240185629ac0a2dfa503c62d140d34a602580491a51326e0248045193536f66de82851c71589e028828f00f9589629f96238a823874b10c4e51c21587e9c88707218935ce959910918b526be4d78d72ac3b1a3c15a82ad269548e601a9238a10f0a2c84347b3a64e1ecab0dc09103ce065ab0cc0df01c63192b0bc6910e9958563a9933ea6eb02049ba560181c65802b09c151029e051c68e56119c2a38047068cfb18e635749bc80df09422beab07c0e31c2958363248adea9330134a4c560b9aba31cc6198e0c8033006405b56099c2a4b14706560780a201f2b02cac326dd57f6afe8e9708d23a0aafec47308ca3a32af0ccb9222e31ca76dc29505360dfa6c0d5e10ef91cc61cf873098e3360406d80e318e1360663080df1b01329e7b08eda988357f465280d318c130ee6208ca701be036461d4ca798c6034c6534c4181b6038c06a8c40a5b3052496c4cdd82aa052466e5603809a039c03e560181aa3342affc29505360dea963c47f258d57f606d80d5187957ee1c192b684430874110807caa231b04a8894bea58f03cc96354bba97614b2262c68b0d3a1312afcc04d09c2139481755f7818e03ea317c41d02d618ba8c1c15123060e5aaf8c6750da601f223bc05308ee01f2ae8d4e51dde0df2a0fc1e92a092eee0a48bbaa5af035c06e8c3a99eb009405b4c97a83e1e72628c0e118a233d464b92d705925742adcc0ff025d568e8d18031045a0df2a74d5a301754b5e64b808118a14b1e00c9306a557053c07f92aa80bf012c02f5247821a04fa843c475248d3c7e17e95a4985303cc2964c2183c63da25c1c77f1705050e2ae814297ef469c09d4bf58d6253a25f4c14f251a2db43c180090fda10d25b7c14f1e3d083610695f092e728b44b94b4b82c2162a595c047006a1d5c4bbc7892b72162a4a4c47b0aaa05842c8445580963e22106c455183a083461b493b82d64b1a106c7370bce1cd434e86930bd225a4614820d2542162a317c21f00f9159e1cc92d688ab083c22a83e10d3a1a4c2758449210e307434584070806102437d85670e6e30dc5ea85bf12ee25e4371862e8acf1cd4386869f0d161ce46188bef036206d41bc8b4a88ab1a7434984f101d213ac22a870b0e0225fc60e893b186e17a44a48b6f0ace05ac03e8bfb12921cd434f86930d162cac9ed93dd067e0c847aa898696970bbcac84b2b8e6a25124a4c7350e72254a49dc69d0d2613ac60e8c370a761cdc39c85e90b7e25245b7893b16962fdc0d89267165524ee39b873912920f9449d4b6f8aaa2fd461081cd036e2dbc1d58be8abe71a7434984f0abe330745c985ed186d4b7e23592dea2db1cd439b85e49bff11ac210916c94c313dc6ff85e714c2577c27655ef8d121a6426155eba6ee463480d4dff9bfe57ac2f48da8abd737fc6d855e38eae578656192b2abbf07b48614dff83ae430a6f1c36f0e29376e16e93b89baf376c6eb828904f6378a6ebcddb1bae09fc6ff4ddb84fa0a2c1438ddaabb7379413d8e00abb308b479155d7a29202da8add15b086d57562ac90f6a7db0a2c9f655cf85060e5aae1c5f90966428a519c30f141f0a3c13649d3941e28cc1f389d28fbb44a41d587850fba0f2aae0c14707064aec58550b9a17200c2adec3611e2d56de55e882d939229744fa882d1571004e7e0800b002645b2ad9ce931922128473e474b8e96077c3a6502f8862468a571c283050e36e2527cae3205e293aad7c70720f956ae23f852cab3f0e7420b50058b0a4012ac6c04d227e0224ac4cf4d2ae710c4018556581e24fe2787cf4d1e1d49a60b480f7172d46e630986b70d45299e1528a668fa71f4c75583e523713b5e15283c91dad42fe85f8f64a0970f7c84c90c1209649a4241839b1f6d20de27e848b0dd23abc41b4faf809a3eba120c4210fd610d211fd1390f061db43d68241047e016cadb555988fe459aaa8c22f04a52036238880caa8f0a2c01a8151229d4c9e0a9815702b2339a91ac03524694a2630f93272511523e0239165017600043ab53f181da01340b68b96a52b17bc9f847718fd21dc2188c22d06220144241861f1b46523c7a69294827b043409e54f581fe4882a76c16b0b15519e03b9466a9cf50bc351542b8dba53d2802c587207e4012827c6dd209d2656013942a9327264c4ca54e5846a09c29e5d02b2796117aa6ecd51070e37eaa6bcd51070638f2a66c2c9178d26d62f78d6a932b26544da54a788e215e2a4cc0eb00f9525e6808cef19c633e492d8ce0a8e717944b5c6d915cd25a64b4896b130151b66c68e350bde38c2a35c61f2365) (ReplayFast.packedGroup 6 0x101c39640af8b9e02ba35dcb55237a39bc71144bb9b1a34941c28d7a87f706e420c42e585ca4d5a11bc6e31cf102be35d87350dbe16247c7916f1dba0fec242928b0b1653b486984bb0db212340b68167127612dc77491c31906107405780ad07b658dc8b082372aa2188c4984c83aae20d5c16a9160815f02bcb1b8c829277162438b83fb215612142c5816702da051426c86bb091a1b64a76928b22de3e3c24f8735204607040e184b30d463ba49da83db080237a4aa8893b187b08cc136493b9276597cb44966315c71e743cf8ac3119e44245ab8c42927724ec6309117194924ee100879d0f3e2b0c4678d73193e2d5c61e43fb8b121c5c76e916f1f1e1aec39a86df1dd22b8cb1e848d016a0d5cb3283fb02da0e745cf92012476120449d9121037e10643a484eea2434ecc0e283ff0e9924ee20381b527661d321fdc6df0b123ba476e916f15c61aec05a835721e60fec246963d0e2e1cd449d841b083a1d241ed84ef08f61cb49e58653126124ee2468edd22de05ac49d81b524024ecc2774c838d720b643514ae38b123ba438b8edd22de1aec39a86df21561234641966515c6101c1ce83ff24760702641c40906ae1ae49da931909852b8e2c4916f07f6429c64186bb2d1a10740de8cdb07ba0f6cb328717091a1b648798ee91dba127c39a951709122b8c27280cf012a009c8378d9c95c7336c63184ef0ab6448478093cb18965974329895704b624bc2818ae31f11545e6318efd13ce59d4839c2011edf1da45ab4c838b121c5c1fd86bb215612348b790a71dd23b740b594ed1276100c900846120e6122457684c109863dbc13981b10d6a592412d8d29190659d44f3966f2c22293c8168fbb1e63051c0a88d388e97123499f43fb8b121c5c35d87350dbe0fec3a5963d07ea1d34348951702da464c798551787ea162438b83fb1dba45bc05a820f2a2d4746b1d8e1e846f0afc017802b046e47423a5c5890e2e0fec76e916f1f1e1aec36f874b07ea1d348c5931909024ed45cf951695c72b8caed49579b3e31946c28d5712ae4b7ab46c4c12632070a3a5c5890e2e24ec8c5874aa0471c443879022ad17481cb1b4de99bd24b5e07092d6ad13336c100966c844f089c98791a2ad0f1ae417756858292055469c56839aa634c43718d48ac7737743168e10ab5f1b8c73654b78d0e52daa39c387070a38a2897cd411a5e0e0469c46bbace61aec36f871728e617fc2fe85f70b0a161c0e281c7225e59a4ad7806b2ced44be38b8729083a105cb3b80f10e920074897963aab5f3ba436f966901e20d5c7e382dd282656bcb3fc39d06ed51ce35d94732cfe176438b90ab0b7210140e281670b161224396567fa8e61b7c76e966722de1aec38b87352cca10741ce923b038a17642dc5473841e59fc20485d928e559fe76e86df2cce1764b3f56818e5a3c6c1b4567fa9da1224b3ec5b92cd158ee07884052c4e59dcb1d872d00d6014c264567ba22e3242b3cc3f306ad59de0788b208d771aecb39567598e632543718c8cacdf59bc67d555389c2554ab39c5cf0b1159c68518590acdf345c3718d0eacdb34946778d8d245a35ea35dc6bb037a59b438b8401215559b635d81672cda1214add4c87829232446438cd4acdb173c35d81670b161224b34566b850e3e22b34ce931c361b8c75146bb8b9e1c5c8558401097616e48b786df1dba599cb32871721561b6439a840321e60f6c1ee83ff0386023435d913f17e24b3c23d93caaccf121429656658dbe1854309956f2aed598e6508c8718b959860758b20acbf36346ab95631af635d45e38ceeacbb369c6a48d6b1be6496c718565b8cba01f277ecefd1b090dae1b59078acb316d404b52138db21cd469e8095019e1a3401492a12a16484ab2bc095019e1a34014950cacab125c24685b8a6031ebc9805175898245d424684811d4e1094275533183ee013406596370e2a4cc43515653811602da576c68f15d9424e7cc964c892713040148493212540be7c985a7205d59462d185b8ac9f59340dd95ee8137124c04d54e59dde53941bd4d45808e3512b26c6890d3212fab25c6890d32131ab24c22706f142e68f4818f2171089e113837eac8f189c35d56378e221c3cb1b5645a3460de2817c18b0b4a40bc38a4e6f96aa39bc8de563380f658cab21c07500e2163a641c0390066320ab1cc4890cea58ce03b858e9c1f11942398e0ea70f4e1c6de562f82c2491ab09c16d074d45a603d91688beb2aac35285f50e75373e2818dceabcb0a74a4c52138db2484a90ad2152bc94dae246936a85e31a2434d82f0aae70b5417186a2aa1f0fd40fc54438d121a6c17750a98d1a42a266ec6872885336e66e8cda85cb3a7494d931c85af0b9416b53bd806a4b360a78f889cdf11bc2348e6ea427466ca874f219e424a3289bc76b25f92db60a78b6c9fef05549564e81804e58e2625c035007200cc6254e77a59a44dcb194c7185225392631cc7118c5388e74084631ced37a626c8c4099cf0a1c9094cdbac26336c0a58ce69bbf1c4cab94c83990631b268dc049008e346a638c0e118e1318e63880e501ba318a6e7c0e30bda3fdc7c44c49806a00dc0198c489b7b00a49de4d3d89da11ecb174adf891a13ba323c64715bd34ce6de82830516373a695cd2b1c4634f41c28de89a57377c69983811a55377e1c183871bbd)) (q (ReplayFast.packedGroup 6 0x3ca49d0810b262a13540f9856ca62b45f421483db035e3ca42ef81f6a5af3ca42a5836d18621c52947d19706da48ea8bec20f22f94a2e2ef84ed0aaa07da909c6670e59475e6018b56a3874ebc31c85310ad9420e84192c90ad945f621481c2a23b07d42a881fa885345f40e781e708350dee38d842906f61c4c88e91a2a343177c09b855529f2164a8bec19d22f93b1e6488d1319aa3b1c6a7517d834e45f25a6ce3b1a9e2d346fc517d8836078c51e4ec79d8e20ca51ecc05147945d60f1841a947b36bc51e8e1a86670804199879d050e2b0c63c936f197545ae7028d31070638028b0cd3124ce33ea8aecddd1a622d347005157870651227e4cfc92243177c27643b58e720ed284fd5670402055467f509388d23e22840c8331e3f1e243ce9566814b0294196936e9d2b020478f42379cfe08dc7064e0f810a4c7a696c383070234b2673d14522ba1a2c8ba4cc7850e3fda571d66315c60802662ccc708d2331265bccad222e319257dce0f0f492b766898e3b1c36353c7348ce71add2b6606f8afa95a33a548ab8e1c950359ec66a4a6981aa038465b49e993d22b4454083e314d12b464f489fe920f241c5688ad915b93d0e79e8f4313a9418630b86150d321a44a86503d8d0e1a3c190503b870250e2815c155029234da7abc181031a179262fc2c70596317a78ad42f2bad3be61dc83fc9db30a540574e6f92364f7448c4d9d849a45f211ac0532522116c11a4d738d8246843744d3d8d522712643c933121e249caa48916815f592412d4097812e3ce464380af02ce163c24086df210258e436c92a10d1a3b244c280af012e3ce42c48603034a34f2643c0971e7202bc0b3858f09021b7c84096390db24a843468ec90b121d44a488c87130934f68f8950e8b4f0e7420e451b87b648ea25ec4611f1102be0578d3d0b6e146c0578d3d097a1b7c2d3809709563d5c07880b522de0d5a69ec0af1ae6146c04b90810dbe3ce469e4c5189123d02057c0af18a2025c76c8097015e146c2d380f118a235cc84086df1cde18349958d9d0116594c6ed917d130936762d3809718a236743a84e6f9e2a1c0c8408e6f207a3be27abd03b06124c526cec4010389169e0578d730a36025c84086df0b4e24ec69ecd9d1a7a40f492545a7815e314404b85a71db34a3c30685888b4f025c36c851b015e31442d38d7321021b7c7ab84851cde40f49258ed9016e0f74a684f57812e420436f860d22d659a273cc1011a31375e06c80e51971169e19380f30c19146e057851b1276025c28d80af0b12534c0b5929f0b4e163a628c097207a35cc05790811cf1191e01484428a3735cc8538097207a35cc05790810ea239e428d84010c8e2be40e04647812e1d4428d8401210202bc6b9903d1cf21b7c69e8d9d0395146e04b9081015e35cc81e8e790dbe3d5c6ce8e6f0a36191c83081c28c8f1b7c0578f571cde179c04b8f150e0a367484f8485210235cc81e8e790ea20fbc36c8ed9180a58ccb1c9491293609cc0a2841d1bae326c0e1948b07ba4e1c74081972a164f0c12980fd189636bc313820b237a1e7c70386470efe04746284f57812e42040578d73207a3c5438186d90e6a34f4b2196569df30c9c9094e798db24a7c69e80e9019e00a424c950c86370c6c04a4e6f890a59c2711c0dd01be38526cec4850c0259c26b9c097193f0fd43a84c87a53e076c69e4c419cfe128464a4429a85a10a46204c83850609f46db4c41a27a1cb2602d2d718812c2624090831fde4f0a51ecc871a9d20760a7814919c1174e23784691ce9124e0a781551a0102be79c8097815e025c0d08a3d015e025c0d281670926163c9aa85a6892728f40578097034a041c0b3812509264c642c585c7890a1302249c7170b8e174c2fe85850982124c849881d211a065a51ed673015e025c0838a3d03d202442ec85cf283e3b747ab80ce947b025c057810702ce1c5c39a86df0db217642e7916f1dba162cb33920109124854277842f2d0124ee2db85888b4f120426040978b9e16242e78096813301048de962908c6301204bc099090a025c0e9c16d0b15025e0578099012e066c36f84850db2069c07987351dd210748b78c82812f02bc04c84850e2e1cd436f858b02da434c36c85d903a6470c2d395c3012d1d2606a80db1885169e05786df01323b742ec90d30db2470c38b84850b1605b40e9966729da45bc0e583db0e2e1cd439680972276367451e8de91df1074e8ff872c813302bc36f809909121ca449d916f1dba53b40e981a71dd25352216c35b23ae59220e9c099015e1cd436f84890b1647fca7681d312761ca46b98749034e10b420e85a72ae510b63a487170e6a44ec0458489032e3d5c1dc842d2c7a465c815842f09dd074e49d80990e5202bc0f581d3034e105a49dc0990e52122438b80af0e6a1b7c2f194ed0b1647fc89d8d730e920fbc6f491971276168c0d585b9193e025c51e841d0d722c2249dc6df015e1c5c04c87290bc61224a76858b23fe35cc1f78735227637a48cb893b1dd2519c20e85d907b628f26f4c5a5272d35ce7748729082e106c1ee9466885b1c5c39a913b1eae0ee48cb842d0a71327e30986532276586c6de80972a162fc25aac27b205902662ec8edd015e1c5c4b583ef0e9245bc2f187350e5a02640b6920109de2be4b0d9577227524ee1ee81ca9263) (q (ReplayFast.packedGroup 6 0x11546cb8c651b4a367c6568241226d115677e8faf04ee365c5a78c6519de36146d28d9f01ba09041b2876b02a2363405482972ac50d960259114800f1b7c2c0810b0ef2458c02a8555037a14ec22a966701a203b41b28006876b1fe42dc4007876a001c6398e111c1a29a465c43b5992a3a3473f8a6919b1001e62585d305120ed4003814f18a6342c64c8a69a03602043aad18d0175001e2ad8761000e1d5c3bb87f10176406c66443b58ab634346458ccf029e382a1b2c5550aa24c7c2a5871b280a4c74396836502f629a41da8b088ad3322c88b8cce88ab1b7c2c0810b0ef2458c0de84ad1896127c02a85550b06115467d8c731c223834703814f01b6012caf08faf04ee15a222ac1bd095a312c2aa858308aa325468b8e8d1cfe053c0258463296609dc19783311f5e1d5466c4afb919e1e7cab44455895a06f424f81ab1896155422a814f19c6314c6858d0d16ae108457d876a88ab0a242aa85d301c21154004c5d31ad2322c73a8b570a0e1dac0048afb8fd6538a3bcc0550aa22b442aa810b037a160429d8afb037e57f4b37814f006a318c4018b2b0ef2385470885ed0096080c8de879d0c924b9a595ce971d1a31042f6843f0406107ca2e879c8ef357f43bc4afb95a2127c0df8803abfa59bc0a780352cea318c40187791c2a17b457d48039d2e3a342f688028ef30a2437184551d05015608581ab021606f42c185810a76015469286df1dfa458c5958c611aaa3394419878b0f1e233c3bc87f718b63014b1a84ad09aa35f480d8d7e98b74a9424f966701da44246524b2b9aae319406e8b4f18ca33bc6d98833028e0a243c5878f1656017c467846f1b4a4a94a788d9e80ab1b7c2c0810b213e458c29d8f6f01a2036c0708c050a5a316462d84d5095a040c637805518d93dbe08581bd0dbe160484f91631edd44963ce879f0f12233c892812ca13f3744070960e9edf14ec7b78c59147a31727b7cf6f0a7628f40a482010f3a1e244198ce29edf042c68c881d20e6127c78fceb50b71374677e853b13ce5a0c51ec149020656924a6d5cb106613f48eb493f8bda489243ec83318064a92439c103244118ce69e873b108a24fc4c387d31299146e43e863310e5100e7b78f1c863b1c34a73410b985e042a179ce1b1922344c6b78dd11c7653346fc410b8806146c24482f30dbe100c28d8f1f0912042c29d936100ee05b40b08675083628f4925831d1eb93c7e08584030a360f441ee83db26c201dc0b3816103863adc74082531a9e386c6488d131ba20b2411f451bacd2100c242859302d605840b3853b1b5e344c70d925d01c23c7a201c10b0b06100c61894ee8807100c28d87290836087c2c0858328221ca456ec53b1995146e56e966888070f6c20183ff15ba1c6c085853b2cd230c46d7851b233a48ec84f879d0f12497668988331a9d311e0718c4696e73e645b94773829e1dca3d9c14f0f6548561f193dca3f3055c97951a18da24e528bec6a924b9305e1ee8c1696ff01145bf514f83c2541a899d2152b99420e0a395b8a0170a649444fa7891e50f27d1c6cf29b53a5614b93829b3b199c6ce4495892a402a58cc485163136862ef91f8867b1b4419e4d838d6e3e9a283c0db0a0d04d607281348ee7036c3b94ca98d423e8a56ecc2f0b06160408586df1d6e2b740278555195203b426d8faf2cce2e7c1ed83d11e52541c24f82771862386c71d8d131d1235bc6c18151006a06cc64880dd254a1dac3e6914f2b9e3a8c14c8dd099532b742aa855102164c7c0bd4add9d6e1c6c2c0810b0dbe0f6c1e88ca9009a03b426d84d909aa599c5cf856d0e1614cc91d95051b06100c56e4d8381da106c0e184b70635332e6a78e3b02962d32654c53b147b28f40d781b31d8d28f666a8d4f147a36bc0d391111add3216ad78e62885344cc010939282f7160ca77410b821605b421481a302f606e465493610b2612142408c84995310a408581af03460dcc2c08729282659a41ff8b9f01da4472642c4c12cf910a6085816d08524d842c984852cd110a60858429009a16043948b9f01da59a2214c10b081a042c21481a714d30ffc88e442994d230147348c911a2636bc70d842919a929a61ff810a8853053c74a410b821606e408581b3190a29a4214853b1b5e344c6b796690a36124c0809361040205843ce94a31a9d32166548a6902161b7c1e38485241213542c9814502d6386c6d78e3b1cfa3a2464280e1050e118c22a4ca9821606cc2148fef14d3042c0d985830b02042c29d8a691952039c20d81ed19b659a4a088b4c995310a49458a6988521c6c2c0810b0dbe14ec61484b70bbe29a4026808909aa106c0f68cdb0ada58dc385902724fa08cc5a64a698dbe160408585df241203cc2c18429078e07dc027855500fa09dc5348c85199632a2534ca69213e1e745618d6f22123352665c04b008a332a654cced1b1632a46c18d9b1b42054406b91149fdf177c8d081f69c27343c718811f2acd146e07080e31c250b967f782e4821745f40d78c2f0a3610a40bd810b1b5e318cb3e917d02ce4d8438d848925ae40ac94790832ac2080c3cf88cf192235bcad992a4a51f059c9b0871b0a8e30c49474d458096351228dc10b22fa059c26084c509021f8c2c9871b0a354c7e349869d09e94c56289807c821745f424281670b261c6c0d783db0836) (ReplayFast.packedGroup 6 0x1a2c24280f90ba7589c2e9467587a20f6c0038161009e121481f8fb7001210042078f2902c2013c7cd8295090a03e4b1386df2066459c24681c3015a12dc9048c870aaa15442ab854b223a51ec26d958d063a08e434f8f148013001c8198401081e0cac1e383db07ba002433a84f70ade1a2e2dd85df0d4a1cec425884d0fde1d6c37485f10d82260233ac6df090a459c25684b301f207e42e9844f2c4e47b4147858328ce515c33a86251309174e0fc903309ee0cac7ae86a50e76212c3f786e906cb1b0435f898a8013001c24281bd0802103c20580f9009e05847cd962704ee00246ab8cef1b1a365481d8d7a80131b7c003848522ce127c205840122c612b40de855502c2013c77080f92c4e3e6c13b8c4b06ca124c00485d300963e2406d8c5d18a6320463c903b18d50d962aa8161090a458c2568c4b092632547468e7f01b60d922b6c0db01aa30fa2b4c46f08d23962197d5350b71042e90a83e91235001e0858007036e0cbc0d5803b0a762dd45c88a3d16b10cbe003832f2aee042c0db86df090a458c02080391f321a4434c85512b0a06f48cd849f17a630e45c88b39181e038459185d3029e41aa199c7030e1e1c442d883330b710cbe08581ab065d0ece26c902286671c0c34c870f0e121a242b681bd037e54d426a9022865f1b7c08580070c2a47fc244957b2822184c3488ad322aa06f40df8bdf177e2ea45ba8b392afe2f1a103c7030d221a64387869b0e121a24a5281bd037e06dc1ee83d10bbe403c99881391e91001e08581b7000d05ee80a82f905fa32ca0bbce011a6233ecae08e04800f042c0d58006814b1a2c34e84c2800f042c0df810b1e3e001c052936102da12240bb923f076505de0038207014b042c0df810b03560292060c0ed2ccd02960bb849f018232dc060817b0aaa042c0de8551000e1ca42c18489180a127c0278569095a124caf080a506620cbc19940a59896156c1008f890f3e233c43e84631992029464445698926127c07d87f90ad2504403e88030532227c249855b180a384c3bcc4651f11030600380c102f607b43bc487d9ad24a946454803850e576a3fcce151aba387449f8c728ef31ca420d417b821606ac0bd45f5934e53d2052c79d0f3e2b0c46780a4847f08fc10045038bda080a1d9c49f19b614ec1d98d8518ca03741bd43b3876634c46398d5d01b628f21d9c0e10766090410043b381c2338468c8c5915f64a92120c79d0f1220cc0969125020631120bdc0c102f6001a11fc79d0f3e1e24467823f25fa449464e423f98a620cc62c417b821606f40df817b28b616e20bdc72919b6160c29d849f02f61de466d848901da5044b36915d01c2525c100879d0f3e1e2446788331a324a9462c417b98c605ec1bd82010f3a1e7c3c488cf047e33848928c52847f20cc68c932918b1030608581ab018105ee6318d491b4e28f46b540c1818205de78f810a8183030400384890b0605ec0bb804f262905de060817b000e1b7c244810b035606f48b1849f0b063ebc394817682f7042c06086df000e12248b181bd03561ca414c8293047e05ec5e08b7716762f845d58fd1178d08fe00386df0182042c2449163037a06ac259849f0e52336c3bc80730e521c6c26c84db09aa15b4385831b08350306003823f01821b7c244867121ae09042a6945886f733bc6328d5710fa3492120c4890b06013403e810b037e40ccafb83db07ba0f44643423f800e030408581bf00e608fc2a8855509da1234275918b0dba4114968423f800e042c1498729037a59b40038293047e1534694810b037a1ca414c81bf18c606acb2e8cdb113e09dc1ed8f890a0624ba11fc007021606fc631829303561ca4b2e81bd19b60a6444f80c10e36470c11f8d1b12ad08fe003810b037e06f4394829918c60a4c0d5965d19b6227c13b83db1b9e24ba11bd33f0a9a4faa060c0070cce1ca42c18489021606f40df81ab01823ebc24f851300fa013c0bbccdb0ef1030608581bf0d6a001c3298667093e1234261861f087603042a8855509d61a4c0bd40c1821606ac0df81bd000e1ca466d8779018233bc6328d752ac608fc69240c1800e042c0df85830912013403e95f7018205dc00384890b06013403e80c1021606fcafb8c63035606f4394871b0a76384c11b854704822c145bb8b3b129a2d6a120d033177a1c541d983fd083508de38d84eb0ada1a5c389902704e608e20bbc04d021606fc63181ab037a001c39484890a7615342a484e702ee2ddc10692c116b505de38d871506f63a9c1d983dd0639001e003817704821b7c242810b22c648fc84a852d095a312c2c98161028a01dc87492db09ee0f1c2b7853b03563fbc26a80cd046e174c86a960d0bea09cc69494b322c109060bb800702161b7c24290950a5a12b41204779980a57845718cb6848343544c242379c3e354c6d98d1701c242020bbc779000e042c0df8241009e152c2ab855102c206f44a494190b2601ecb3781b71dfa053c0d589e7020259d40418c630b721654a149517046e05dc24d84a10f320e9c74b8e312a8e3a0a3bcc10b037e1de40038949021615440de8ad1093e042c0db853b10063bf23bcc10b037e090222ad2b31971090608581ab036e318c6e84007821606dc00340559066003c3c740078b06160408580550aaa001c1da81bd0dbe3bf48b1849f095a)))) (q (q (ReplayFast.packedGroup 6 0x1c143954949a4161caa293c5270a4201f249fc22f12370a549a54905850a26ca45bcdaf1d3617ac750489fa27e3a6c6b78cd5110f055c43fc0d51aed21f60a494e8909b03cc046484b8d663d8a418c68d0d2a1bea35fc6cf0a221afc7f348038592267a3f1c3ed03f11f0e662846f08c6333233ac0f32bad191e6a38d530c5a34ba311ce8b1d4a18b46fd433782aa1f0c19b45c79a0a364c94e8d3e8767327417d8d2e86f711942358e70868f1b3c27a433382ce5062197c489090a1bf2150c4810b8d06ce020846f08c630320cec62d116d00261e890330012565c0d988310d221a6c344858307ba067433a86f90df619ac7d783230c460dea0cec1b30bbe083c2c080090e1e1a242c1871b12fe191c90d819c84af168c5ec42078b6a3e4a0d9c1b300121a642ea87f88367001c0d983db147506ce1ee80090366102cab841b3a0660024387871b0c261c241ed8e9d040e16043f18615000e0f1c29d9597156e1b140d982a10aa2153412b858d110d095e197803b008200e419981af179a2d4c6048b8b04ae4a5a199d21f0076010401c8bcd16a63024599825708c6406c0a392e8865f1a643848689037a06ac0df83b3065d0a860048c2b0e360024387897f0b021f8c00381bd036e06ac0df83332b0a010401c8bcf174a2cd46058b8d15fe0a040a7804b08c63ea2103c5e10012185400383c72b2e2adc3628207110e3f3c47b42078bbe0024387871b0c261c241ed8e9d000e081c2dc8c2b0b7e2b5a103c009243616043f186910c2a18642c190351d8601f45cf8275040e0a84b25954503720d1cb4546bfa63613ba349c04d00a613b2323c40f08024e6c7d5451b9d12467c6fc4347809e152c2aa81392b1100261e89033001109063678ade8013146c00485830b02090432383468ceb16042c18647869e3eac1a28623917e2184aa48862868f090428d80090b06160443f8faa86830d041a3807c8483146c00485830b0214ec205840f08020d547d59627009e51840d181ab0481146e00485830b02001c55f8a7711ca40fc7db89f32a92271a27dce6b1b2a17b4731442997ae1cea1dac4a50df50dee482920a833b160c36785df120a1be437d866b24163ebc02781f6801340cc1ed8009033a1bf41b58a2b0dfa1ca420d83e10cae0f441ee83db141a268453386c514490dae107886d0d5906ce2df8978833b0f6c0038a2680130f6c2b784f7001206cc17986cf06d64ac4510819d15350dae1da8eb685e70f6c51541b389ee0f6c003856f076a3adc0d98a3b033a28da0d9c007148d00267f38008833b16fc0cbc19d1d82207a004c71b0012065c206872c832f51141e883db000e291c5318196833b16fc2f84197800e0f6c1ee83d1001206741ff83a30b063ebc38d8bfb2476290435a8ec90c4612b4258836b1d2a070c2a790ef004e00ac0fe8196833b1c6c396400987ba0f6c2c1837b001251ac8d986b5091a10a2004c37b0e52160c2c08009033a087c0d981af28220bca004c37b0e520f741ed85830e36001c1e3841b07c213ec00492130a2623947c544fb93f60f8400383c700133adc004437b8e520f741ed85830e36160400383c7096612b40db85b508360f8400492132726008498a40099476291c4e6873b108a3aac95c8a36800f001c00486df081655c41ed8bfe86cb32346d38d0f089638c218bd2fd223e4dba11fc04d2cc108de1c18d008013002411b83dd0dbe001c227840b08020f6c207853b047e44fc1da83171b5e38ec6fc8c9116c20554024827d00660d942a88cca86cb3a4c6d7956109f646f218bc6df089e14ec2ef947b2742070c0f0824199b62d3211fc3dd0dbe001c2278f5d20661004207840b065614ec24f823f062e154466583c7035606f40df8240862f001c205840f08020f7411f9463009a0c5c673956124f6492c23d903f0b062aaa18bc49f0dbe001c2278f5d20660cac1e3853b035606f40df83170483336c1b286bf0d4a25b442588290fde146c373961906f6525c10080350f4209049f68d38862f12342ab81610aaa13ac18b918b13f20d5c06794192426191a11fc3dd0dbe001c205840128c6013406689f928ce164c38d8b20846f08dc0048007081e1004205853b076a08fc2a88e931b5e38ec7348d4f01c6455a11fc3b51f9255844af423787ba001c36f8009091a08dca3389f9081e102c29d86930aa215345f884ef0cea08fc07881bf2c4e332a11fc49f228a32dc0de9685047d1a4e1ee80070dbe0024246823713f2519c2c9871b093e103c1ed840b0a7613b427880530aaa1a4c33a923b2cee336c11f47f98a5e50a23adc0d524451afe6d38d491a562d84a24468baac22aaa11fcc3b047e0dea33ac6950d0e506a319c309062a1a8a2e9c6a51e8a25b2004c6750012174c0d586df000e103c20081a702ce160c34583c707b60f741e8863328cd1a2e29d86be8c671b7c24286dd1d6e40cc29d941d1b7a3a049ad8ec709aa113c86493570c4e18ca2e9c6750ba6001c205868a8d7f1364763468b890a03e4b138adc8ceb00242e986df000e12148b385512392069c24f83d1229e2a022e9c1ab001319d400486df000e1214200840f22ce127c1e383dd0d1606e42e984d91501174e24280f90d16059c2e9468b8dbe12148b3848d0a76070c25b868b28ce35bc6a78c311b5e444493b8cd48d1740cc27b832b0ade) (ReplayFast.packedGroup 6 0x44222b5c0f12ae60232216c38321e9003e617856b085a003c31981c523e21f8c4af46338ad6003c319467f85624eea319c18112bd171e1a289be8ad7003c2e387310ad618ca2e3c42d0b8e3942319c42d27dd171e2e3800f0cfd171e2e3800f085a18cc4af45c78ad610b46d5800f125e08143d088111d32055c0e380b1016a2aac2e394a70af23a44230852c92970d3c2d3456b9426003c398842d1caa003c33f856b1646284c216800f0c661cc65488aad0b862a62319cdab1d32055c1028aab0f420e743e68c171c6e0e5c13e82831bee1ebc6e645c79d3236ac0ab82c10dbe0d3c359944b1c320fc47fc8b21220209ec6fb456b942610b44b98ea0885b003c59585e5085a07148f894c70ad607cc5a789df0e721cc22b5c42d038a47c459a8b2b0bca003c0fa83ed0b8e15ac54289a48ad739346c781570ad5171e59585e5085a07148f881f507da531c0e38b35001e252c20e80f10ad626940918aab0e66482ca01456b9b1e32f406a8b3a885b2cac2f28ae303d22cd47ab8a390c66003c2e389df02fe05f40d0841708320cac07891c5068a127c2b58aab085a2e7c4d284611c9a363caee8e488ad705c427b856a966b2cac2f2800f21c22cd40e38aab169a0e742d382dd235643125a7c4d903e613947308d651cca34fc72e854110192d360078a209677358465e8d771b1d2cd62f28f5714722b8c0f489df0b8f39946c98cc102ae0354a74808118fa06842e346339922353c6d78cd50e9218ca595c5db1647003c4af4a13801e060c4af4731a732063c383871306d2105a216c39d27221cc421649a594260f244d24a85873a2aaa33fca710792270a2b5ca9915222ab45428aa90cfe1b042b54b2196d603849994b0985ba3b6257fc0d52555227e0a6889e80074594a4787570eee000c8834ad380023e2244fc1591a3921f60aa81491a6918ce040887c830f0354a8d400f830e003c8f881c48a373a6c6a785411d11061e45b800f030e179428d81f509b2557a28dd55f030e17941f883ed0b76003c0e381c509a2133426b80f30c6651e425880b50a22143444f840506ae519c14a851b234e2b4c6ef8376913f14340e384b7096203cc0e2841d02ca16ac5cb8f13052e18945594633830e135c26885e503e6003c0e3889f186221343199166909b1bcc1a7884c913f061c00785e5038e13440f9889f0c6630a244fc00f038a10740b281c701e62e5c26b9471113e36ba57dc10324e52b8e0f285e494cb145c28e8f12941b519c09249db82be491a007c00f116d1cc675f94d90e0e1cc2007c1872abe17940f481e509a23a6c7448467001d269e2a0805493030524100463388c2003a2d6d33721bd003e6d78e9b19aa353c744815701aa08042a0800f0f4516ae289850d173d14d629a898c8b4b2994a8e4187830e557a29bd1f103e914d64a083e5129d12be257899309930f244a944af9326042c1e493f713b5062e9fb93db0216254a0c3c9810b4a061c76281c5038e14dc059818b02ca04941cc850d00f9062e7628537038e02b429a8031096e02cc0e28491282e1cdc20e84170c6627e4a338ad30249061e2d289810e6e16b407c8187053622dc26b850d1e26072c90480b5229216ac15a9564830f22dc0c1818b039616b407c832b030e169424884f720ee26042dd84d709a21434257802f15a62b8c20b851b00ee110c9c284c72062519c347830d0472261c26493e3134d146e20b83e101f20cac27b8ee11f6e589c81f863f1ca6146c506959095c7124439b86b51b061a8c09282b528cd2b4e1ad812306ee0a5403e44af8b4a060c2d6849120ee1cdc2d584af15a52b768b2879c95af248c9ed895295a7105c31983fc941b27f450688590fde3e0a28dc51b156d269e4d38abc831716b40c585a520ee260439b9209034216ac0179645116e12dc05a920909ee135c2689149056a08bc119932d0c4a18fc2dd80b50656105c1f08e532b2227f450688590fde2b4c69e86e895a7267c4e349a79a7a35ca2d6c5a50a2614342d681cb030e269c20e45ad916e16944c09209030641dc39b84d70b56452415a948c8b4b16b44c084970b4a071c2d78c290e0a121c395896492af0354a7445a59302125c8518737030e062c4ab88b70832105c2d284d71dc255642d58ad3238a27ec8b882b52c8e3e42569c41708320abc35182e3039604941ce8964946f0cb44fb45ab892e16ac8bf85a52a71282e4cc8a0a92af22dc51b8a690396260483b83fd030e255c851873709a22b4c1868ee1080a55649af87330e4640ba569c41d0b4e45c452789c8950305648434a6981e6594a523c14b1a41255e8518957024a28ee61481ca946f28dc26c88b6946f062c0c38981092e28dc19d86dd055a0c8c51d88b70b4a538473981cb2b4610c46144a3b8dba0ab424b87372372288a51bd07707f928364fe874493f727e48b349cd8a8251224c0d077130110c623f847908612606aaf85111301090e1218376933f0f245064981aabe26040e380f30e6e125c36785af0a6e267c04686f3139a10724cfc6cf092e1acc77d49819302557a135c26b064526064c08187133e273628b851d2042269e0b28f13073204924cfc417133e0d1420e499f83060ff24c5c6f5083926060c18737092e4e041fe944c92ff249c1e4890e92f31b04769495780ea01e40929020929740ac4a58d22929b)) (q (ReplayFast.packedGroup 6 0x2bf4250922496530bc43098bc29373010421986990d120dc42618013245e082c9088b2905e22cc45c38b7915d22e0425082cd13712cc61b88013245e2ca4178869b0e220f0c9088c130416010401c8017073a566c4d28bb116ce2e6c024827923792ca60de801286e3004c0dd8c2e866b010421987030e1e1c24309829706e239da009cc2f1722184c381872b00263f5400b833503522cc402080390d361a2430c81ab05de3fd45e983a52b362efc5ca915f009248749f98a371f110cd66178013066a07045948fd520392ca625a80f30d360e7490183a3074a1a2417588c700310cd61ce92032b36004c598820b0e06184c30a81bf07fe102c39588c720aa1b7c7f38bbf00922f4c5ca8ae7008200e4381870f0e2216e42d89599146e564c19a4ae7802e2df406e8ae89027231c5cf40138416304c009921910262fe402088db284a03f45c48c1e9027345c009c20b1026004c611965103522d32009c39d035606a4009925711b6485c4d2481384161a4434d871110260e742058405078648445738b29167e277c19d89a4968707c4a3e4b25808210cc3448619052e4d2a409cb432b1e304c381872b24220a7c8ff957b218a566c77f920317b62c944094b43802e2e1c0728b7c968307c48e04aef873a4f12105c7030e5e082c38186130d12185439588c71faa3fec82a4a37946e0102105c7030e5e2d4410581a50c21082e5f98b7b16a2179c1ce87030e561a6c38883c3245e0bc40b28c130c2a186479481250076053407e91f31bb22e645e48b6304162bbc3ce84050f122f2caf29069168204ac5a18279070e2e725a1cbb324e62eda5a0cb4104f22d0a5e5c1f512fd2f2602080390eba46f44678b8716ba4b8c5744b99808210cc5c08be315e648945b24b7b96a206ec3084b6396f209e45bd4aef808200e410591bd0f3e2e544678aef179230cc5b14b679702055c5f34b518bce2d445b34013982601045f38be515e6004c5934b899f822cca5a8c6110352179c0209595184d2cfe0208be7164e48a45b248139662010401c8f87237a204c7de8b88964b01045ca8bcb2b062c92588cb3f2b160a045cc414d96a20532022c04b008a2c42609c04108d611b46094b31966249525fcc041183e3054599801315f92fce30881bd0c22179c0df8b678082309c2368041184e306c59c801316052ca60208bf3165248a45b3489f97a6227c5fc4ddf85320dda5e1cb791702292c5744b3fab162f0a0a6cb89029a2cfa6ecc049008e2d0a5cac28104f62e526eac6dd2479374603680670a59373e19785909b9b16240074dbd83d2284a6dad57f1389138627086cf09b24c6c37d4dab9cc617bc733452786a6149a6ccd12f070635a26cbc3831a9d36260a581551a490ed635883b50d4535be35795749adb1c1c8c94d0d851609f41418db4980f0d5434b868f1f56198437b847f287d253e4a0914d129d08ce347823304e925d66868d6f12e926d64da8d6c948f37b4a398d40874f01e403d83a6946f118c2368c06913f28dca1a894690fb227c43e8a471b11363e00380969b0745a4b09471f8e3e585c88142e79242263c1f483e71269064685c81910061084e17382129aff09fc02f4d7d85060a2c6ea4d77806a00e46854d6f9c5235a61c38de49acb038c97b4d618e922d3c6324d0d82963432181c6c9060535564b889e49aa705ec7028ddd05fe32e269bd095109934d62be90129a5b0024809427584ea09b2695c68f1fc934a62f48e168cb3182c45b8aaa84eb196413a4d2188ce11b473a4cb18c6e09ba17cd6411a5a34da173c2f919610b6616c82e70d45045e2998361022d347601890272a29345e0208b3316e248a460f4d0d870625d2675c5531fe5339e238846b1b31339638585628f671ecc9938ce4913f055c44f4ce59b1233360a8815519d5332e32d93a8996b160c2c0807c8cb7196cb2d4cb185fa32c2642d293078530c62f7880c8427376465a40ef87da0ac41e78c85069e30c49dd841504260cbc1d180ee998b14448124a37957e28dc4e54cc18d5e496265ecfab08293296332843c8327176c0c94c9f8d8e1a12642c3cf28950ad699687328327064c7a791ba84d70ad413544578daa115c32d93e48cbb07f492381fa884f1c6432e826925210ce6213833887b30f647db85a698df057c8c94c6d84a2556a630d0cd20e2169c2c38fb698b7178c64f4c45a81a3ccc7d14c4187ea208a61fc6d5275130e6383872e98630fb48458fcb069e0f3c8478419082a1c1c1099335252640641d34c2b9c9e34ec29f8e54981f1b441a292b0981b55e43388eff090e13b225fcbd7097d302e1f690da909f1f6c427896c980b053c48249db83f6276c0fe4bff8d224fcc27a4bf18d9e1a4c5eb92a10dfd2f5e34686950ded2f3e1bc8bab8e0e1cb25d2c6e31d19099e133831e8e0b1c143964b97aaae53225c6cc851c092dae01a909b26f12d3e3a480d319592d3602084332bdd045608a8de89677510c6f182e896570a5c129484d909a2caa4dac9b51aad2cd614387c0909b26bc4264b2b935e36a2330c6630cc201f2117c22f2ae92c8e041808518852c8615c809a95c7144436792af24192a6624194109523394ca848e1a950b0c4c1fe4a3988de118c7424a13868a4cea4dfc0f90dea4372426cdb10bd2369a3cdcddb05ba009c9ad47318dda2132319ce0f0f36) (q (ReplayFast.packedGroup 6 0xf0c01f8fd505de09541be820f12fe2f145cd8b2716920a04473403f80261a2400b87030e56481c397869108221bea00bc20b002e01bc009820702d600fc07b848500fa181c344804108661c0c58c872d2b5a0a4c14c94bb035a066c5f58bcd17ba2ee45d18b3316e20b1c5e3420b80de004c0d880170e220de40da92571432083c4bf8bec840f561c037c013007e03dc409403f985e005c50c8013007e1c0c03788830e5a1044009406f802606d40d8869b0e22184c344861905de081c1bc825900de004c107897e840f1a6c34482ef0e522c9404c403f8e0600fc397406f8e220de492b8b4d008210cc5e28b9b15e62f8c401403f985e004c20887030e56004c0378669002e1a24348870f0d361c4401f819f036228640da82ef169a16e42d88207080e566c3a68321113d00fe1118012802f004c01f816b0012005c30395c6802f1c0c10580170e59081e3818709040d082e01f800900261224a7685ff20c1081e0ee81d9204505360db8012807f561c00bc40d00270bac38180170e5a3f5401f8013008b0134899403f85d61c0c00b872d00261224ab8814d007e0114617403f8e220de41bb8167007d01161758703002e1cb47ea95710d12004c02084330d3201148ef84c3114621240b080ad035258da022c2eb2482081c38180170e5a3f5400986150c32185c105858302ce16e4a85917f0089082e1758703002e1cb400984891f5655c2103c2eb0e06005c3968013091255c42c38faa836701047c7853b2036302200bc017185d029e3008f1e802f005c0a6922f03760bc404c4017873a1a2400982eb05361ca40b68041007210cc34c9241002e029c8ef964d24021214acd8bdb03662c4c7f082071721029e00b82eb029a471400b82eb24820534009829b0e5205b417880f124022f6c0d980a7090a566c5898fe1172200ec10591670dbe0cd2105c5e706e5029e00982eb029a49041788017067644cc026924b2436071200bc2eb24820a6c009872902da0534020803908661a64344801723be48045ed81b30416029c24284b52b362c4c5948fe1040f00ec1b88f88814f004c175829b02da010421986990d12477c90087290e061a4437b83571dca1014ad880a7040e32d4a15420b85d6005c920814d016a0bc204cc61317da2c0c5258ba8802f0bb400982eb053605b400b848501f218040e9801904ad005e17682eb2482053434480130e521a4437b959b080a3f844178b29002e095c7c78ae6802f005c175840500261ca4020843317fa05b401c87030c2a185c2f3857d0b0a17dca85823f17b602644ed820b0292429c58f482f8d221a6c89f83292ac90bb617580130e521a448e682ed0cdb1214300916685db1c0c00982eb0676053492082f103521c4438780a70b7216c489985db24950bae0a6841d073a0534176920305d50bb60a6841d029a1a6c34482ed0cda12d417780130e52231a336c14d083a0bb402084332c9e053400987292aee563c1768b4d0c2616dc2da80ad016606a420c866d0746240465a466d9f1e58dc85383f503e2565c5628c3485d71a6c34482eb0c262fac5e6962d1745095e2dc814d15ce095c0e042ed80261c0c3488689137219b437c872d245e28ec417848518520bb251dc9b90e0619b43968013008200e430a86170bce15f4a8581b317b6566c5d68b91002e46f40a491f116b126e60a6868900261a4441784850cda1be44dc8a3b1372004c381866d0e5a05b4344882f029a1a6434d857d0bfa07140e58a6905d62ffc14b8fae937319b400987030e5a20bc24286890d221be40a6869b0c0230a44dc4ae78c32185c2dc917f038120be33687030e5a1a240a6869b105e26e617788c7964a0bb2417c0130cda1c0c396814d105e0e74901482f8d121a6c175913f226519b60a6923300250dce01d8041007246f41b8c14f02922c7a19ac04100722e8c5998c05185905360a68c2e8417010401c8017029e46f20a6c1bd029900262be8008829b082c381872d002605343008009066a06fc0d584850c02010421986990e1e0dcc26c9429281a16e219ac6010c2618548b7956e829b0534381820b0e5905361058013066a06ac0a643358d22184c34486152b6a0a6437d956e829b082c009814d0c2a185c19a80092a160116022837086e71c0c384858b1f1e0584811437180822e4460d8ba916722dd45ef828317064de219ac14d0026122438185870bee08fc0df80411722306c61a8b1b160611ac2508eb0829b082c00984890d221a2437d8b1123fe0534004858a829b082c33680130c2a185c2be950b2bd206fc0a6420b8356082a176c69b0d120bb43098db48417004c1058601090a00240e9420b80261ca419a86150c2e029c004950b17b606fcacd8fe1029b010401c8b9118362ce45ba8b03029e4b7a053c0130afa17dc83040138026561a022c045105e57a2009c01302ca2bbc6178013014e06ec91781bd0e06184c30a872b118e3f5414f90552b362b9c5e9820b177e2e545328049008200e40278053029a28dc7c48b5d15d2317c7dd42c9873a2692105c04100722f9c5b28b6715e62e6c5e28bb108da0b240248fba814f004c917820b0082185430c861706e2068c08391f306e648640d088db006201fc60a8ba315fa2fac5dc84a1014d0dce00981a506e3004c1b889b92432071c1b98f29029a01045c58c1516e2) (ReplayFast.packedGroup 6 0x24ac55686c11dae270c42391a91549211e4f78aa512562ab43178aa914ae54f442c88290d822aac76b89c3144243046368645108d24ae62d895e91b740cc04b474f812e431a317c62f155a24ac4af462f9556288446d839d07b625b42d3821f0d5a1d3c399916f0c5d25b65558a5707ca0cac1a2834f13de270c36483c92a7e3f8c5708f3b13062a9a495c5e31881216e36f87d3841e2c9a24dc52f09363d1a33ec67d0fa6550a317c32f0c5d21062c080090b0632f23f1c14b26060e42122c35b04891f5e3d793688f770e741a8474f8e360e74862872d0b06482a3a0cf7b07f91bfe2bd857f1f550c8e69583228d0b12245eb92a08b670584474858f2a5e12245eb459b8d9e13c2245c41715f210721ecc6fd259610721d8c5c31255030e37f8741164e030a1d6c41d0e525a0a061c7410e9e1bfc10b85f70b6e16cc3a083b10f76161c2c2857d01860eb45518a7b151e28ac4fb848b07b21b0c4e583c91fda52d43eb43ad8d820eb45358a6d12fa29ba1d6c6c10d4a0f94a9e8ed710b221547a987d50eb225b43f1859b075a1a144db83d914351f8e4e083d9143d1eee3dd8a5e8187161c2be83f1018619723ddc57d0d82294452a897d14a50ec62be8abf14b62a7c53b8a9515160f942e183b1206e05c440d8eb910b654943a3474195ca16cc2db86ff042e15f43a089672a62255412c895c8e831bfc4b140c38b0a40140618b9e8dff1d0432b872b0c0216142c386fe8e831cac2fb85870b0a15f43008fab0dfe1ca4392841d1062006ca4583d1279654ba37bc6af0cc21bda395c217079e14642e7906c8d573d84a9580308cff14a434486172916048c7d543cf842e0f3c4208964879f085c42083ce8b8f267c4d043cf842e52e410b83cf0bf21b446608960879f0f3c1fe8b1112510f3e10b851922f6171c1e785b3246e2a6a1e7c3d1042e16dc33f42c7858e06a41e7467f8b7648dc35583e10cfe2a1a355c419082e0d541d2920b1fb61a3c57487070e5519fe48e89670d923de43a3421796363ab433f82170b662a7a33fc21716362c9c2d9867f0d8229545378aa11dae270450f8a9b218a1c1c825467f8b662a8a30ac1810fc60f441f68edf18164ffa28ad1f106f1085e58d8515164e16dc55f8a5b151629dc55e848b0d560f9410b8a7713e6289c15390cd07b62adc2d3832b0f75145658d85b70c2a085e1f885d1042e3ae4a0e860f03561454953937f067e2c4a30acb2715de29e435285d10c1e13dc56086c112e21d0442c88550fde1d64374861514520cac1e3867f08392bbe5778a1b0ba22c5c3074aef89162c9c2e890570c1e1ccc27b8b170c8a2bbc7be8a2295df1a945778a2b12e25442577ca7b15de29b2593c73903020f449cc83ed1dbe3e5c20b84190e0e1c4c1b0956506d2070258dc96515ca2c6a592c3dd19b92c7e0c2962a96372c6c2d9895c963716cc2db896712aa258c12c89652a62432c4944b1787b60e74b0f85a70e66048c7704b1187b6567a581c71b204e204a57ec1711efd0ad615a841c908314644204af3ab9631ca577d5251e7d0d461a7835095d3101420583bc876b1b74597401380260ed2573c0131ad92b8e0098cea85b3004c16c4ad5802631ba2b5c0130ad529a60098de28e63004c39846bf80261afa525c0132ae5212e009884a8ceb004c33a431d80260c7218dc013063528ee00995529473004cb2c4a3780265a0216bc01305ad28660098f0e8623004c188408d8026023250ac0132475276e0098cf09373004c5d7490580262e12480c013174d12a600984a8918f004c5de48a780264c6a265c0130995228e00993cc913f004ca774851802643ba19ec013067921260098f5a906f004c9c0482f80264c8a409c0132119200e00992768e2b004c89d4711802649f21b4c01306d11c3e00992ee8e13004c8ec47038026464237dc01324c11b5e00991988d4f004c8c446a38026465a04ac01301291a6e0098f1a8a9f004c2a7469980261a8a348c0130e291a261cc839b1f6119fe1cc839b145d138600986cf0d1e1a8427044ef8d1e1a5c37b44e189c213ba30cc4972791185e1e690a08c2b43b45464191a3d206421e7cfcb069e0f3c1588c850839184e360885112d909d650782748b6334d46964433972e13b21b9cae30df908260a48208846753cc1194371813a2d3a19ac0d32ba501be03d806e864303845dd42f18c025712176c159199909ae36b826a85d711b451c42c7879e19fa117c2d3045d09667bc8f66844f089c1bc42578d4e20da11ac1571429085601a92de841700dc48242078b6e2cb20d9c2872af9053610c82148133038466340758e0e08d2037c07515a901161419438808303e42428fac807f122491f403b82a22daa00bc1bf0839004e00986131565004e03780130082066400b803f008a181c027803b00a601340d987e716e24c1458b4041802e010421980450d1201bc033806d007e004c30380992976014c02781b30fe655b45a98b330efe4d9c5ee4099807e004c022860700de005c027806d035a53b429d8b5324ce2cca022c03f008a005a037c013002e06c43888613029a01bc1bc88a680df053400981b508221a2400b806b0d36184c30c82ef04aa026201fc017007e013c02995c925ca235a01fc0170e061cac0298a37009e00ec03580130d361c4430986890c3206dc0cf81b1036a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24bc2f48e1b1c2e06d42aa8c731c224ca497c849f0bf104464088cfb039a357470181011c0a0eac08881d51972375c04292792211044620a8e05039a05740588bd5027643ec0878111077e1a4438f89b90aae24f46948e1c9387380c484c1b71c35212e4848e149023083c86145f9a78638322fac55709af152c1b440b19c3602c4408433d8516017a058c5f9016235740ff85f51a623ecc02781610e5502c62fc851f03fe17d4698804f0bce2f5426b922718e6244c05880ab138632e406782ad067a058410b85191062212a19ec5f90a3e179c26b922718e6270c65c81bb19f6244c05880ab019e06fc5ea833d1636180470a80e327ad270e2fc851f0bce135c9138c73037633ec06a93d689af17e42fa8d3109ae16dc16089310bce4f5a498c0db01aa31cc89f8cb88bf317d469885e70bf207846ae893119f6270c0df8c731433036c9eb49c38bea34c42fc81ed12bf07fc20c49318bea34c42fc81ed03fe24060de84188bf307fc2fa8d31009e32e42fc8d5d12be240470a86010e5524060dd8c730bea34c479481bd010a24042fb8e1d188e055419a89311c01240627b8c7303fe17d4698804f0bce385c10b8157252a1bf49128901149d257e65c85f91aba03542f38cfb029e4bd22fcc1ff0bea34c40d5895e8beb088c70d89c31c2a180470b85f91c3a14fc6c285e70bea27be0d281bb15e635724e1c9c31c3606ec63989c30446361407181491c36179c101879d0f3e1e244678a19258a028c706849f259238445108e1d171e27ba510ce1b034a17dc6ae8afb1c2d286670d808313df06946ae49c38446361407185e7253a33ea4d0c1a91ab9267e0db8e02930b442465c4983833233ea2fac2050bea33ea4bbc4d5197120461118d8488ab055c63980db04061e84408932f1c221e7456184e508a9257e0f1841892630dd4527490989aa3842482c9770f39240e07180d51c2a3ebc65c443ba6b210ea480c49f0942443c706484988ca5882423ccfb01b6205a41bc1ab08391a5607180d51c2a136465c451f8292053c69884d7a18633ea21dc54b0d210b660d48e1a84df12c423f93a5096211fc2238bd501e612c423f843b10960abc16b8db9106e51c4160944f0cc609bc6ee8acd0f4e2b0c16c8f8b2c06013c65c8d31245633ec0d681a11b0a3574269c0d522110b665ea80f3096211fc21d821b17aa0b5c6dc82d928e20b042698cfb245634c40af898a89a72f5416c947102ca262a21dc08d0d5e4d721f9d24b099e20dc89f43d781fe451ca7542478372107210ec21d28d62a64641421d84fa0a2c6be91ed1bf9015602a8848830b09f413f8e3e80ab0f5c158882b030a091c01780b50d721a5402a85b70a3d015635c83d7030a461c0c08f710e7224148f482b1105608b41238231005e02d402a918b227a4ebc5748733130901567b882b115d20fbc2048f710dda1a541eb82b110560a5405a86b90e723c3428684d709a619c402a844326d501561eb82b110563dc414a80f900fa05140c09181016a127c16081a5095a01540b0821c840f324c1038c64843b257c65b85ad1926081e2f58c8e80ab03e403e81450e7205bc1f989690a7632dc2d68749188632246298c9518b2322c2378054830b3dc41eb9181016a1ae40c282b10e72444c6548a19040e087419d81810312241450780310876130c2638847034a067c8478ae907de10ec35c84c70986127c15882c10e723b24770849509ae05144b48f6902de0fce1f98c6918ae313c9168c7687e70fcc2d68caa908f1c4c2698fa6843b3dc40c2833b28ca02d41eb82b12226081c50c86b90e723b7c7679053081210140e381c1024a4e8403c8c39043a12b478691e6843b1ae48c5843b00624c3c480884d12bd06161b0818520a5081e1eb8ca91e5e0ac44158f71052a02d410385b7043a52dc0e3843b163d1ef636a8f5d0d323d5461e466b8bee1caa2c1c6f50c2108861108fd6822f061408b42218b9619a42c1866b044215f4a5c45838afa172c4234547a0ca151c7c0866b0e3a02cc7e345479f02197c2db8ee286f7089420e834506a60d543de423f8a96152429885330a5e151c38585810e36160c11f857d0a7613ac350848d1d4e16e47498e1b1d1239f46a78d4506f6039480d80390fe61fa4467890304ee01940a3814b1a2638ec1cf93a09207160c00485812c062a449298c90915b017410148a99dde08b479593e4904f0eac0ba47d782060e1c09543f585fa569a1f9c3f3093e445a1f9c7090cd90d461fa840506a20fcc38b90330fae0d3c4b143f387ea25921a8c3f512ca40cc1a8840508020fd41f98409115222b43958826915b161c04b85851f56258a454d03306a210141fa924d22de3b74b3c862112c122267258e550bda3642442ccb3070a3272381c7031f69209e15a86108faf025c39747bd9f8e1cac15a90108d8f1cac3054631851e1f5a1a8c3f507de219c202840107ea0fcc204893110ca1b4c0368631079222b444483511e824304481463190c60f2438b82a7110a0984363892b0f7a209c57b8630910b1b4c4548885218e0d4446d890892630fd41f9832b130624c4431498387ea2192498c6d315c221d2356c6ad126125b639586089257105c20e83e11ff9211e02790168c5f257c3178a7127822882248c5110d6212448e386730d7e411c2ea8f328c5f28843178aa914ae) (ReplayFast.packedGroup 6 0x14fc0bb4173919e1d9440a8c7325fa32e40ed8172843b385405885ed0bde387470b854d22dd077e25a84b91c2a3594706417783be381201ec017026200f46c2815502ee31cc1378e1d0a0e135470a85ed244a128410e45079b0a020c4ab8cb884df09bc0bb8c73007a361400b827709aa07bc70a8d3110924bc2137c03d1b0a04c40aa8cb9039f21fc6c24177807a3614098838d04ee09bc70d81bb039e33eca8d817701aa07cc65c426f826200f46c2826f1a62073c70d426f9c3a00f46c28171002e09dc09381f709aa38542f68fcd043b4b24706403d826204443f98d31007a32e40ed8e05085a1e2c3bf876502e631cc0d6821c82e738140888d310106209c4e1403d826220546398e1b036233ec6c09378802f005c6c2803d102a31ca01ece1b02e6357404180330262384400b8d85022234c4081826f0f1e1e2c3b2814b007a141c0698cb903b63814413899e8a0f012c13b807300f602c402f8f871c3e119c23184651c2e383470a94050cc614b2137c1111a62052c216812d1c0a150c0efc1df1c39005e708804b026209dc0aa801718e600cc06d826f0ef23852137c07b00d601cc03b82770262384401e801718e6036c019804b016214b41378e1f0cc2141c23384631c2e5014706450781b600cca7e426f8262055402582772125073e0aa81bf0376380c67d951b01aa24c465c82c103da1f7470240179c3607fc098838d002d05ce70d826f007a384403b80b1035231cc0b98d85039e119c23184691c2e383470f94190cce50120b9cc731a6202c406d85071c3a07ac0b983728a0f036c698854306e6079c65c92b30eee1e34a7a81a519f50dce0988d31071a45aca24426f822204c41c6917484c7012c01c8463237900f601e8e1a82e714ec2a0916f1c2d00f6708804b026209dc01e8c730066098c6c281111a62052c0b98e151c4611947c38757039e1e3c5618d5d26ee040c65c842d03b638120b9c13104c636140888d31029600f463980331c2212b470684630842073c6ae810304de034c65c81dd1c3a150c0b9426f88c6012c13b80b11f0e1e3c939812d1c2e14ec8b741cf82620444698814b071a09dc0e781d1197245ac069916516fd098e01e8c730066127c708804b026209dc0aa80db04c638542568e0d08c6141c6ae81a5259a33ea131c0db0066384402584650a0e45e46ae8ac325d64acc2f68811197100f624f8e11026212d425c8e151c1a00f41378d84807b38442108131022234c40a582631bae07740e78e1d007a3572137c15501c6098e13b8e32826301dc039807b1c023c1c14f8ddd1c3e083c6c2813104c609bc3278e110ee2127c70d84b906e638323b8ce15053e098c14b8db900e601ec03b8f071bba386c13b81a91aba1dc40a781bb19f51dc6071803700921d743ab87a915864ddc65c913f05822b32327ce01053e04c413182971b7200dc039807b00ee3c1c6ee8049041e36141378e1501c609dc32780b1237a17b42f78e1d1c2e15340e9464f8292055c0a78d311c2e33ec08291f486e710843cb928084df3804098807b0162083c6c2826f22c6386a1a5c1a11ab909be14f826300e6387c13b86df1fce1b3c1a59653126244fc6ae8cb922121ddc3fa864e84cb02c490486cf04dd098e70f80b108e611bc2348e151c1a3844904842506e508ae06d82772bc504c6700829f1c3e04c423784691c1a3844212829f052e01ec9ab413184ee380414f807300f601dc7838ddd00920a5c6dc8037041e361463980db02623e246c280610292055c0a78d311c2e33ec5a381051aba47c48fa853b1c224744132877108a104c61078d8518e60a5c6dc803700e601ec03b8f071bba08ac14f8e1f04ee38141318cb9026234c40f08d5d0fae1ec40a78cfb04ca1dac3d5823c8faf11cc234884a8f63036c6ee80491f1104c613b807300f601dc783829f052e36e46ee822b006e083c6c28c731c0a098c65c80db1c3e05241c387b11c2e49bc3c781310fae14fc6ae881183d238723d8c1491c0a31cc06d829f1c3e01cc03d80771e0e377414b827701621ec467d890504011ec66dc8037009202c45ea8b691c1a11bc7c3875d0f1e1ea43eb93491aba068c527426598e6491452781bd1c35098e06d8ddd0092387c04082ff250e1ddc3d8826304ca0e1c31591d11a622c3470b815729511fce0888d31020603fc4c18d5c8bf3449c3f9411182ba083c7d9820f022238544088cfb0bf2054c0a88e171c02121449745f9902233ec6ae8101041e044470a85f91c022424497cd5d081a380c77983ab080e044470a80f702ba013c03e83990276043c1df8926921333ec23f84791c1a384438fd15b023917e64088cfb1aba040410781111c2a17e423084851212385a2fccd5d0bf21df43f881111c2a03dc0ae804f016201f438f8e0d125e45bc29d8555127b406c708492f8e3e38346ae881119f604041078e1708da242687d853b0aed20560da8e1a8e3f05740888e15041e386c256843f005a04ea2fcc811043b4de467d4111921204440eb881119f607fc40a8e01039a35749bc90fb0bf2154470b855d1c22119c0a88e1b0096013c0ae813b005a0094b2287830eda087c0da8c7301be020c0508b6b258a0b0410e8e0c8bf3387402788110222075c0ae8cfb03fe205470081cd1aba4de409d802d004a591487d853b0f061db43be87f10162)) (q (ReplayFast.packedGroup 6 0x6ec00b8173218634c4081851f18e6082483981311c2e05cc0b380b103c2488470a853b2b8d08263c4826e83c331cc00b886d10d602c431781e11972156c0988e1702e6059c28f81ff09ee13e427e80fb0456258c197807c83c305cc0988e17002e147c05881e11c2a386c31781bb18e641cc24f84fd0942258c70686fd0666197ca0241e18262385c0b38171002e02c47d784d91c3a386c178916f0c5e3ce475a89670b7e25720b9d51b19f504f625a83f322c504c60b98cfb027a3574098869527ae17bc70a813d1aba05cc67d81310d2a082209ec2d90696078409e8e1483c3078409885ef12be2d1c22a8d30827b04c40b98cfb027a0dcc9338d3086e7005c82f413d802e14ec09e8d3109a21504708417382e6386c0f081ff03760dcc20e81e1002e0dd41748a4f12250dce0dd8c7302621a540f08e03002e147c0b881ff04021e7c46792450582293c20e8b2b230e25fa1a5c1e1112d09be3ce8f1c84cb041482e41e18a0e0782104c2090261078663980db15d635740988e1b037a33ec0f085ef1c2a0826946877d158613644c241cfa31e4422098c017026214ec70e853f1a624e2c2f581ff039e31cc0f08d5d027a20dc70d41cf9c3a17ac00b851f026214ec29e8e11039e080c3cf877f0a7e34c49c58cfb05b24a346ae41cf81c603544bb8e14826338742f580171c36147c01e81311a62073c1048d5d0352211c6394209802e147c01e81311a62073c67d8101041201747df4209802e147c01e81311a62073c9eb8cfa83c3286467d41cf802e430a098c9ef085900f63c98789100e1e744568574802f073c65c803d1c2a135400b8e1703c234c40e78cb9041235740f48e1d0a7e083c6c285eb026231cc06d83731c2108260e78cb9007a38541078d85026231cc06d80171c2e078469881490206135470895a124e500f600b8e1703c234c40e78cb9041e36141048d5d186200f4b114209802e385c238820f1b0a17bc0988c7301b6078469881cf197207a470e853f046904c610480171c2e083c6c281e11a62052413787890f3a04c40e78cb904de1e3c3fb826509aa24f4706426f83c234c41078d85106621cc1a58cfa8413078469880171c2e073cb128cb88263385407192d4802f083c6c280171c2a0784698814902621e7c07182008263386c13781bb04de233c0e78cb90412083c6c280171c2a17b470e81f31c0a07a46ae80e303c234c40588bd52c1658fc098426f8efe073c65c8209041e361400b8e150bda38740f48d5d251a33ea00bc1e11a62073c65c801704dd08260f08d31039e32e400b82091c2a09be7d7816702da33ec700826f1616381426a883303e638442a18e1c84df07846988cfb01fe38043c5877f24a108261078d8503c234c40a480e307f633ec13781e11a620fec67d80ff041e361407181cf1972193c0f38e05041238040b684f31c3a052405885431c22080c23d89048c9f13cc70e81e11a620fec67d8035041e36140718149008e02c46ae937b171e4b043d08e110a7611ec0e98e0127da496c70f8f011bb913ce1fd8cfb041e361407181cf197207a49eb8d5c87f7083c6c280e303c234c40a481cf197202c45ea84f31c3a07a40f98d5d1c0a040c1048e0116d2080c3cf88cf07f6582a279c1cf197213cc6ae81a3146913ce0b3820f1b0a07846988149016213cc63995cb244a14ec25093191c1913ce0f08d31039e32e41078d85002e039cb019201090238447068543254613cc43941e1839e32e410781ed03c233ec4808e1a8a9b14f411a41e1839e32e40f78e1d041e36140f0854d0c9e385c2f582048c9f083c6c2801702c2240a2a6c1e1041e559c6c241e1841e36140e78cb903c23c846ae4507837e386a26bc1ed0831073e0e78d5d09ae078c6988e1b034a33ec07f820f1b0a0354a8c44d7841e073c6ae8aeb083112e6ad08832885b20cc67d41cf841e36140e78d310807052443f41cf8806083c6c28bd5020a073c0ab81551c2e38049ac84d728a9073e10781ce86db0db4348440399f6083c0c38d8486e7119c11a4247870a08760a4910a83a332e426891091bae3852098cb691c0100f629f85e91019005e00b8111048d005e00b94530261005e10e8cfb0262005c70b8159007a35740e881e303d6079c6c28d311c3a32e429f85eb01aa09be7e194f4843b00f40b9cd5d034a386a00bc03d1aba04c400b8c730336069ca404017802e04c40b985551a62091c0a5821c848f34c401e8d5d02620e340e8819922d64adc67d421d802e05cc2aa853b007a35746c280db06e6079c6088cb882e702c48b7403d82e600f46c281111a6208740bbc1b11c3500f601e849f026207fc0aa8177080631ca0bbc17302620e340bb8d31048e08760588cfb22de077e29d926682ef05cc00b80b10aaa45ba0b9c03d093e04c413b8e1702b205cc69881111b0a077c63981771c35077e08884031b0905de24f84b5097206ec70a8e0d19f6038c7048be882e704c470b8159007a127c13b804702e636140bb88cf16ae31cc10e878f03be386a10ec03d093e04c470b81731b0a05dc4678b5718e6040c00b838d016243d41c28ddd05261ccc555821d096a386a0bbc131007a127c0b98d850206011c0ac82770f1647e421690f51c3a38141c281f31bba32e4149828d01aa387c6dc8475006e1d720b9c10302b205cc3c5812d085a) (q (ReplayFast.packedGroup 6 0x1a7444f4233a1d212247ae82930e421b549ef91bf04664d8403e834b0e5200242a587130e1614ec11f80f90a263ebc07992b526720bbc6d185b906ee285476342338a9646fc803816d02ce05ac11990d70b721a2a119d0070a661c2c8748f5d0e421b549ef91bf0a760fcc8e586ef0dea08cc1a38f6104d6262c2dc841b063207dc0d38ec686330f443a042338e220c6411943f38e1643a47ae86d50cee428c24686b509ea1a6418c87bc847f08fc27643afa1d212247ae82930e421b549ef857d208215fc8738a2f00fa13ac276930b0d1a031c3d7862883b744fc0ed81e703810e5607980b686e74efc84c4371a3461a42134d4231eba117422b82692c0e04dc803435d809a014c34990631ba10d2e22e907a854b0a941e4884f075d0c8624b81830bb619ba170d0c303910b661e4899a84f3085c304426f802e40c46ba42419b56365211ec0cd0bbe0fdc17091e90322116465342098e06155c85341d1879a0d64b3f41b7803612442f24177815a2c82001c04701b2000a097c47b0bee450a054c35d06f1007608285f5027d006600c8cbf025e06dc65d4019803232b400e81b519a9007600c8cad003a06c466a401d9886326400e804f193a01446598c9902ee32bc00c8cad025e32ec010802300d601b489c87830eda082412a84410582127c05480dd03a1082664c804f193a44e43c18051196605dc657812f1976051c00c8cad00a6333c2ad861f19b209fc234934103a3104400b4177859a48aa00eccc9009e32740a380ff00a61c7c6674019878e014c66780511966013c64e802100d607fc0a4801d003232bc1299003058208246218749282632640e581d11992108411e827f04f64d0c66c8017093e12846688177137e1804669423d80a6333c6648463009e45dc64e41d180a6333c0288cb30ab6187c66c827f08d23c4424f81d08413007400c8caf00d600841298051196602d416e801704f60384104804f193a05240298ccf0ab600d40e88cc908c63e220e8c02300da10fa00cc01d009e32740a48053199e0144659806900d600dc13c801919920744a098c99245644e41608783258e2bc466841d180a232cc00e804f193a310c166922b041100660288cb304f200dc0278c9d0292014c667855b08c600646218749059a1d7491588cf1932335492281a51941006600c8c99003a504a00cc051196609e401b804f193a05240298ccf00d2019c035806d245644e4160878300322bc41208cd0803b0144659804f193a01a4033806b00da074464c823d0e920384b008017003a32bc91582c10482006200ec01d1bb6090625a8cd4847b013c64e81d1193244e43c187ed006a05240298ccf00a232cc0118d7f19b208f4657913d086e332211ec04f193a074464c91390f061eb4028823d196507460278c9d029204bc65d8053199e0144659802300da0dd465781d10456310c16695a9112a1eac231876b19924b84054422b837633520e8c1ff0e9203840d08017009e04bc65d8051196632742028cc328c20e1c43241b7881a32b40978cbb00a232cc0278c9d07fe102c6618321002d04be028804f193a2214115812f036e3262097c22b00a2013c4428cb304fa32740a5812f035a06846568ca1257621ca097cc430066014c6678023025e0dc4120846908c63364664913d03a232ba120c051009e2214659827d193a052c2ad8f26825f08ac028804f110a32740a581af033232fc6508b23020604bc3c8878b0fa21d947828827002e1024661422b809e32740298ccf00d201b429d85410a86334c66b95bb009e32740288885196609f40a5822b0f9e0e52115c053199e33442328051009e221442f8c9d0a86335c2a08cd3196609f40a5855b15e23e1c65685ff116a141427f88b9048222ba104d413193107460288cb304f2013c64e814b110a08f43d487cb071d06de87c908282ef121c13b817704f632ec00b80f9162632742a0848701f22c4c9338c9c82ef119c13e855b06e24ef46564173884200e4025828500ca1f94a7184fd0415044629d85888163012482640179c36005c6c281111a6202c470b82090a8238441158e1d033e06dc0da8d5d1c0631cc04181770eea1d94413817282ef13940e84173802e36140cf8d5d02e633ec3bf937902ed08260b98cfb002e361408882091a6108ae0b98cfb0162385c00b8d85022234c429f820990661e2c70d877f0eca067c0db81b51aba380c639808326f2209c0bbcef31c0105ce00b81771b0902c61048e011c36005c6c281111a6206c467d922d1bba014405880f7090a05ca058ce1b002e36140da8c73033e357404181b119f606dc1048e0126f21e0c3b681111a62499c29d80b1245a37743c287d10296385471192c52652490c706849f072e293c964910f04ee22a2058c0171b0a05ac0589419253e5822104c0171b0a386c0da8c73033e357404181b71c06044469881b119f6051c77988270f321e048944173802e36140b5807d04ee044469880b1028e164c5cf8e0102634b749b340179c3604c463980db02e635740d28cfb002e4aac69841318262386a05fd30d017d04c60b989a0802f04c470b801717aa08240988e1702c202c455585932a2612148a8420982c2227a0f0c1311c2e005c0588bd503c105ce0988e17002e02c45ea817303c3038c06d80d51c2a31cc65c8485027a386a0b9ce1b02e6) (ReplayFast.packedGroup 6 0x67400c806711b10066029801f0c5e000447580bf09ee065c76085730ffa207c41a85f3007e006425684b311c6238428886c51d92239432286a50dc9006600f800111d602fc27b804d0032255c43f80811da6128c36288d0807f18bc00084f7003e065c2b7803e80cf0134027886d041e060c2ed81f680a7235c021c053009e09ac2b28001009a019c2f382230c0221b41d781f7117e05c4021406780a6013c135856500d201b4177862f04d6007c026804f00ce083c1d781f7273605c41f083f121760d2a033c053009e09ac2b2856f003e000427b8067009a01b415582a90a5a123427a86bd04ad0aa600f82ab00a6013c13585650ade000427b80511eba1c742f88ebb05510aae2df88708553007c00084f71f2a23d441088d084d7177c436425f809a013c13542579daa1cfa0cec5c10b7e23ba05fc6d500a60144867408791b201ae108886c8087007c026804f003236bc6a780d50292080c3ce8ac3017e4592010c1a12875007e00f802111d9008e6f383851c4100865728c5b10f1007e4768001003e1444029804d0b3a16e4021401f80a601342ce90330db2010c3698735000201a4033801f004601ac036852d22c60d7425284ad0966178c7c785390d32021c01095f10339008639a801f00421c5c98e874d076e30e4314836706c50676043800100ce01b486a852c810f0004033806d0a5a127c035867111ca3e3c437804d0032014c02787b70066034c97e876b11c6014c028804f1fe2191c79a843705d619249a64043a066010c62d886e808714ec7c7803f80a6013c28d40038b920842000c3f7065200fc00086930b7621dc48683af041e51841f988c902e223dc40c8f9f1171000619483f7007e1a4c2dd890d00a201341f08877075e083c1f888c9113222e43648747157a216442a87bf0faa3fb400c83c71156095c00080030b4d00fe026804f00320674021808704be34946a49601161e2b0c3ce8201040a2074b4281570bce0ffc2028d4b2d060eb401f425f833a010c043804d0032014c027825f0552548489083f111223e3c83342a980a60144026804f10c6375420284bb10c9097eb008c971301021e0298051009a083c2048dd510c5010e0ce83f70d2616ec026801900d2019c029805100d601b412b80011be237cc021887b041e07ac6bd84031ab5010e06c84650d860f84a8e885910aa1efc4148003002e0bdc37186e1203e3abc21180870eaa1132001c3e1065610241808d7b05520fea000c257009a00640298051009e0bec00b8409080a00046d28da709763634232827d0296000a000c04d0032014c0219601029208044ab879d0002459412f83851f1238bc2328e3084af013400c805300a2010c0278d491a5e351c1d980d908ca005c20484051a4a34e4b42827d15a6255a0cec04d003201440278257085a06746a082ff1a5d095e1a383f70d26013400c832900d2019c029805100d601b443d889d075e54842ed86c302f6232c47e88fb002e0a9c12b8357222e235405a8c8105fe31aa0cec42d033a2194028805307d237b413088750daa190c38c8878833b1b040268019009e0ebc107946102e2067415588be833b0ca4035834700ce0134028842d02f6005c1ab83dd041e105c02991212a420ebc00c806900da110445f85910e520f9c61f8af51cbe06746f64441809a0064029805108820bfc1f38df11bea1504460444180a601346ca8e5f1cce58044e6442d8d820d1c0268019009e218c1d7820f111a51840b8888b05570f9441c8d411b2a0aac1fdc14912ad0fde1948053009a13b421683fb0bba025c3178053009e1b642f183f710de21a427e8e831a921504747443780a601440278e8d1e6a1504323442d8d26178c43b43fb8b9e1a4a1a3c053009a5852194c3fb065210b41a390011046178c43c434780d2019c029804d00d601b4a648753068e0ebc43d886307d221921a3c04d00a653243a98497068e10dc465888d0d92219c890897d118110de026805329921d4c47683e707ca222a216c32907f610b4029804d0e3a532446a8753111e0f9c43483af117910b61fd88230e3a178c434432987f610b480086d300a210dc194890b113642b445d443780a6013435094c8885b23b41fd86df00a6008c026806d0032398c72f8465085a341c220849f086e10fc72d442d87f6398c0298e5f08ca013400c80d900a237b40278d410dbe01a4033804300d601b401a8c25028e44e4735877d0f062b0c4028d7f1f0e442428585091cda09ec6b39043093e005c73486eb0b4610b466088f08883036428487ff10022b0c467910925fa359c0d08c80886f128473481bb19010fee029804d07f616ec27643fb87f623b402680530d9e0d4450843fb87f623aa216c8f91f3a234a1fdc71d00a629fc02684332992197c24b88cd11e63de47ca88e287ef014c0268ade87e7083c0c19460875f0134027820f07da55721a5c8c311664c34449434791f6230c1f388928653014402686d106510c661ee93ce85df2f642c9426b83ee21ba108c04d009e08447f4423f838e52140e542338e421b547ae90e927be0a4c24482330afe0ebc517807d1ffe13ac0758830846708cca50816121d24d8439086d527be43a42448f5d052608cca50816100fa195c1a5823f0a263ebc75e919b263e125424c86d704121a8c1b8803106be368211fc4eb271a)))) (q (q (ReplayFast.packedGroup 6 0x3842f382630292053c69d82651a050ab689f82ad17de1c42356d13f17de1ab2355cbef01c6038406a8e4b1c0632fc355913f0d5b0b5417187108d57038c72584b51ca51a766c88e2102aa00d43b087a102c2260469d43119c422fbc13e82870516379c70183111cad1a6e025855b09ca391a349c0df01a61a4a34ac0e301aa1a4e72584d9197d1a360d88e528c3b0b7c30e8ff48d172b648944689873252241bb44358842118c21a467f890e144c01f4677895a085c8b34671893e402a337c6df214519ae9a891f08c0f121430394ec862344f401683108ccf4bfc2c5450381c6140a331c4852269026e576809a8b8b1c6c1ce85c50e5d198642c8f668cb7177c22e83f7271a09a2006c047050648d489c876f0f060034af34191831e06422d5c739105e0aec15e81810a221b3c35885df010e3e8c2d5863906c204e47c68bd128190dae1b5956a87630ec449645fb8b7e18ba2f1c5fb0bc50c8ea1b87150389031e1d6851d018e468478083228c9f176479c46478daa533a055c029004a02ac0cb46218d361c540e045bd8a1202fa282c5e7158a2b6c2de8ace87cf1a6c092431b81da0c6a151c2a3151e316c4aa42a394362a1c15189eb01de1b0485b91a914d626dc76b8a508547286c1518a8d0e3228fc5288a1b054603bc7b28a8d10b21fbc8be89b718da2a1a151ca1b151203bc54383e714d61b041e989b705460cb4528826107d23cb47b243e781de1b041f38a67143626dc28286450c41141654490bf14a103be54680ef1516089406194b112a903be4aa850515122a34545864711022a3c3628a5107da03bc4db864f1592286a327c62f06f616e42df8fcf1cd23dcc1e383e902e24fa44f5464794d625545468a1b0a0a2a2454594fb151e1b141078a510f763b5c4db4621a1822a1a304c51910a514165458505151917fe11286fd0c220d541a980668a0b29fc9648fd3150d0dee1bd83db143d0dee304862114de17fc5508a1f06f6141454f8225129514161bd864f13da1b243108a6f054e17fc52a8a1f15420e741f28f3d10b21efc11185050c8e24aa1bdc62114de17fc52a8a1f15420e741f289c106f654fc54f87db10ba3cf2327c62114de17fc50f8aa1073a0ceca4546499a5614b4ab546218c42287a323c261153918a628b803e8c430d649cc895c8c132a8c62d895c8bff2574317860907e217fc55089ed10b255243f78a1f1382083c3dd8a9f0c422a0c8d893c7153518861358a9a8c1325745508a1f073a182431089c1079250846078a9a8c43305c4ae46099542295450f839d07ca27b436495491eca51444e08859078e1efc3f7820f0f76104c54f832b0c621a943738f3b0c8a098461f8a9c8bff0fc44f68f6514a9172e2e5823388ba08ca2fac6970d1e03b404a45f386aa0eb22f8c16108050dc634d9400800300041b8432180020c8213cc00104f10dee000837a8bc7000433545dd800225b22e7c0010d8d08f6000823c8b93000435640558002015224dc00109350f3e00083ce8b8b000442045ab80021aaa2cec0011605166600086f68aff0004344457380021bfa10bc001042d1596000872a8a7b000433f40c38002030a0c8c0010321010600080408a67000460345278002149a296c00124d114960008dcc8a3f0004665451b8002196a284c0011969141e0008d1c832700040c940ef800203ba282c00118c113fe000946889f3000453244f3800216aa251c0011291003e000800e868300041a0449980025912248c0012ced089e000822688ab0004653444d800228ba112c0010449110600091dc886f0004afa442d8002276a211c0011801100e0008f9a87f7000456343f780022d7a1f9c00111050ede0008b1887670004af643af8002483a1d6c00124150d9e00091fa86c7000486c435d800242421a5c0010c410536000814c868f00048ea43298002474a17bc001239d0926000824885df000429242eb80023d42155c0011f610aa60008ca884d700048d2425f80023eb2108c00122fd06760008ee0832f00048a040bf80023b42043c001204d01f6000903e80db0004814406b80023eda034c0012021019e0008fc680a700047d5405180023aa2027c0011e990136000866e808700047894031800200c201fc00100f9007e0008b9e8033352c69285ef1a91000e3668698800300640008519003e013c00c8877000623da00fc043003e00fc00084f700a20134360873f10aa1f543528d7306560c7c1f883eb00a6219c432953f10c1014e00084f7003e00fc3528d730656010c028804d0dba5272027c043003e00fc00084f700a20134027806707e20c7c19586a51ae5013e02180190446014c1f885d12735010e027804300cf0064000850f0a3200fc00f887704b221a2027c0430032013c0b893d510e1013e0218019009e51d443840538032000428c8876809f007c00c834b0b8a021a021c0190446007c026804f075e174410881f702e20d2c00c82230ba24e6c1f0804d009e07dc0b883af0002143c029801f0fb2010c44788bd104a22ba021c019044617449cd83e1009a013c0fb817100021464029803f003e09642cc8898807f00641118043003e16ec01f85c304be21bc0b88181273623041f888b1261a224201fc5bb0032088c00f804d009e00fc43883af03ee4e6c0b883f1069500fe2dd806b0033010c00f80670c5e) (ReplayFast.packedGroup 6 0x14ec43981bb0f1631ec4678b57093e029a05dcd911caa02ec72980151a76052402381a51ac606ec63d803301b6572c1018b8f24da14ec3d087a31c8e039c3b08167002a34ec0238bef11be008c72b828b168a38846e081018e1e45c2073c1670046395c23784731c8a33f47254023802a34ec9658f01004502ee00a8c2b1c9e364400a8d3b029200f44398d63003b0694729401581ce005405d801d0202183c3174101803a00540738119017618ba00ec0bb003a00546c891f12c5e340c08d8d628177007400a8d9101ce02ec72a40bd890a2d2a05dc5ed0bd6392c7298e4f02c2198a032c0e30176392a00ec0e71caa00546c8801d1c9e17ac0ae401d8aaa391c2a5855702c2040429d80151b22039c72a8153017a05742f68e4b1ca612142c9813d03ae00742318e45095a16e40c190e4803b012c0b080151b22007472b8729033a3884b358016803b12140258161002a36445f780651c4200740208d03002e0a2496641d781b61aac63d40658516012c00a8d9100ca59ac3f48e0308a203e4b1381d58c5a379a09ec10102c200546c880e71caa05742f68e4b090a164c72985551c8e14ec5f790c324d63ed46b1802d0dae44ac72b8e4508d20704210813d0d56073c65f415d820218ba0a9cbef006a00dc1568d02820300546c881531a06053c07381010c1e15547238e4b0bce14ec23280151b22039c72a85030f4a1e7424f87f125f24b0c722841f2785054e0808e4b01ce005430785551c8e1194025854b0aae3644071860d0bce2fbc08283691e5206ec7108a6918f602f46e080332b01040600a80e7020204663058519042d04063008e52817b058400a8d9117de05540a78e21003a340a05dc0e101b603547018c7b197e143c35640158d1a005405d80e7017a04040e68d628203393c68181530a76392c2388e550bd215d4407877f225102ee00a8e4f02b2358c72981190362340c0a98101023a1e0405d82648233394c0ac8d63017a14ec00a8e4f0362340c080909d005a44ac722846d0aed03f626a8e468177075405d8cbe817b083c87d40bb8eee4aca00ac22317de057407e8015021e076424288510b2500560ec8485118a07346b180fd0aae155429d815d027607540eb8e41086a32fc04280f7090a391c08c80bb002e0bf406b80bd002a1ddc23487811cae14b49bc8e208177391c14d83f31db6589c8f58e211cae379c1c08a06802b00d465f808504ee012c05d81cf0eee00543b081511c420a7c14d82911cae084c3da8de683b307346b180fd0aaa391c29d8e4b08ca07640ea8cbf01b24ddcaf581cf0eea391420f88cf1ca606d463d92ed2785076607380fd0aaa3ed40128e5309da03a40ec4265836a31ea0ecc4ed019e1b74b2a84ea82b3067c72940fd841e429a073c0e703b22ed407e81590d2631ea11ac0d904c506ce26c8e4a81fb03f463d815984ca039a07ec2351c42393c0ac83111ac6039c0ae81d90366391c2ae828125324c2407e8d0309a2392c34584a11c8a1a6c16b8762836708d47108e4f02b2119c019804b03663e1c3c183111ac6039c89484358d1a340a0d9c3111ac6020c11a8e2101ce0574143828b05ae380c72b81b3033a392a1fac4111c050c460e680e6846b039c0ec8bef137106ce6ff8e4481cf36440d982350622393c81280e724ea2d046b18e4109b2055c65f808507ea380c14d80f91626569c17a82ff269e379a073c0e703e2105a073c4351ac638846c882350bce0c448128e4f1ca6039c0ab81b30d2a4e2c68181c1006a136425a855b2cd6380c4df8e5705162db221ac1b303ca3da2188c31103de2ed2188d0eb1ac6364465f8311030e340a19bc4e5197d0c460d991f0846b06cc8f88d910d2a08d468142d79c420a0c1884235902e36420d9cd910d2a14ec2a8855d1c9e391c0ab804b08ce08d4681803505ae0cdc63d81b322e618d2188c3111b8106ce7278467009636440ab85e7204a394c0d984d9099e32fc24f84ad25fa39143b587eb086906ce81284d90365133e7108d03006a393c4df8e57051620f219bc2d71c4208d468180350aa2393c2ae8e4708ce012c6c881570d2a0cdc2f3902509b2394c65f84b50352358cb358e03137e395c99e9304866f340c72784670a76394c7df81010352358a17dc1a91ca50b5e5f785df137108d62af85591b221a545f7810505ae0da411a42d797de00dc156cdc114d23ca211ac15b1c421544727855d1c8e119c0258d9102ae14ec11a966b204a380c0ce8f890516395a140c47104c7134472541b3997e36447108081013a005c0aa80e10402569c3cf82f505f6233c6f380a10f5e293a073c4670bd6391c2688e54818309943568017227e039c04481b309b62fbc26782d71b820a0426a8e4709b239540678d9101c20cdc1568e450182179c131814909ae34ea060c0c10a9a393a19bc0171b22038426c8e5509b60b0436f94710a9a393c9f883371c4115362f584670a990ab607384d92b560ab419cc2170c150ab607395ab0bce02240d980cf0d5a005c6c880e108fe136472a84d51c8e180415681a102ce358c01f843f171e00b469d812503da452a156ca35038906ce89f82ad0d0e1adc26c83391c8a06cc6c88265836a394a0d9c2ad0d5a005c0448f091b820a0489f86b30582136472a80cd09aa391c17a801703663884132862f018217ac7274265802e)) (q (ReplayFast.packedGroup 6 0x4041e08cc31b86066c640938f01a60032060c1cd01d902a608c821b00fa0cfc05d80fd081e03d420884091c52054409680c1145202a46a080df26ce53943c286550fa239b41458396818338a45fd866501820824240920101be22a4313412d8822103c00a8119067e0cecb24897e823302ec20884091c5203f40a880bb081204643d78a0f1b8600ac141909d0262350208cc1511bda037c13e81cd1ace4b749bc40bb881e03d42088409017604640968015027a073484e8025021e033c1df8de51abe32ec1d582ff13c904f62048411081e02ec08c812d1ad234e2096ca0f1dd647a47d0810b82162b5a08cc40f002a0cec19f80bb081e1044204811901520de485096490e0e1b6c09e8d39070e3794a7292cf12a1046605d833b081e104420481190e7a047448791e91eee4d6c0cd8dbf059a31e208cc40f067624cc1fc897e8177103c20884090706046419d80bb025a054c30b91e91eee4d6c0cd890f1a4e0b3462c41538822103c08c81531dd23b9438383791451054e208840f023202ec096833b067e0e0c08e837906fe5924118813d067e1044204912f04e24b3c53c413d87ca5672096c1cd21f602a47bb9039023b249c1f2893282330e041c1840f0822102408c861723d22664507893321e207346974119881e1044204811d07c648547d089171dd6046208ec40f082210244938631023302a489740fd81fa046420883811a0103f667c84091a0e03f42078411025a040408e412d841e02a208ec40f002a03f40e68ce30756104420494f307820dfc10789268233102468341018f5e0cec8f640fd8812341c6708411046d007617c801c81bf037c6a040ed877e0d8484e40e786fe3b6c584825106ad02a686180a92139037e1c28dec8183199439940bb881e0052053c0b505d241fca03847f00d5019626d831a80bf059c9b8401d9bd60be469f83851c49005602f8e4f002a34ec06f8c2b0a82391c19b805f1c9e005469d80df0a82391c6158235002a34ec00e8d0301fe051c08e805f1c9e005469d80df0a82391c06080651c9617a472a8471003a340c0a38035008e2fbc3c18f87014e38841eb827d050e0a2c6e08de71c06395c1168cb109c6187426e83070d31029e00a8d3b008e00746818035028e017c72780651c9611c43c18f8701be1504723853b018240942088017051209ec0738e5680cb019465f805f1c9e005469d801d1a06029c05d89a71c8d02ee02f80151a76007468184d11856499a053c0c100be393c00e8d03002a34ec2b8926680cb030402f8e4f00ca39542f48e4b014e119c07e40a780be393c06080651caa17a472580ed0bd6364400a8c2b1a76007468180ff028e00d402384d51c8e040480d8e45014e02ea080c0151a76007468180ff028e17e2053c47f0259019602f8e4f014e030402f84e51c8e136472590251ca607740cf80e900be393c00a8d3b0a8200746818147006a011c6b181b518f6040409e807b0906046472b80cf004e01943ab87f104da0754228406580ca0b5a09ec101003a340c00a8d3b11ce04b613b82d702d200fa08cc2f5002a34ec00e8d0301fe051c01a80470906395c09a8e0308220c4c18782d712ea3902080c0151a76007468181471c8a128434540c18182037e00a8d3b003a499c68140c180be393c00a8d3b003a340c07f80471856150472380c12506098a060c0151a76007468180ff028e04743c3880700be393c031857880cb0a241fa405f802a34ec00e8d0301fe008c2f3805f1b2201948f7405f8446008e0118e4b002a34ec00e8d03028e011c060807b08c2120423d84891c8a391c72b8e5300be20cc29d858901be04040cf8d63036a31ec10a828504fe37044548de68203008c6c88e571c8e391472580151a7600746818147006a011c0808de71152370414281730d75040601a804704fe4b3202fce571c96005469d801d1a06051c01a878f0f121e7406f805f067a0a247108e030822559c6c840df81c6037c1328d908183005469d801d1a0603040ef94ec8183008c7258d9101c60402011c0151a76007468181470046358c729811903fe070425a80c110fe32fa08ccd91002a34ec00e8d0324ce14ec303402382b2008c29d80151a76007468180ff028e04b43c4879d1b220becab48c7a8047008c3038d910d2a040600a8d3b003a4aac68140239ca606a463d8e55033e040472393251c8a06a463d8d9101b6121400e8d03002a34ec33181d30232395c01192b68233388400e8d03002a34ec023846f05161a72080cd91002a34ec00e8d0301fe150c91087890f3a55a2073cf011bcd02ee3ab8789166d0076346801c814f11c40d9401d814e005469d8d910176393c00e8d6301ce179c03292c10a82391c2f184d10c21039e6c880a7017600746b18e53037631ec3178e4f204a005469d80e70a82134472340e781b6005451e8d3a8177029c05d85f71ca502ee0b380151a7636440a480bb1ca606940dd8d6318f6036cae582030a761e7c98c8663119e39146198e4a8177394c6c881d702ce029c00a8d3b0292011c5f7812f1c8e02ec2c593190b12198c23084891c8a392c72b803902e6370408094471c4102ee6c880151a7606946b181490a7621cc3c581bb119e31ec0418b572232127c2ca85b8814f364400a8d3b1caa02ec2f385ed0bd6392c7298e4f090a06940b3858b1ac6) (q (ReplayFast.packedGroup 6 0x4040df81bd02261ccc2f9816f01fa07bc08f4113868a0d3c022809f020200a428881bf091a044ca064109813e04241e8810082130d4c07a8045001a0d5403480ed003602ee0db8672816303fc8c24045813e00a4006835506a601a4076834f068a006c0588045265a1cc405d87050e6601e40a28161027a59542dc81590e123d2ca7981890216042420088ff28f9042664d8c4b02d250a4268812b021215b47c485690f86304463f41099b76343471340458162027c014800d06aa0d4c03480ed069e0d14195810900a617cc230870517ae1ccc277900d240212042dc8a7f1fa609cc12d9105175608e4108812f080206fc1b2961902f206140ec8d7b1b2a09bc6ab8d8d19de0e0402241d989263e220c2c04b009237c20bccc83030a3792097c09f00d205a408083c328f90426058802901ea00341aa835300d203b41a7834500f216e4084812f080251f40c6918703820d1c136913f277216847ec9631299105661299031005e10fc7e9412f80d205a41e88345069e042404f8c8682170f840b483d10216264c56b89192a9224d2084c029001a0d541a9806901da027c08084010b72060c08485db03f104ae6c38d7919d248b468f4109801a0d541a9806901da00a42dc8161025d02c61a98069069e0d14058932d1fba02ea058c09f005200341aa835300d203b40de810101ea06942dc816928fa0d1c8c3834504da0ea42ca81bb23e2006c05886f10be605640a28167187618bc00c946d136a040c31981790f321d943c6879f025626041c28ca281633f74277812502120f0a04fc02906a601a4058809f07b6048c0d28169017617cca3e84ef20a1027e1a98069069e0f6c04f40b187b600341aa835300d203b401480f50161075e107861482b313a40ac40ab87be02aa0eac0e103c106e60178646836717b43b9419f851a22a20cdc423284d062634f85f482e71c345734169882a003420b415da3fa30320acc0eb1475054e38995f8809f013c21641518a8e52ba058c34f06a6027c1aa80b10b723e0409183ac8163176c058812fa62e3d2a080c069001a105c1f6802906aa0d4c07680f5068a0d3c08081f30bb616e408fc01b17421ac4288882f091a2294a6493d908bd04664428cba820301a4006802906aa0d4c07680f5068a0d3c080811901630d541a9800d082e1b3cb2a92a1007e059c058898b0a221c147a585b8816359541f6834f0b36076c05880fc82330ad4426410180d2003420b83ed069e0d541a980ed134a005207ecba1188902c6367801b068a0d3c1aa80b11fb203f435380ad1f023e8c88d82be81fb1b3c1a78731295900a6006835500d203f40148417023208fc08091db038a122c08f81eb2011047e07a8069001a00a407e811906aa0d4c11f810123b60d3c07681b7025e3b647e984b1023d04be006835506a601a407680f5005203f408c823f0202071420b834507fa476c0db83bb1df20d3c058801b04720aa4384811faac218ba080c355069e059c9d0810119e90466034800d00520d541a980fd01da03d400d834f013e059c98c80530be602ec90081011fa61c1451b8bd723564d4c0e3848b2991027eb24865f179d023e38285ae80530d541a7834501ea027c0588fd901fa006c08c80b7227e1cc4014808f2a16532208ccbf509623c94089c6b107b60f4400d86cf1f02330418e937d0d450406358835300a602ec24093b3240902c65078eeb004e2e8405b409f87b6046420080fd001a01a407a83450dbe070cb17812f00f2027c0808eeb162a18ac5d08657088e336c0e180b1023e044c7d28d8b2bf6348a08fcc7d18aa57ec63a41139a6655a4089811f1c71044e3d087f50c9502c666f8ced189a33cc6848d11008e036c105409f81fa04bc08c8069001a03d40e1962f19b60f6c1e88401068a0d3c36f801d05a2503c09e8a031fa640c408986f51a6605444c98c91013e054c7fb80b119fd054e68d8dad1366366a058c09f2ad23fdc3d08e391c56378423780b082a338946c98c7d0896341209ec079087e5014017935b162904be07a80fd023200340e1962f07b610041aa835300d20d1402980bb240212041508a7f1dd6044e00e81128233100407e800d06aa0d4c03480ed01ea0d148f88167263217cc05d920117ae29fc0dc92651dd600741ed8113ab66280a07ec00d06aa0d4c03480ed0e661bd407e40ed80ce0f3c2c1873280d30d4c1aa800d027a03b4033856500d103b61aa801f0cd204f42778bd7074a101420580ed23d20ef41e087070e26044c251900d031200c2076c13d06aa007c33483a5073a101420580f5068a0d3c006815302a20564b2980b7227e0714012813f03ea18bc0768119025e10ca0acc66909de006c4174153803e19a42778bd7074a0e7400d81250e1e00ac0128107105e003c2dc804d0bb604643174151881600340e58355003e19a409e84ef073a102c00d834f001a20bc2dc812d0382060c076413d86aa145c00f40f586a60d5438d850901ea0e94251412d838259440e54119848212bc81240fdaabe18ba07ac35506a6142480940ed92fe2224317400d841e003449b40df926a0f2448840d385b22802060d4d71cd500362048411001a06c410790c31cd2365c71d40bb833a100c39940a99b32291a006c20f01fa103c2088409017602a430b91e9018200547148f311a82291ca798a0f061e) (ReplayFast.packedGroup 6 0x21f407382d9109a0064a3681eb136a2c8c08187e30976255c44242d993f603e424f8357196e09dc3a482010f421f341cb8cbb182231e2073c0f101ce06840dd81f70bbe1492108c017009a1b7c4b28169145218c41f0800d0bce084407880e7034217440fb4211801a079c10884bb14b9084610296850e921e8453e87cd072e0e4413e88851a5e31ac42192d883cf363465d8c7901db5a14608404d85821b7c4b2816907da28a48d3800d28ce27e416581f303ce07b40759499017e0a5410b91ab0e1a0bac10880ed0b1e0ce40268aab0b722134259871082df492c0b742d78802005a168ca2927822592165cc5b12c90aee1ed8a2885730f6c00a42b78536548a158cf530eb210a2156ce2923823502154c4191fd6354a14dc7170e0e4e644b242678d2247dc83c8626835f00a4958416387e2413a043c07d04ce021a080d1f106f201b40b093e2811f14842dc408380a205a40418581003d020e0b481b1035a0ccc260808309120cbcb34808e810706c40d684c102c600fc1d982970dfa59a414d4051843e088c02881af0b12020c39a871702d20e741b840838b12083c0d881af00a2058c0b4839d0e4e0f9c39b916d12d23a82028c1af041e06c40cc808300a243cc4b481008107083c006816301060aa40228dce855306c40d693190552181c26042a9812e599c047d5b312b1020e0cc81b1080e020c2c494ed092e12240474083841e0ff417a8199035a101c00689690bca005c00a8e3d1ae2324c165808316690a6e17495b3149e26ea079c0f3090a007a14cc22301c90a4e27f834f20410a360b38402851312240b6803e850b1cdc1f3411d823a2492140c2890c9909fe071915284df044c2e58f5d21d204dc2ee82930899004e1e6801284cb324c18b8cd684c734f4520404b8096011c2a2425b9cce39ac2f58d94849b316c39a8f81105e14447f3867309c20d541a8847d046205a20dcc719037105de1f2936d1d661d0a064c17f019205da03ac0750c75092e16e92488437088c82d40a78d7202d41ee81c70392086c006821f014e0c6485484c708fe00fc125824d24e107360e682e084ab02a44a040bf807e08c405f42538e36126a127d1a70491090ea8f823a84731f2c1cb423785ba0a5489692490e621c2437984b1127d08d625b84a7016a200c1ab42338e321902109c2d505c60b7437a8487185248247868212845f0d5c417913e845b10ec8f84173829e568492741218242070209ac147026904be4b88d5507d22922076c0cb0a0d02fe1ad8242810f04e436e8455064a15542b082b9017d01b60b9851480d315f42e74013810e01a401080e501da0084043806d1a560d641e1806901ca1ce4555884d00265942043c06d065e01a41ac80211a560f0c37e88310e72021c1bc92cb0a9e2b8ca97408782ce4d840b381a50b1e153c306406d810e048c1168169010e0d641bb835500d242dc010806d078649fc0f7812e845b0d54034808700420d6427f8ae9080a13bc85e8489025f069430880edaabe2aaa043c35906f20df4574839b00db14cc117404d8c16003a010c08700da08b4010835901da3db4119837906fa0e6c1cc857f046a003c0c68ee70786461c3508255009a04bc299944e846b003420386491e3108ce076851d0a2e08cc091803e84670d6434481b106b903b6043806d00420d6429e851d0a22145c076800d046242841bb819902c60f0c01f82992ad508c61cd8399007d03b62dc800e810f0d641f781690ace47841cd862880db14741ac806d0786021c1198688810f08c4314406d84620d6435082bd05620aec043806d01f2085c299803f04aa10c41bb837d0062101408390bc80db08c43478697046a01b41ac82310d1e1a5c15d8235057a01cc1cc8377234e03b40184235890e1be2119c1991dee0a5c1bc40ed807e093c076849484630e6c118422d845a0e84118c123214108b61ce822d00420eb4399422d81ee01a2010c48506b200841bc816d06fa0a5c036c51d007d00861ac816700da00841d7835902ce01b4116956b053e377a116c35907860664344406d842e100a010c02106b21c94ab58231078500860b383b706b201b482982b1004101b6119806d04624142036c35902ce121415e83bb00da08b430386630a460e540e34233a17a08c60cc8068845b059c2c983290b15085e14d92d2842b0a2413d8dfc8427425c7ef4211819a032c15f40138d9e004a105c26d1e560ada104cd4d1bee0e1471b41cd839a430c0e54203831a16e20ffc6b10902122425f41ef82ce014c244835308060d54900843280071cd400141e186a2208a0efc6b128150776014841a83b325bc4c641b7a1660f2a0c4c22501ca14ac294801e82b3089411083a50746056415592cb01c905be99d81c682b30e9415585fe827b180c06140e58aca184202fc05f0e1e2dca06ec0e501ba3232097c723102504ae1f2867c823f3b04422873b0cf219ec79f411388ba08cc9a241098ba2527a080c5e51d4103f63008605042d01362cf804c81eb557c308862e81db1444a0440bb9a4239ec2318e86812b1b3c04a409f873a00a41ed841d02d2448c02282f5013e0ff41ac836b0785027e1ed839d005254b2034c029079a169a022d4fb06962582014c02906a24002014c353001a0d5400d806901da03d402280bb0212011404f802901ea0034034834f068a))))) (q (q (q (ReplayFast.packedGroup 6 0x69c0fe80eb000e0f74317840b089e02a40d59561090a599c047819d091a02442c887050b520a545d592fb034609dcaff966d01ba3fdc06d8973192502ee006840100de07e408e862e80df001c317800d00de02ec08ec1ab116d03de74f85eb1d4902f66c68da9150236ca05dc0bd03565582037c3dd080200340fd806f02c2023c317800d068a00a4200825b07a227a2037c00d080207ec003840b01ee04fc8f8802b146601bc05d811d2bca162c399411d80de0034200811d03f502ee006840103f602ec08ec0cd13f1044e6fd8049022502ee31780070816100400694990b2209dc14a88b7109a06fc33b8207189202ea037c33b00de01aa089ce3d1b6237ec649815504fa00cca5e40f78c5e003402980e98d9e145c342884c81bb241c71e408f819a519a003c62f000e00761ed8928800f0c44200800d003a06ac0df81f9026e001c0148053011e2134a0c81df0b71001e20585b107ba0034200801d035607ec22781f9026e06fc1e88311081616e4003884d040e12b40ce80e909b60372074c033035607ec18580932a6e05e405d40dd909a129425984d50d321c04672401d801a22dc004840107ba0074ab090af012303e41ab85f1283900760048401001a0d4c00e81f9026e17c49b08bf0803b069c29d840b080202440d5801d1426068c763401d868a00340898eeb0a7600746a78daf1922036ca24409181220d4c014800d035622dc0b083af2ac1024620585b11555020e07c8d36800f001c55e4075a26208e2011c22302d6008c07b8485007e007c85740238106008c2c440518bca25a45684023881a01d4011816b041e003400b808300a20664203838d073a0e8c10f803f240211842408d7701d208cc048818524961a0406e8a0b055a39b45c68d071de2397c0a3862d0501024687d80170dfa0e346a9813501225a0c816838713b903a601f8457214901d6203896b081a020c04b84071f42008c0cc820f001a1bf403a8091a14a354c48f4075a2b212041938097001a014437e8feb24961a040e4894f127606d44ac4023810601440068199080e008c7d086db0e0e1c5c8ac91691b06120420695d102a5008e20680830b120e74011816b041e00340cc840700ea0c7c81e80e9074600fc1da8481036252ac4bf40758106083c39382f502d6003400b805103321bf4203838d052201d410f803f2402067c2409105023a14d409a4075852247a47bb87c506c247cc795820b012201d209ac2ad1cc639b468380470269047608e8b8c82a706c41be408382a60e74041840d041e00340cc8407035a0aa4819818b04290aa61b190bd214a0aa210ac00d0dfa2e3455e41ad8dfa40cc0d68b8d123d06b67378739217a3c641ac854f15c63fac99c4153843e054c1d190ae8107087c041816b02a601ec1d1859282a71424b09408385ea10340cc816b041e003437e8407073a0e6400b808301d200fc9008481236e0ba410a903d035a06c4a55837d167a1c4c1ad8f172b1a054c527807f157a1f04b3a41b1ac3a4e720d6c481036206b41ba82a12b66438c52789bc85d3120463895d11dde3bd40d882e9149e56cc15089bc81070e64206816b041e00340cc8407063e087c90091b70106574214fcd1529ba4ada0dace5b1cd2398c0da84a11901066614f821f051100860108013001a34ac82890850332101c30b43298302302c51441898e520622192d0490aca471218ec3db00520cbc2d3816b0cce172218dcc3909122eaa18cc30d1e46461c1fe43178e8a3de41514311892e1fe2187c51729ed0c1e0e084b5038906f60e58a39038102ee0de81ab0f6607ec26a8185017652f46c68d75230633ba17ccabb05f20bfe1e489c885f327f417c945f28a2265a17cc9b12a92278a170c27d2a5109e60a6800d0ba209e4a3389f90b1e172c628821b05c210042028eed002a0be417f80eb0196526414a8a29234e02fc8d5850685ff174430695212be607dc2ad85530a921164964817f035206940008c4b1876336c06981190976255c10280810f42325463c93ed19190be60f688e92a410b862e8800d04f2519c4fc858f1f9203ac9fc949314510536006802905c20bec20082f90ba205342ee94b1035616cc0fc42fb80520d4c17082fb15560bf61aa86cf001a17442ee868504be05a217dc2e106aa00a4367800d080a0be414c85d128fe1a14a56803f02ce076c0e084ed09e205fc215849914510be60148aaa85c300a428c8aaa84ff260413f879c85b314349f542d1870625142e0893884331b5483a42118b86047a0f2c0291fa6197c80c875f09021cb4295801e80d3086403441b39d6a2a5a026c9c90596013419689ff13c61b0476b82d113c9013616082bb009a07940d986df12ca005c9fc93c129290796202801683670b0415d804d059627a400a8a2907320e6c77986df12ca005c4fc93f92aca526407c8d951cc64e3c6408cc306ea360468381c1036644e473581e51a81039e1658ac0809b1b7c4b282c10d52005c0b4800d07c228a431891a7009a039c0f881e30422173c8fa952109ee03f499681c7038a19ac89684f50d7a1ba441a87b92b6d0846026801505821b7c514800d28ce27e45558593109a22dc4fd80f9265a12d425984ad093e02fc16c8207123632dc0ab82cd1b95039e00b804d05821b7c4b28169145218c4006946713f20b2c1088aab0b26) (ReplayFast.packedGroup 6 0x2160aa8d27195e374c06a80851302371c3ce81071b6e0e148b24107820e4da4139863727421ccc0d2865880cf00e40028af906760b0401e840106a210141bf806707fa05146938caf15fe33da033c15500ce0a0c1c787c90f961e243d4823b0022461487a8ce080cf349c6578cf701aa05ca01cc00506760d440f183fc800b0d3419d834905820d442008405001a019c9e8837723564da41bf83fd0e26048c01f8125027e07b40f880051aae35d46bd8cad159a1e9c56193771b4e17c423c8562800b0d4419d806707fa04940f6855b080a10049e8837f024604fc29d81f106ee0d241a6803f0636118401e9369190600340aa81311f1200e401b80051b8a356465781cf08ee371a098c7492c0206ec2f88658824b0cec033803d080a0d24200936919060b0400681251a4a35d425d814b023904961a4834d00ce1004202837f024600fc230833b007a4da464183770e1a0b040aa80ed006e04740928049070a225485894bd1a92316406a82e305aa1c4408c4125807a019c202834908020cec9b48c83069a0dfc091803f08c234bc5838c6b06fe06ec6fc411d871e1f243e587890f5208ec566801121ea34ba076c1551906349c6ac8db7013b0e1495d824680cf0b0401e8401080a00340768a05013a05040a28d271ab20e146db8401001a1014a43802b005e0d2419d827329e6040c1a7834d007a28a44158067274611146e28039023a016c6be951b130218dc28d8cf70f3a371c0b3878924e6372a08ec103008e05541cb81310f921f3467b87890f4204949d09221040a46548518dcb135e15c408e8cae828b00f40aa834f069a0cec1a482c10802101400682831452019c1cb87cb0f9a1ea43d0823b159a3c74100822901aa038ca438df318d604645e08147046a599a0a0cd251aea12ec0a58283290e08a4121409d807a1004202800d03da3ca404e8d571aea33bc16d8bc704523c8c6bd409d82aa044414183970f961dfc3d4809d047608a4a4341119ab232bc0c38cf681db0cec1a883fc813b08ec566801124a233e201ec405013a31e4088803c810b0354100879d0f12150c4ab800b244100f60768141080a00346c68d5f007a34e40f68cbb01aa02140a289572212124c3bb8ac3020a47c43f3879d23ea14ec1028e2f0bce406c1998e2c828b10146af80ed007a34e40f68cbb001a36344438e34807b10146af80ed001a36340a4803d03e621fc65d403d880a00346c68149024e357c076814107e20fb404e8c7917c238f40fb803d028a1e743c488730a76150c71784d509ce137c7188a4b0bda0534924827922d10516202809d18f22f840068d8d0a0638c471d84b50e6219b201ece3d1b1a052471a91f90bd614fc01e40ed880a00346c680ed013a31e405d8cbb01aa08043ce8ac309a6357c088c1a91c7502ee189924a813b10140a28d3901760274200800d218604440a981c0828b10140068d8d017603b478e879d0f2a0d440888cbb01d62be41898a85019e357c1d4807f02e90446202800d1b1a02ec60880ed8926430cb4240bb880a00346c680db013a100400a83f1028202ec07682051c621e743cf8ac3119e05e416082cd1b7e0a540888145029a2af20a2c2c1080a003436f83c503cd04460f69375197503b620283f1080200540068d8d01b602ec102879f119e05e41668dbf052a0b0407c82fb06ad02ee0a083f107da10140068d8d01b60d4405d8e31028a0d4c0888e3d03e62d0c0f580ec8223179c2f58e3b1c6a0bc42f88d01092634e408884b8828b03e42f381451c7a17ac71d8e3505e21214b338493093e16b416094670b2505160f981eb03e203b665d8d5f2d0a21fa05dcd8d017607cc0f880ed19750506202800d1b1a0fc420080150052050463c80db03020814100814502ae124cb428e3523e2155c4ec80bb076e38c20c0cd8d18f2036c3ce879f1586233c0bc82c1059a519c4fc8dbf052a52649598cba82f3490c0508d5f0102054e57c8cba828310140068d8d028205e40a98d0082f308143cf877f023644e46af81e31a71019e00680670ba2173a0b5c2950495054e0dd8e3a828310140068d8d028238c471d80e3017606a40f981f11abe32ec13f8d388283179c014840517c20fc40a0814788021014006873304260ad20a0c48522c638ea09ac6a10d2e1a3c258856a823b3e248588b61183a0b8c16a88c6821745bc13940dd82d2001c20d40c1841e0fb40148418815302a40c0939927820f441f6835f06c20f0434b81930b72013c52140bb9c7a17b46c640a98bc616dc0eb4007800e02461ed801d805228a2003c01d000e02a405d85bb078e02447b388551ea6176c2dd842906f502462dd8090817702a41e880070b760f1c1ee83db1412285c0bb89aa815300241794091908a3aac7b3400998b6002477489648013316c2008fa106560f1c0048029056e24844a1898915c22542004c2cb18b610047d0840b249a00246c790a71dd60952037c4a92771001e200875100de001c0148964800f01bc00380910c5e102c200800d21ee3da48538141116e213412d90a3037e127c24684b321ca25a41ee810b05ea1b7461b88a704c90246037862f000e102c200800d06560f1c04880a903b217b44b386c10ba502a60608941128a3d6449c40919b2a34946c682d11b6101be05d800700de00a42c4406f81760034200806f03f2)) (q (ReplayFast.packedGroup 6 0x4d4212861b099500e601e8401001a004401d8005003a0174030801318ca03c42308b9302c2553c03e803f00720a746d384731b6500ee0068011080a100401e8005003a0174030801318ca03c42308b9300b200ec25d828f061a283ca798273020e589c92480270d96369c0b3806f19cd00ee2008005002a00ec06983ed124900ee0068011080a10041bb835b290e016425d803a80b300340088405080200f400e805d00c2004c63280f100ae11846ba803723e2056c01f829d1b6602f423485551b49004e6ba8283002a004c11c401d8802005400680111aea101400e837706fe0d6ca438d7b00b212ec86181e303da355c0428c651ac20b349f095a8810b007420284012356003400a803d000a00446ba837f06ee0d6ca4380590976430c0f883f103c6355c0f68cad010a41f46d991f11af60d641a8808f06a6024c2aa8da523d618b417c8a7481270ce455581bb116d023e078801d080a1004006800500220dfc1bb835b290e016425d90c303e20fc40f6815b23e24924187803e810b056c14e819d1b4e298406c93770eea1dec00987fb18ca142c033c6df2491016600e803b802200342008015080a00141bf8d7513620b3463281bb1b5d007601e8401001a00440028351080a0f84195801d135a266c04283a9145200a44d586c10d4a54f47a188590c8a1efc399803b07e2264479d825d04c230fc4d4403b86a2101400683fd06860cfc1868509214e12ea00ec00d002235d42008015059a319416182cf172600141a883e106560f2400e803b07da0fc4ac880d313ca1b247b288590f7e1fbc18180d91b4e1ba49968a171f021cc201dc401002a00340088d75059a31945c98005080a02ec65680d91b4e25fc1f58059020e12ec492401d880200541e4800d002235d41668c65007a0a0c01d88a1003900ee00680111aea100400a82cd18ca00f414183ed0176156c00ecdaf035206ec6ab803b19dd004600e803d00220a0c0aa8201024a1e8200ec401000a0d4420280d101b6019c57c8313003a2a1405d80cf16c2024c26c932d09aa0f0c1a38c932b7a0d645d583b1131d0076033831308020014202808f0c620074227408f80ce07b457c80db01c600f40088283013a023c62c8c6b18ba0e14076409d82aa35246b5809d1be5023e0338005227e0c4c765808903e60fb407180d1080200541a884050656443426a932d260e143c26d850d0a22189431f808f01fa4f441bb80bf0e26563207ed5911346269413185bf0c4635cc522406781aa00f40028405001a3584b008b1d00ce0fc40838cb301fa327408c922d072632643c881a1043a3282083d12d051e53cc384924881fb078c00283f1163a1004115803880cf03540028401002a0d44202806707fa037c4bf830d27a20dfc091813b0231019e0068d61000a580489680d5163a034401e840106a210141f58059193a019c18c8ca119660464076c24707261e42033cb1d07760ee4384837713f2519c4929627023101661f5912d0802430c01c83bb1f661c24a334039801a0c1c0e2873101fa27e48b140138f52233c1668f0301410046002803d08020054202800d0072320c6db801107d60fc41898107195e019c0888d2702b60162008c0391b6e00f46418155000a100400a840500260fb40088d27070a034c1bf80ed071e068457c87cd0e924a12008c013007a05540084013807236dc01e8c83000a0d4400683fd020e0474006801300390476a338111195e03ac57c80cf1ab2009492d813b1a4d044605c80671a4e430c7d9811080cf0e147fb4039807a05540028401051e0c345078039230e2be4657806724923044633406788020c342028631003900e6200830d080a18c401c803d02aa001400a835107c2564400e828f04ba0cac227924906ae32bc63380f901020b146e495a7188e3cda01cc0050802101401c828f061a4da4507802b145200a4098844f249233dc3a48b6f00cd041e06a8107017632ba01ccdb7007a00e41d48155000a0d444d883851a4e047400883fc823b00e41d480050802005420283f1218601661bf897e8073001401e840106a2101400680391b6e26c41c28d2700b20fac1f890c306fe267202cc05907da0f54487405993620e14693815507fa078c0f68d5910fe047201cc405051e1004186936904ba00f40aa8005002a0d441f0800d1362283c02c8cf7133a461c57c8039023904c60148a0c80b306dc4c889ad01fe20fc7b24005807a1004202800d058200141d48059010a04c408e403981aa00e2098c3a9058200541e587670f3e4652092c7cd072d047600a8caf07961f7c3d59373159a08a4a438cb2810b00546ba83cb0fbe1eac9b98acd0452521c6bd4059800a10141f683a9069a0cec160803d080200541a8800d15f2033c05d831900fe320c0428059020e0f2c9da87df2bbe1f343d5838f159a12ec06d8c6a820f35d406d8c66810b02140838d7502aa4aa2083c3cb0fbe1f843d5876d159a028463540858ece0f2a01cc1a104021da4033401183c607b46ac887f195d0016160803d080210140068039000a34946ba814b050605041c787c90f961e243d4823b002243d2033ccaf2b7e319a002c067007a055401c800515f2156c1a6833b06920b042008351080a00341fe81eb010a00dc141810726d2047408c812301aa12f401f410786a20cec1fe81451409) (q (ReplayFast.packedGroup 6 0xde4008833b05ba0ff40e68055286615942dc4011801600647d98071001a430c01e954f05da100401c8005052a00544bf95510e720fac009801106ae035419282010c5e1e745618057006e1c2426692b3040d00de0058401001a001400c954f002a25fc39c83eb00ae073486182951f6601c41ab83250c5e04344268143006d015e0d4805d01e9006600590c3000a100400a8405001a070416e801906f225fc8c3935a8033003400590c30802101400281c105ba006401dcc3912c900e657c80bb0381004e01c800b1f6601c41a883fd18420014aec8f5d00260b740b590092ca5004e200803d001a002c8618cef080a428401a8da90ab60014aec82951ac2073400980bd20620b1c0ae403980160d446108ef92baa157c348403786a20ff42f1965100aa3c2c1ab401982c23ed45fb801c802700d41768d7b017a09f430f80131b3d004601e800500165764659827d001a32b40aa8011163a0a542008351080a00dc86183fd015e3264850935b003200ac7da8cd2806f358402e9600803b00ac9ad4019806a156c5408cd90c3e3324009c46d2471004601e800506761ebc659827d05ba310c0068d61058232b40aa801100ea3262008d0c300170064002801305ba0cec160800d007a362420280111ac2002c63283351959002e16e82c113021e740058c4322ca0e1401b400b8f3e233c3ce87890142002c04090f50f5e0462008c019000a004c16f82dd06760a5401e800d15f2004402d801d01b62d845828c5d00ca07cc3d78c6b070a091c058878918a61e74146820704090076002801305ba0034008961905a60b7c5c987111b4d004657c8019000a004c16e833b058200f4202800d003a00446328d570206490c60190f4803b007462e925b006f1ebc635401d93021e7c467879d0f120284922800b21ea0e143d78d5a8033001400982dd0582003401e8d891a4a316406d82010f3e233c05092450102346457c8c9c802700f400e80371a5e09f4024800d1a4a004c62c80db0066362400282950802005410094bd0f3e11843bf801907da00e46088c9c8073349457c949903e634646a8937919c2059c6a585cf0bd6048c4d24019803a2d6c00c8005052a00e464e80eb06ae033c04a80271add00e6006801d1a4a004c62c803d1b12304201bc0190f5e001200ec019000a1ebc01e803704fa0a2c02d801d0032004c0028dfd18d64cb46f9803919662604040879f119e4b1405186711bdd00e601e803704fa00641458dfd265a37cc5e08063003a004c0028295080a00340758357268e1bac04a86fb022617b40a64037803a0064009800d007a36240028295006e519c4fc83572932034401c8f85130100e66c483850f5e31ac6088cb2806f007402380190026003401e8d89000a0a541aa8037070a1ebc635803301b62604a5e879f08c21dfc01f936719f2059c6fa847108ea37cc9968dfc806f0074009800d007a362401b8d61255900de01e8af9071e1f243e687890f42087478e8c5c803b0064009800d007a36240028295080a004401b80eb15f20d5c6ab8103257a09f400e8da31af500de0068005007a00dc13e87af1af500de0068c650066358401b8da7008e001401e80391b6600ec232846b1b4a367c212913c807700cc7934039801a369c6328d61006600f42398f26806f011c0028295007a003407c932d06ae36cc14580b119de07bc6d484751e4d0066009800d007a36240028401002a101417a83eb07e20c341898037003200446328d7b195a09f41c796050f9100666c480190232037a01bcd891a4a327462c80812b4d006606f95a7070a02046354013801a00f46c48405006e004c17a831506120c3418980390232035400c803b070a498cad38d5b00160684a8c8cf88077156c0068d891a5e352413e8b5b01aa0804ad387a300fe4bdc0378d428033362401d8b5b003100ee1c28bc10033569c03f8674802700dc002803d080a05ac009803b00ae1ebc08c80191f8a017200cc0d50052003400c83851be626043cf877f26ce33e40f780e51bea17bc55540198ab600346c48d2f04fa016400c81ef1a9e33840d4951b1a3101666a486af2c52350c30f8f6a80af00140b58013007600dc01e8057193a2d6c06a805d236a497c697827d2a52003400c81ef1a9e33840d48e792309004e0b580bb03e644fc0098511041a053202bc00502d600dc01e803b00ae022c0d08059265a4c1ca1f4059801a3624b00817313022b7464c405782d6016402e96012446015c0b981ef19c5015e0b5800d00ad0176996823680b32c743ad8b7680af58048da922324be356c4da82e0807700a42008405001a40c476c957503de009c6ed90490376048c55585272abd00de006803d1b1200142028d25002200e40b580370342355c08190f50f221f4401d8da31af609f41c7403b807a0014006801d257900de002816b007a1004202800d006d00e6200801507d60fc406f403799de2c2407f9185003b0a2c13e8db31af6194492f401381e20a5405d822f01120fb4a9b4011abb212ea002c03d08021014006800500222e4c6ba8283003a0174030801318ca00ec67780370072349407f918509760a3c1868a0f29e609cc0839249004e1b2c6d3806f08d6367a01bc00d00221014200803d003a0174030801318ca015c6ba8037172636a405e847108da119c6d38d9f1b4a) (ReplayFast.packedGroup 6 0x664b180190bc200ca00cc03312c600a43178abf0b7e296c01b82b110aa3d947ca801913e500de01b8a7714b600a42df83c700723d9411e89f280730f1c1f691e9031e00a440c8f7902e203bc60583c115621a5c0274037805216fc01b89c7144e296c7cf8f7901de09ac5584037805216fc1e4817714b500ce4b18c5b157e18bc01485950a0a00cc51393c1152a2ac453b80ef023e0f2413589c6806700a4760884521da3de4821873f0d9200cc4eb936314c500ce39f86c907c20f1c55e820f27820e7420989f3067600cc7cf8a76806729341e489b080532af44b187d30052258a017c45b0c8500a60148a5b005e289c8698a9514ee2afc006862f0b8251440bb8ab113e646a44e3402f944e0dec1e3820f030629dc1e489c7282e2ac41b98f4a80530dec4b18abd144e060c129401987ee2ada009c01d0839003691880050939002614d83ef2155000e0198029001a00bc555801900061444aaf400380320014006802f0052001c0098009000600cc1a2835306aa144406e8aab0d620904b2a8f81006e057c0b282e70e7247a441786bf057a116408b8030806f3bfc21b94c92496503200cc02f000e00cc00c8f80805f00dc009c00300661ac41a28355001a004c0038523043616dc3089477019e1ac43678f812a9a46b441d84250ca24eba009c01500660d54002800d078e05a400985230b6e18449d8825e802700141e381690012000c01983450052003455585890a4a16d42f2896904b62134293852102ca0b9c8f480128013000c019834f00520014006954b00124c845558589198a0adc126897e803b00140b44011834a14da001c34f0052000c05480330b6e001c01e8014800700cc1a78345005200e400180070bce148c13c4003800a00cc01481511556000c0b4835306aa00340088042800700cc001802902a22aac006947900720d3c00e802d8b8e005200ec355001a126411880118a4207fcaaf4003805200cc0a8800d28f200e4358834f068a0d4c1aa8005005a00bc21c848f057e014c0018525007607140e5801129060e6c1bf801d07f500460148aab069e0d141a98005001a105cb09955f00222fec384403b8086105a01cc033069e00a4002800d07a247a415b93fd032205449ad91e50b561492019c03b005200cc555805b00b2001401c80330b7217542204039800a024402c8739005200cc01c873d069e003402b9415031a06541df93b90e0e07041b8816880b3017402c803b005200cc55580630bae0182031c05d00b200a401980390e7a024400685db00ad017602e8059006602441a78005001a07ec0fc913f038e07042dc815b020a516c09f405d80b200ec01480331556060c0304059807600a40198aab00720d14002800d00ba016427d405d807600a40198aab00ba01862dc805a80bb00ec0148033155600e41a28005001a016412085d50b1100ee01d851700a5016639e82e68077024400e86ed0de600140068417005200cc55580390e7a0d3c1a2835500f2059414985b90e6e023402c8064806702441a98033003a00ea019c091000a05a41a98355053200640b6920117ae00cc2f1952e806715cc048800502d20d3c014800d238a526c01981ee80af16e4292403b80760aaa01cc03900ae00a45558005264202441a7800d00ba01840318019003a2f5caaa8eb504065944005888880c7018c0148aab00ba0184048800502d24c841a7834506a60d540068241109a175c2d182e721b606541d393b9008604b2031c0291556017439b8091000a05a49908345001a1cc4031812d00cb070412d844103060b9a031c35309f10186048800526420d3c0cd94310016005202ec091000a05a40148aab06aa00342dc82930a2e016a019c091069e0034019405b801a02441a791c52abe55840f78033a27e00ca02bc037007302441aa8005001a00e436780570a3205a417e805b0bc61774342825e80b702441a78345001a4714308816f03dd015e014800d0122162402b85250b722aac1a78355000a05a402d80e9088208c4ac8405b812200140b48029001a162402b85250b721cdc555834f06aa176cb288059048226d41d5805b025a4ee40ca895280b7176c36781650b32261a02cc09106a6003427c87310259015e0148aab01220d54002800d03c205a42ec85b92abe145c149403d93920f2453c403b800a05a41a7800d02ca0c9201cc091002900de2b9800d0c1100ce6de81c6803b00140068041082d00661a98355000a0a240b44013868a0014006835306aa05a412d8b13141e0a7c6a84011802a273c069400b89922452002c0330026002c008800d0802078c00282dd003a04dc0358139052a4ed40e3836f003217c42ab84810af608b445180a50b7100ce0058011000a004c16e81e3001a3ca49da401da3e20702009c00b000a1004202801302c200cc036801d027d00ce0058005052a004c2f8801103da15548904013801a002c00881f10b9e078c1f68005080200540098019134a213479481c1060e1e6a00cc00d001600440f885cf03da156c0028295007a10042028379024647c48658659155606ec041884d040e358401f819d0066118405e94ff01ed004e006800b002207c40f183f107da0014200870d0e0e1c4c087929b14d207040b5805d109a0bea008c00b080a0064aa7803b00160064aa7800d0802430c0028351080a)))) (q (q (ReplayFast.packedGroup 6 0x36bc56a8a1500924414237881d27f50096393801502da12042c580a1017a5012010d355011900560b692cb005a198c00a85892c66237c49d82a30bee179c0b693710046584c1ed803523e258bc09f81c1004a2cf46ed8efd0042046cb3740358bce00d402280051dfa5a0c00b802115a203845c7805c806b06940d480351b4e35246878b61255500d62808035275a4e9c25080ff2a32319201acd9f1a164aac6a14015809e00b409e839d07461c9c0b6802d0cc6008c96581d3090200541ee80350b6a02d435c8aed014a188426191e3085e00e201ac727005a008c2dc873715aa00d4028804d001101460028045008f176c0044035804600541ee841902da00b433187270b721cdc56a92cb2d06011c77e839d00ae59bc0a7803503a6118400483f101a6042c00b8b552965005676e839d0e4e05b4016866300464b2c02885b90e6e015c56a80152cde0154004804d1fd201141ff81da80ab3bf42dc87372ca2167c4f38691132a02dc631951a802b00b402885b90d4a0a8c0b683a31dba480433180970656102c05f839d002a0b24ac884fd1ae616ec30c405183a61204230816d1dba0e74393802d0cc6025c01192cb093e16d402880a507ce2b5402a840b038205c400a9591145a3dfc4d140559dfa59d4b378c632d06053c02385ad277a0cc400b40518b6a008c0d481bb0956014477e966f13ce0754a8d405182da0e8c9008097285602fa016c02d01120e7403c809700464b2c02a885b01560f441b3823f016603cc042808300a100b6044839d00f2017c0e984850542024405a840b0059017e1ce83a30e4e05b401192cb01061614177860d016608fc26284c107ba102c02f80fb038607a408a871505c9022604e8a7900f205b42c782a109024b2c86a80b5138a0f24044409da73e01e40b693550b1e1204a99835915d20242044c16d26aa0244205801480f305b402d93550b120424004405b82da008c1d1839d00b612147d780f30b1608fc2fe83ff0cba002202dc091073a0e8c044809702da008c96580050816100c0588edd00f20cec734805b13bd022615185e71dba02245654091a59659a2041c585003d01e603c8015134a0d7442d805080f302fc05580c680c7115c83d865326024e8a030c06300c101be03c8090809f216c004403d80c6027403c8223007a013c14c80a90106161c03740d79f3e215c3e3885910520f9485f8261276e0e2c1829527071211a409480d7050e002c7af40d58a5e3d2c00440d388ae43a42c540d1a9be0022037c06f07f9033e10b914a8117004c0459058818f0b2400a405b80b60022058c5850e4e124411f40af80624f9c13840aba6c60022054c0b1015d028e36a871920dd023e9fa800880df028c037808e814f316c004409f93d22b043528f3d10b20dec53c8ab913ea0a9c64f8a2905463cf442c87bf105a024e1358ab2811b000c0304075841e0022010cd6b0042005a014c69f005101360c185b8809301240238d2e808b07e4004402192f6018200cc5df2069003600680050012083c1ed85a6801b00241f8804c8017170479e88570f8e216441490bf04c24edc371838b0a823ee2004c9650012003449440098016027c00c800912fe28a448780451dd225ac48b8015065a0b5a00cc00b1452027c02288db013e02340058009249a25ac20380050e2e1cd41ee8371064616e435c80b5164a06f2005c0190152029c0058953079a0082005c3a90152029c001801907b600540058075211202ac04991a9130d024e00a800b00ea000c00b892307fa024c0bd9365083102a6053804512c9029e4b280a70e9e027a053d033013f00644b3408d8032193c4b34019926e027c04683c9003224a448980c70c5e54f442c88550fde1f5405382a323624f1c4b040a78b6a42d4053946f1239023604f812b126d006649b8929011a00644b2408d92c2027c3178929015202344b240a992b6244c2e083c902ed006600c80a8813f24dc06389290c5e251c85b891d0d923d9442c87ef12c20f4c48982f712ca0a8ca61809e818f031c15c8928818f24a431780c70792033a00cc0192195033e49b837b12260f9482182a304d62582063c947125242dc48e8929216e25940e887af2622430c1ac837b0bf60e741e3873d013e3dfc33081710fde436c77391870786001415e859d0bca031c6fb8d4d1c3238dc104827b0296040c95e40c79252027c1ce83c70b72244c4b0917d0c8a093a02cc6df00b1006618e80188183062400c402180420062001c003003102fe36f93f8817b079400c40bb8dbe0ce201ec03d003102c60ac8018815f077400c40a98b8a0062022c0450031027e04f8018809f013c00c40a3818e0062050c547003102761108018807700ec00c40958afe0062049c275003102460d78018811f0d0400c408d9c860062045c32f0031022636f9666810b1b7cab24083a9620062029c05300310206155801880ff3f9c00c401b8036006203cc6cf003101d6359801880df19a400c406d8dbe0d5a034c51d0031019628b801880c7146400c40618dfa006202ecba51d05016e19487d307a2030202ccecd27fa0f440b4820f292a4fe420c405782ca0a12019c5df0065014e00190d0809f00f42ff40438b9a01a201ec225018500ee00183d88073099c73b40378e3616f2019c3f704d100a61b68b3a80332af400c800d144d) (ReplayFast.packedGroup 5 0x1c41d280330a72006c00085d101b9000636a805527ca19143528001208213dc31794bf0b7e004200dc007001e00ac02a81b90b2a00bc03880330a72009c107801b0002143c26a862f03f616fc57e400180aa115c0dc871900c6110c0008055074a02d4033841a8037015422b800703721c64007802b005e01c401980630886165429c83a5041e006c01385bb0ba213443178001016a019c20983c707b63d640288612800302940008a22805f1b5402a8457041e00fc0628513206a196c2dd813f15fa07d2007c6d500aa06e438c86a5041e1b0413680a30c7a4eac322800f0a3e19fc0599035299616ec19586e700231fbc330400f8c72083c0078031019605fc0568b010135003e0be8133008a13940fa4007841e1654360805507e21b7402e8f750192123431785bf00ca003c03b80070e321a943308f7f0fde05c48d794c5026600c4017845b015e013c32289e0800f01747ba862f0b7e1b04032873f10ae202442c87ef001e01dc0b18007065601541d280cd07e2083c3528f7f1ae61b9c0b884f70c8a53143a590fd024e040422485451461003e02e80651eea18bc2df80cd07e2083c02a8069000e0cfc03e8ca50a1a01643a5847b001e00447bf8a2302e20e74113406987e20154034807b08ae413a034c20f00ba01a47ba862f0b7e1b0402a801f29be1cfc1e382b110a901a6059851327a5019606686dd07e2083c2ef90ff03fa40d416c8087007d017602a82a300ba010c032405d85460174032c62f0b7e096202ec0cd07e2083c02a85d10176161c32e40598a1a114c3a54057841e093c21e8249046205f4059812080ab039c5148057152e002402a808f00b21b04550897d12f20844151817127120bfa02bc00900aa023c02c83a9041e1734137805d21c2015a02ec05914ba0bfc0954055801201740c181b300ba18bc02a82a309fa016435280090b823d646b98ab314520f1c17f832b0d6e422402fc2b30641017631780550546002410785b9159636bc3378c191d3617ac12c837a80ab0024107805d288216d415d805480bb18bc02e85bf1541017602e80931451017602c86c113920bfc2c64059801229e405583ed00b100f6053803c80af029c04f4055814e1492007c0a7001d014605389d2809f029ca15404d814e297a024c0a7145501060538ab48073029c4e54035814e29ea016c0a713ed009600483db073a083c0094023873a0f6c12890c11b3a0dfc3328123007e01acaa0402180ca01a4118401b81560f4420980092a7601b200ac01502da4b2c010801525960234012801500361c9c0b680232596121433180410b16005c2f38081073e0a4414b8ea31cfa)) (q (ReplayFast.packedGroup 4 0x154005839d07b60034122805e80170f8400284fd00021a943608055143a170412b85a51e9615bc322894c8003000406a837a800b0014317400780020dea002c001011e0dea000c009000e015400083e107da0014008800f0c5e16fc95f86131efe206c40583c702e2165c341800b002a171c51182b3016a5a1c6ce8b25055e006401b401580aa1c6c002820f073a00348d380b50d72065cb4381c10a6200a2005c6610f7e0f843098055002a012c005839d002d002e02a85c714460864005401787c2184c1e3800500aa00348d380b50d72065c01181b914e627c45578a5911ba035a00ac05515262874011800c8023083c360805505460c5c4be90430b7618bc02180c30b9e36bc00b805b002638ec1e38099025629b2000c007041e015400082a304b216ec2df81d70c5e030c0978e6880031a94003820f0d820154000800f0c5e16fc3308f7f0f7e1fbc0b880110bbe1cfc42a8f530562165c1e3868300160e749e08413025e0cac4ea8645020207d405c80cb2626015c4f8400b8d8228744e88a25140a0fa4130800b06010046007862f0b7e3dfc0b8820f03f60314317805501ba36c4279801f135e160400a400f8ba2540a000c007041e015436a800100e601dc1d184270a3e283c20d4001800e01540dc820f0b2a003c013802b005e) (q (ReplayFast.packedGroup 3 0x28a2003c00300ea0014000948b012a0f6c07280530075000e0008002800b01d400380050575001e0008013000e00140108a28800f0004003800300fe18bcaaf884d008e16e2003c0010006022c002c001004a01bc5114001800e00249e0800b00020014016803507c60132005c001009201541ce83db003a002a002c005000200e41528034801701541ce83db01a1001e0008048800b0004024800100aa008c0204001800e002476582a30016001400086c100aa00241078183001a106419594c1106a1fbc75586612a0216ec50e82eb03f659fc0678a93019a0314128806c801b001400083c707b63d6450e400b8012) (ReplayFast.packedGroup 1 0x75000a0004001801307a200f40038a2880070004002800300c2001c00080050182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33533 : (runProg 6 (evenMask 217) (s33533,get4 s33533 0) p33533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h58 h62 h64 h78 h91 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u62 (R u58 (R u57 Z2947 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2951 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2952 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2953 57) 58) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s33533 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5313 u26 26) u91 91),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1634 96),(R (R Z6626 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2491,(R (R Z7642 u64 64) u128 128),Z2491,Z2491⟩⟩,⟨⟨(R u1 Z176 1),(R Z4125 u26 26),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z982 4),(R Z5585 u60 60),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),(R (R Z6855 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z7821,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4680 u50 50),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1151,Z6022,Z1151,Z1151⟩,⟨Z2046,(R (R Z7127 u64 64) u128 128),Z2046,Z2046⟩,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z628 78),(R Z5041 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1346,Z6310,Z1346,Z1346⟩,⟨Z2276,Z7428,Z2276,Z2276⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z799 78),(R (R (R Z5375 u26 26) u42 42) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u1 Z1663 1),(R Z6676 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u122 122),(R (R Z7696 u64 64) u128 128),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4259 u26 26),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1018,(R (R (R Z5765 u42 42) u60 60) u106 106),Z1018,Z1018⟩,⟨Z1937,(R (R Z6931 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u117 Z2751 117),(R (R (R Z7850 u46 46) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4934 u15 15) u60 60),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1177,Z6110,Z1177,Z1177⟩,⟨Z2068,Z7197,Z2068,Z2068⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5078 u26 26) u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1436,Z6378,Z1436,Z1436⟩,⟨Z2323,(R Z7470 u46 46),Z2323,Z2323⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3866,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z890 u26 26) u50 50),(R (R Z5404 u26 26) u50 50),(R (R Z890 u26 26) u50 50),(R (R Z890 u26 26) u50 50)⟩,⟨Z1761,Z6725,Z1761,Z1761⟩,⟨Z2663,(R (R Z7740 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u103 Z311 103),Z4388,(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1076,(R (R (R Z5787 u42 42) u60 60) u106 106),Z1076,Z1076⟩,⟨Z1972,(R Z7005 u46 46),Z1972,Z1972⟩,(R u53 Z2808 53)⟩,⟨⟨(R Z544 u91 91),(R (R Z4962 u15 15) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1215,Z6178,Z1215,Z1215⟩,⟨Z2198,(R (R Z7264 u64 64) u128 128),Z2198,Z2198⟩,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u78 Z699 78),(R (R Z5149 u42 42) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1497,(R (R Z6448 u64 64) u128 128),Z1497,Z1497⟩,⟨Z2407,(R (R Z7530 u64 64) u128 128),Z2407,Z2407⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4052 u15 15),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z935,(R (R Z5478 u60 60) u91 91),Z935,Z935⟩,⟨Z1818,Z6781,Z1818,Z1818⟩,⟨Z2704,(R Z7783 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4568 u42 42) u50 50) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1116,Z5954,Z1116,Z1116⟩,⟨(R u103 Z2018 103),(R (R Z7052 u64 64) u128 128),(R u103 Z2018 103),(R u103 Z2018 103)⟩,Z2875⟩,⟨⟨(R u68 Z581 68),(R (R (R (R Z5015 u15 15) u42 42) u50 50) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1280 121),Z6242,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z7358 u46 46),Z2235,Z2235⟩,Z3353⟩,⟨⟨Z742,(R Z5217 u91 91),Z742,Z742⟩,⟨Z1553,(R (R Z6532 u64 64) u128 128),Z1553,Z1553⟩,⟨Z2446,(R Z7584 u46 46),Z2446,Z2446⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z783 u15 15) u32 32),(R (R Z5323 u26 26) u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1640 96),(R Z6638 u46 46),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2502,Z7662,Z2502,Z2502⟩⟩,⟨⟨(R u65 Z202 65),(R Z4180 u60 60),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z989 4),(R (R Z5667 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),(R (R Z6862 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4696,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1157,Z6042,Z1157,Z1157⟩,⟨(R Z2053 u39 39),(R Z7148 u46 46),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z633 78),(R (R Z5048 u15 15) u60 60),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1363 u25 25) u59 59),Z6330,(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨(R Z2289 u106 106),Z7439,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R (R (R (R Z5379 u26 26) u42 42) u60 60) u106 106),Z811,Z811⟩,⟨(R u65 Z1694 65),(R (R Z6688 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u122 122),(R (R Z7704 u64 64) u128 128),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4296 u26 26),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u53 Z1039 53),(R (R Z5770 u42 42) u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1957,(R Z6942 u46 46),Z1957,Z1957⟩,(R u53 Z2757 53)⟩,⟨⟨Z503,(R (R (R (R Z4942 u15 15) u26 26) u42 42) u106 106),Z503,Z503⟩,⟨Z1181,Z6134,Z1181,Z1181⟩,⟨Z2073,Z7220,Z2073,Z2073⟩,Z3098⟩,⟨⟨(R u78 Z687 78),(R Z5083 u26 26),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1447,(R (R Z6398 u64 64) u128 128),Z1447,Z1447⟩,⟨Z2342,(R (R Z7482 u64 64) u128 128),Z2342,Z2342⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3875,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z899,(R (R (R Z5421 u42 42) u91 91) u106 106),Z899,Z899⟩,⟨Z1765,Z6734,Z1765,Z1765⟩,⟨Z2673,(R Z7755 u46 46),Z2673,Z2673⟩⟩,⟨⟨Z321,Z4408,Z321,Z321⟩,⟨Z1088,Z5798,Z1088,Z1088⟩,⟨Z1976,(R (R Z7015 u64 64) u128 128),Z1976,Z1976⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z551 4),(R Z4971 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1219 96),Z6194,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2217,(R (R Z7282 u64 64) u128 128),Z2217,Z2217⟩,Z3257⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5154 u42 42) u60 60) u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u62 Z1509 62),Z6470,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2431,(R (R Z7556 u64 64) u128 128),Z2431,Z2431⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4076 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z947,(R (R Z5507 u60 60) u91 91),Z947,Z947⟩,⟨(R u4 Z1828 4),Z6815,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2709,(R (R (R Z7793 u46 46) u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4579 u42 42) u60 60) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1123,Z5970,Z1123,Z1123⟩,⟨(R u103 Z2023 103),Z7073,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z589 68),(R Z5021 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1317,Z6266,Z1317,Z1317⟩,⟨Z2239,(R (R Z7382 u64 64) u128 128),Z2239,Z2239⟩,Z3373⟩,⟨⟨Z746,(R Z5232 u60 60),Z746,Z746⟩,⟨Z1571,Z6552,Z1571,Z1571⟩,⟨Z2459,Z7599,Z2459,Z2459⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z788 78),(R Z5332 u26 26),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u96 Z1649 96),(R (R Z6652 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2506 u128 128),(R (R Z7672 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z4220,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1004 68),(R (R Z5754 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1905 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),(R Z7837 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4906 u15 15) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1162,Z6074,Z1162,Z1162⟩,⟨(R u103 Z2059 103),(R Z7168 u46 46),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2943 121)⟩,⟨⟨Z639,(R Z5057 u26 26),Z639,Z639⟩,⟨(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R Z6346 u64 64) u128 128),(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R (R Z1417 u26 26) u32 32) u60 60)⟩,⟨Z2293,(R (R Z7452 u64 64) u128 128),Z2293,Z2293⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R (R Z5384 u26 26) u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R (R (R Z6700 u46 46) u64 64) u128 128),Z1706,Z1706⟩,⟨(R (R Z2635 u49 49) u59 59),(R (R Z7722 u64 64) u128 128),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4336 u91 91),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u117 Z1058 117),(R (R (R Z5775 u42 42) u50 50) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,Z6961,Z1963,Z1963⟩,(R u117 Z2782 117)⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4946 u15 15) u26 26) u50 50),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1195,Z6150,Z1195,Z1195⟩,⟨(R u121 Z2123 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3102 u122 122)⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5092 u42 42) u91 91) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1473 u25 25) u61 61),Z6410,(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,⟨Z2347,(R (R Z7487 u64 64) u128 128),Z2347,Z2347⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z908,(R (R (R Z5444 u42 42) u91 91) u106 106),Z908,Z908⟩,⟨(R Z1790 u39 39),Z6746,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2693,(R Z7763 u46 46),Z2693,Z2693⟩⟩,⟨⟨Z334,Z4496,Z334,Z334⟩,⟨Z1101,(R Z5817 u50 50),Z1101,Z1101⟩,⟨(R u103 Z2008 103),(R (R Z7026 u64 64) u128 128),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u4 Z560 4),(R (R Z4976 u15 15) u60 60),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1224,Z6214,Z1224,Z1224⟩,⟨Z2222,(R (R Z7291 u64 64) u128 128),Z2222,Z2222⟩,(R Z3261 u128 128)⟩,⟨⟨Z734,(R (R (R Z5198 u26 26) u42 42) u106 106),Z734,Z734⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6486,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u103 Z2436 103),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u103 Z2436 103),(R u103 Z2436 103)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4092 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z967 u91 91),(R (R Z5544 u42 42) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1836 4),Z6823,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,(R Z7799 u46 46),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z372 68),(R Z4626 u50 50),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1127,Z5986,Z1127,Z1127⟩,⟨(R u103 Z2027 103),Z7087,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2898⟩,⟨⟨Z599,(R Z5028 u15 15),Z599,Z599⟩,⟨Z1325,(R Z6278 u46 46),Z1325,Z1325⟩,⟨Z2247,(R (R Z7396 u64 64) u128 128),Z2247,Z2247⟩,Z3380⟩,⟨⟨Z750,(R (R (R Z5271 u42 42) u50 50) u106 106),Z750,Z750⟩,⟨(R u96 Z1587 96),Z6578,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7617 u64 64) u128 128),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z794 96),(R Z5339 u26 26),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6666,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7682 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4240,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1012 68),(R (R Z5761 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z6900 u64 64) u128 128),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2747 117),(R Z7843 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z440,(R (R Z4922 u15 15) u91 91),Z440,Z440⟩,⟨Z1167,Z6094,Z1167,Z1167⟩,⟨(R u103 Z2064 103),(R (R Z7187 u64 64) u128 128),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z679 78),Z5072,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1431 96),Z6358,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z7463,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3829,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z859,(R Z5396 u26 26),Z859,Z859⟩,⟨Z1739,(R (R Z6710 u64 64) u128 128),Z1739,Z1739⟩,⟨Z2659,(R Z7728 u46 46),Z2659,Z2659⟩⟩,⟨⟨Z281,(R Z4356 u91 91),Z281,Z281⟩,⟨(R u117 Z1065 117),(R (R (R Z5780 u42 42) u60 60) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,(R (R Z6981 u64 64) u128 128),Z1968,Z1968⟩,(R u117 Z2789 117)⟩,⟨⟨Z532,(R (R Z4957 u15 15) u91 91),Z532,Z532⟩,⟨Z1209,(R (R Z6166 u64 64) u128 128),Z1209,Z1209⟩,⟨(R Z2131 u106 106),(R (R Z7247 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z695 78),Z5131,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1485,(R Z6434 u46 46),Z1485,Z1485⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z7511 u64 64) u128 128),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3884,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z915,(R (R (R (R Z5467 u42 42) u50 50) u91 91) u106 106),Z915,Z915⟩,⟨(R u103 Z1802 103),(R (R Z6763 u64 64) u128 128),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2699,Z7769,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4560 u42 42) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1110,(R Z5827 u50 50),Z1110,Z1110⟩,⟨(R u103 Z2012 103),(R (R Z7036 u64 64) u128 128),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u4 Z566 4),(R Z4998 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1268 121),(R (R Z6230 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,(R (R Z7319 u64 64) u128 128),Z2228,Z2228⟩,Z3331⟩,⟨⟨Z738,(R Z5207 u26 26),Z738,Z738⟩,⟨(R u96 Z1537 96),Z6510,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u103 Z2441 103),Z7568,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4112 u15 15) u60 60),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z973 4),(R (R (R Z5548 u42 42) u60 60) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),(R (R Z6838 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),(R (R Z7807 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4640 u60 60),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1134,Z6006,Z1134,Z1134⟩,⟨Z2041,(R (R Z7106 u64 64) u128 128),Z2041,Z2041⟩,(R Z2907 u128 128)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5032 u15 15),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1337 u122 122),Z6294,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2268 u42 42) u60 60),Z7414,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3386⟩,⟨⟨Z754,Z5297,Z754,Z754⟩,⟨Z1594,(R (R Z6598 u64 64) u128 128),Z1594,Z1594⟩,⟨Z2482,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2482,Z2482⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z780 u14 14) u15 15),(R (R Z5315 u26 26) u91 91),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1635 96),(R (R Z6628 u64 64) u128 128),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2493,(R (R Z7651 u64 64) u128 128),Z2493,Z2493⟩⟩,⟨⟨(R u1 Z180 1),(R Z4168 u50 50),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z984 4),(R (R Z5664 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),Z6857,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R (R Z7822 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4684 u50 50) u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1153,(R (R Z6026 u64 64) u128 128),Z1153,Z1153⟩,⟨Z2047,(R (R Z7136 u64 64) u128 128),Z2047,Z2047⟩,(R u121 Z2936 121)⟩,⟨⟨(R u78 Z629 78),(R (R Z5042 u15 15) u50 50),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1347,Z6314,Z1347,Z1347⟩,⟨Z2278,(R Z7430 u46 46),Z2278,Z2278⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u78 Z800 78) 96),(R (R (R (R Z5376 u26 26) u42 42) u50 50) u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u1 Z1672 1),Z6678,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u122 122),Z7699,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4274 u26 26) u42 42) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u53 Z1027 53),(R (R Z5767 u42 42) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1948 u46 46),Z6933,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2752 117),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4936 u15 15),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1178,Z6118,Z1178,Z1178⟩,⟨Z2070,(R Z7198 u46 46),Z2070,Z2070⟩,(R Z3050 u91 91)⟩,⟨⟨(R u78 Z684 78),(R Z5080 u26 26),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1438 96),(R Z6386 u46 46),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2325,Z7472,Z2325,Z2325⟩,Z3472⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z892,(R (R (R Z5405 u26 26) u50 50) u60 60),Z892,Z892⟩,⟨(R Z1762 u106 106),(R (R Z6730 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,(R Z7744 u46 46),Z2665,Z2665⟩⟩,⟨⟨Z315,Z4392,Z315,Z315⟩,⟨Z1081,(R Z5790 u50 50),Z1081,Z1081⟩,⟨Z1973,(R (R Z7008 u64 64) u128 128),Z1973,Z1973⟩,(R u53 Z2810 53)⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4963 u15 15) u60 60) u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 Z1216 96),Z6182,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2207,(R (R Z7271 u64 64) u128 128),Z2207,Z2207⟩,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u78 Z700 78),(R (R Z5150 u42 42) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1498,Z6450,Z1498,Z1498⟩,⟨Z2413,(R (R Z7538 u64 64) u128 128),Z2413,Z2413⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4056 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z938,(R Z5493 u91 91),Z938,Z938⟩,⟨(R u4 Z1822 4),Z6787,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2705,(R (R Z7786 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4572 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1118,Z5958,Z1118,Z1118⟩,⟨(R u103 Z2020 103),(R (R Z7067 u64 64) u128 128),(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2878⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5017 u15 15) u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1282 u91 91),Z6246,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2236,(R (R Z7361 u64 64) u128 128),Z2236,Z2236⟩,Z3355⟩,⟨⟨Z743,(R (R Z5219 u60 60) u91 91),Z743,Z743⟩,⟨Z1564,Z6538,Z1564,Z1564⟩,⟨(R u103 Z2447 103),Z7586,(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R Z5326 u26 26) u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1643 96),Z6642,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2503 u128 128),Z7665,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4196 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z990 4),(R (R Z5668 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),(R (R Z6868 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),(R (R Z7831 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4700 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1158,Z6050,Z1158,Z1158⟩,⟨(R Z2055 u39 39),(R (R Z7151 u64 64) u128 128),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u78 Z634 78),(R Z5050 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1367 u25 25) u59 59),(R Z6334 u46 46),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R Z2290 u106 106),(R Z7440 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5381 u26 26) u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z6690 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z7708 u46 46),Z2613,Z2613⟩⟩,⟨⟨(R u78 Z262 78),(R Z4300 u26 26),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u53 Z1043 53),(R (R (R Z5771 u42 42) u60 60) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1959,Z6943,Z1959,Z1959⟩,(R u62 (R u53 Z2761 53) 62)⟩,⟨⟨(R Z514 u15 15),(R (R Z4943 u15 15) u26 26),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1182,Z6136,Z1182,Z1182⟩,⟨Z2076,Z7221,Z2076,Z2076⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u78 Z688 78),(R Z5084 u26 26),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1450,(R (R Z6400 u64 64) u128 128),Z1450,Z1450⟩,⟨Z2344,(R Z7483 u46 46),Z2344,Z2344⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z901,(R Z5424 u91 91),Z901,Z901⟩,⟨(R Z1787 u39 39),Z6740,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2688 u50 50) u60 60),(R (R Z7758 u64 64) u128 128),(R (R Z2688 u50 50) u60 60),(R (R Z2688 u50 50) u60 60)⟩⟩,⟨⟨(R u103 Z322 103),Z4420,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1090,(R Z5802 u50 50),Z1090,Z1090⟩,⟨(R u103 Z2004 103),(R Z7018 u46 46),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z554 4),(R Z4972 u15 15),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1221,Z6200,Z1221,Z1221⟩,⟨Z2219,(R (R Z7286 u64 64) u128 128),Z2219,Z2219⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z704 78),(R (R Z5156 u42 42) u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),Z6474,(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R u103 Z2432 103),(R (R Z7560 u64 64) u128 128),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4081 u15 15) u42 42) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z956,(R (R Z5522 u42 42) u106 106),Z956,Z956⟩,⟨(R u4 Z1831 4),(R (R Z6817 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2710,(R (R Z7795 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4580 u42 42) u60 60) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1124,Z5974,Z1124,Z1124⟩,⟨(R u103 Z2024 103),Z7077,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2892⟩,⟨⟨(R u68 Z590 68),(R Z5022 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1319,Z6270,Z1319,Z1319⟩,⟨Z2240,(R (R Z7387 u64 64) u128 128),Z2240,Z2240⟩,Z3375⟩,⟨⟨Z747,(R (R Z5248 u42 42) u106 106),Z747,Z747⟩,⟨(R u96 Z1581 96),(R Z6554 u46 46),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2461,(R Z7601 u46 46),Z2461,Z2461⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z790 96),(R Z5333 u26 26),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1653 96),Z6654,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7674 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4224,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5755 u42 42) u50 50) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R (R Z6882 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4911 u15 15) u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1163,Z6078,Z1163,Z1163⟩,⟨(R u103 Z2060 103),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z2944 121)⟩,⟨⟨Z641,(R Z5058 u91 91),Z641,Z641⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R Z6348 u64 64) u128 128),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R Z2294 u106 106),(R Z7457 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z849 65),(R Z5389 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6702,Z1712,Z1712⟩,⟨(R (R Z2639 u49 49) u59 59),(R Z7723 u46 46),(R (R Z2639 u49 49) u59 59),(R (R Z2639 u49 49) u59 59)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4340 u91 91),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u117 Z1059 117),(R (R (R (R Z5776 u42 42) u50 50) u60 60) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1964,(R (R Z6970 u64 64) u128 128),Z1964,Z1964⟩,(R u117 Z2783 117)⟩,⟨⟨Z520,(R (R Z4951 u15 15) u26 26),Z520,Z520⟩,⟨(R Z1203 u32 32),(R Z6154 u46 46),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2125 121),Z7242,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u78 Z692 78),(R Z5101 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1478,Z6422,Z1478,Z1478⟩,⟨(R u78 Z2378 78),(R (R Z7488 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z911,(R (R (R Z5464 u42 42) u91 91) u106 106),Z911,Z911⟩,⟨(R u103 Z1792 103),(R (R Z6747 u64 64) u128 128),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2694,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u4 Z335 4),(R Z4504 u60 60),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1103,Z5819,Z1103,Z1103⟩,⟨(R u103 Z2009 103),(R (R Z7030 u64 64) u128 128),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u4 Z561 4),(R Z4978 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1226 96),(R Z6218 u46 46),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2223,(R (R Z7292 u64 64) u128 128),Z2223,Z2223⟩,Z3263⟩,⟨⟨Z735,(R Z5199 u26 26),Z735,Z735⟩,⟨Z1531,(R (R Z6490 u64 64) u128 128),Z1531,Z1531⟩,⟨Z2437,(R (R Z7565 u64 64) u128 128),Z2437,Z2437⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4103 u15 15),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z968 u91 91),(R (R (R Z5545 u42 42) u50 50) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1837 4),(R (R Z6828 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2716,Z7801,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z373 68),(R Z4628 u50 50),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1128,Z5990,Z1128,Z1128⟩,⟨(R u103 Z2028 103),(R Z7091 u46 46),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2901⟩,⟨⟨Z619,(R Z5029 u15 15),Z619,Z619⟩,⟨Z1326,Z6282,Z1326,Z1326⟩,⟨Z2249,(R (R Z7397 u64 64) u128 128),Z2249,Z2249⟩,Z3382⟩,⟨⟨Z751,(R (R Z5273 u42 42) u106 106),Z751,Z751⟩,⟨(R u96 Z1588 96),Z6582,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7622 u64 64) u128 128),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 (R u78 Z796 78) 96),(R (R (R Z5353 u26 26) u42 42) u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z6670 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2598,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨Z225,(R Z4244 u60 60),Z225,Z225⟩,⟨(R u68 Z1013 68),(R (R (R Z5762 u42 42) u50 50) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),Z6904,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4923 u15 15),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1169,(R (R Z6098 u64 64) u128 128),Z1169,Z1169⟩,⟨(R u103 Z2065 103),Z7189,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u78 Z680 78),(R (R Z5073 u26 26) u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1432 96),Z6362,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z7464 u46 46),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z885 u26 26),(R Z5399 u26 26),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1744,Z6716,Z1744,Z1744⟩,⟨Z2660,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4360 u60 60) u91 91),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u117 Z1067 117),(R (R Z5782 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,(R (R Z6991 u64 64) u128 128),Z1969,Z1969⟩,(R Z2805 u126 126)⟩,⟨⟨(R Z540 u91 91),(R (R Z4958 u15 15) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1210 96),(R (R Z6168 u64 64) u128 128),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2189,(R (R Z7256 u64 64) u128 128),Z2189,Z2189⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u78 Z696 78),Z5134,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1487,Z6438,Z1487,Z1487⟩,⟨Z2401,Z7513,Z2401,Z2401⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3885,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z916,(R (R (R Z5469 u42 42) u91 91) u106 106),Z916,Z916⟩,⟨(R u103 Z1803 103),Z6767,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2700,(R (R Z7775 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4564 u42 42) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1113,Z5834,Z1113,Z1113⟩,⟨(R u103 Z2013 103),Z7038,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5012 u15 15) u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 Z1270 121),(R (R Z6232 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R (R Z7331 u64 64) u128 128),Z2230,Z2230⟩,Z3337⟩,⟨⟨Z739,(R Z5208 u91 91),Z739,Z739⟩,⟨(R u96 (R u78 Z1538 78) 96),Z6514,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u103 Z2442 103),Z7576,(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4118 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z976 4),(R (R Z5550 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),(R (R Z6847 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),(R (R Z7811 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z384,Z4648,Z384,Z384⟩,⟨Z1135,Z6010,Z1135,Z1135⟩,⟨Z2042,(R (R Z7117 u64 64) u128 128),Z2042,Z2042⟩,(R Z2909 u128 128)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5035 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1338 u122 122),Z6298,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2273,(R (R Z7422 u64 64) u128 128),Z2273,Z2273⟩,Z3390⟩,⟨⟨Z755,(R Z5298 u50 50),Z755,Z755⟩,⟨Z1599,(R (R Z6600 u64 64) u128 128),Z1599,Z1599⟩,⟨Z2484,(R (R Z7631 u64 64) u128 128),Z2484,Z2484⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3692,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R (R Z5317 u26 26) u42 42) u91 91) u106 106),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1637 96),Z6630,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2495,(R (R Z7659 u64 64) u128 128),Z2495,Z2495⟩⟩,⟨⟨(R u1 Z186 1),Z4172,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z986 4),(R (R Z5665 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),(R Z6859 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),Z7825,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4690 u50 50),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1155,(R (R Z6028 u64 64) u128 128),Z1155,Z1155⟩,⟨Z2050,(R Z7141 u46 46),Z2050,Z2050⟩,(R u121 Z2937 121)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5044 u15 15) u50 50) u60 60),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1349,Z6322,Z1349,Z1349⟩,⟨Z2285,(R (R Z7433 u64 64) u128 128),Z2285,Z2285⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z803 96),(R (R (R Z5377 u26 26) u42 42) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1689 65),Z6682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,(R Z7701 u46 46),Z2609,Z2609⟩⟩,⟨⟨Z251,(R (R Z4290 u26 26) u50 50),Z251,Z251⟩,⟨(R u53 Z1032 53),(R (R (R Z5768 u42 42) u50 50) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1952,Z6934,Z1952,Z1952⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z7852 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4937 u15 15) u26 26) u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1179,Z6122,Z1179,Z1179⟩,⟨Z2071,(R (R Z7201 u64 64) u128 128),Z2071,Z2071⟩,Z3086⟩,⟨⟨(R u78 Z685 78),(R Z5081 u26 26),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1439 96),Z6390,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2334,(R (R Z7473 u64 64) u128 128),Z2334,Z2334⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3873,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z895,(R Z5408 u26 26),Z895,Z895⟩,⟨(R Z1763 u106 106),Z6732,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,(R (R Z7747 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u103 Z316 103),(R Z4398 u50 50),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1084,Z5792,Z1084,Z1084⟩,⟨Z1974,Z7009,Z1974,Z1974⟩,(R u53 Z2817 53)⟩,⟨⟨Z546,(R (R Z4965 u15 15) u91 91),Z546,Z546⟩,⟨(R u96 Z1217 96),Z6186,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2215 u41 41) u59 59),(R Z7274 u46 46),(R (R Z2215 u41 41) u59 59),(R (R Z2215 u41 41) u59 59)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u78 Z701 78),(R (R (R Z5151 u42 42) u50 50) u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1499,Z6454,Z1499,Z1499⟩,⟨(R u103 Z2429 103),(R (R Z7545 u64 64) u128 128),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4064 u15 15) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z940,(R (R Z5494 u50 50) u91 91),Z940,Z940⟩,⟨(R u4 Z1825 4),(R (R Z6792 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2706,(R Z7787 u46 46),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4576 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1121,Z5962,Z1121,Z1121⟩,⟨(R u103 Z2021 103),Z7070,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z586 68),(R (R (R (R Z5018 u15 15) u42 42) u60 60) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1315,Z6254,Z1315,Z1315⟩,⟨Z2237,(R Z7366 u46 46),Z2237,Z2237⟩,Z3357⟩,⟨⟨Z744,(R (R Z5225 u42 42) u106 106),Z744,Z744⟩,⟨Z1566,Z6546,Z1566,Z1566⟩,⟨Z2450,(R (R Z7587 u64 64) u128 128),Z2450,Z2450⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z785 78),(R (R (R Z5330 u26 26) u42 42) u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u96 Z1644 96),Z6646,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2504 u128 128),(R (R Z7666 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z4200,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z999 68),(R (R (R Z5669 u42 42) u60 60) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z6873 u64 64) u128 128),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2740 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4720,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1160,Z6054,Z1160,Z1160⟩,⟨(R u103 Z2057 103),(R (R Z7157 u64 64) u128 128),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u78 Z635 78),(R Z5053 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1394,Z6338,Z1394,Z1394⟩,⟨(R Z2291 u106 106),(R (R Z7443 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z5382 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z6694 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R (R Z7711 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4304 u26 26) u60 60),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u117 Z1053 117),(R (R Z5773 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,(R (R Z6945 u64 64) u128 128),Z1961,Z1961⟩,(R u62 (R u53 Z2762 53) 62)⟩,⟨⟨(R Z515 u15 15),(R (R Z4944 u15 15) u26 26),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1186,Z6142,Z1186,Z1186⟩,⟨Z2082,(R Z7223 u46 46),Z2082,Z2082⟩,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u78 Z689 78),(R Z5087 u26 26),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1455,Z6402,Z1455,Z1455⟩,⟨Z2345,(R Z7484 u46 46),Z2345,Z2345⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z903,(R Z5427 u91 91),Z903,Z903⟩,⟨(R Z1788 u39 39),(R Z6744 u46 46),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2691 u60 60),(R Z7759 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u103 Z327 103),(R (R Z4476 u42 42) u106 106),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1093,(R Z5806 u50 50),Z1093,Z1093⟩,⟨(R u103 Z2005 103),Z7020,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z555 4),(R (R Z4973 u15 15) u50 50),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1222 96),Z6206,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2220,(R Z7287 u46 46),Z2220,Z2220⟩,(R Z3259 u128 128)⟩,⟨⟨Z732,(R Z5179 u50 50),Z732,Z732⟩,⟨(R u96 Z1527 96),(R Z6478 u46 46),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2434,(R Z7561 u46 46),Z2434,Z2434⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4084 u15 15) u42 42) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z964 u91 91),(R (R Z5542 u42 42) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1833 4),Z6821,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2713,(R (R Z7796 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4588 u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1125,Z5978,Z1125,Z1125⟩,⟨(R u103 Z2025 103),(R Z7078 u46 46),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2895⟩,⟨⟨(R u68 Z592 68),(R (R Z5023 u15 15) u50 50),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1320,Z6274,Z1320,Z1320⟩,⟨Z2241,(R (R Z7391 u64 64) u128 128),Z2241,Z2241⟩,Z3376⟩,⟨⟨Z748,(R (R Z5269 u42 42) u106 106),Z748,Z748⟩,⟨(R u96 Z1582 96),(R (R Z6566 u64 64) u128 128),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2463,(R (R Z7604 u64 64) u128 128),Z2463,Z2463⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z791,(R (R Z5334 u26 26) u50 50),Z791,Z791⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z6658 u46 46),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7677 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4230 u50 50),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1008 68),(R (R Z5757 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z6883 u64 64) u128 128),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2744 117),(R (R Z7841 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4920 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1164,Z6082,Z1164,Z1164⟩,⟨(R u103 Z2061 103),(R (R Z7171 u64 64) u128 128),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z645,Z5059,Z645,Z645⟩,⟨(R (R Z1419 u32 32) u60 60),Z6350,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2295,(R (R Z7460 u64 64) u128 128),Z2295,Z2295⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z851 65),(R Z5390 u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),(R (R Z6706 u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2646,(R (R Z7726 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z274 78),(R Z4344 u91 91),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u117 Z1062 117),(R (R (R Z5778 u42 42) u50 50) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,Z6972,Z1965,Z1965⟩,(R u117 Z2785 117)⟩,⟨⟨Z523,(R (R Z4952 u15 15) u91 91),Z523,Z523⟩,⟨(R Z1207 u32 32),Z6158,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),Z7243,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z693 78),Z5114,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1479,Z6426,Z1479,Z1479⟩,⟨(R u78 Z2383 78),Z7499,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3882,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z913,(R (R (R Z5465 u42 42) u91 91) u106 106),Z913,Z913⟩,⟨(R u103 Z1796 103),(R Z6760 u46 46),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2695,(R (R Z7767 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u4 Z339 4),Z4512,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1105,(R Z5823 u50 50),Z1105,Z1105⟩,⟨(R u103 Z2010 103),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4992 u15 15) u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1228 96),Z6222,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2224,Z7295,Z2224,Z2224⟩,Z3319⟩,⟨⟨Z736,(R (R Z5202 u26 26) u50 50),Z736,Z736⟩,⟨(R u78 Z1532 78),(R (R Z6492 u64 64) u128 128),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u103 Z2438 103),(R (R Z7566 u64 64) u128 128),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4104 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z969 u91 91),(R (R Z5546 u42 42) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1838 4),(R Z6835 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2717,(R (R Z7802 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z377 68),Z4632,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1129,Z5994,Z1129,Z1129⟩,⟨(R u103 Z2029 103),Z7093,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2904⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5030 u15 15) u50 50),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1328,(R (R Z6290 u64 64) u128 128),Z1328,Z1328⟩,⟨(R Z2264 u42 42),(R (R Z7410 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3384⟩,⟨⟨Z752,(R (R (R Z5274 u42 42) u60 60) u106 106),Z752,Z752⟩,⟨(R u96 Z1589 96),Z6584,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7626 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u78 Z797 78),(R (R (R Z5373 u26 26) u42 42) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6672 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2599,(R (R Z7686 u64 64) u128 128),Z2599,Z2599⟩⟩,⟨⟨Z228,Z4252,Z228,Z228⟩,⟨(R u68 Z1015 68),(R (R Z5763 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),(R (R Z6916 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),(R (R Z7847 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z4927 u15 15) u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1172,(R (R Z6100 u64 64) u128 128),Z1172,Z1172⟩,⟨(R u103 Z2066 103),Z7191,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z681 78),(R Z5074 u26 26),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 Z1433 96),Z6366,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2321 u41 41) u61 61),Z7466,(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z888 u26 26) u50 50),(R Z5402 u26 26),(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨Z1750,Z6719,Z1750,Z1750⟩,⟨Z2661,(R (R Z7731 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R Z304 u39 39),Z4376,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u117 Z1069 117),(R (R (R Z5783 u42 42) u60 60) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1970,(R Z6997 u46 46),Z1970,Z1970⟩,Z2806⟩,⟨⟨Z541,(R (R Z4959 u15 15) u91 91),Z541,Z541⟩,⟨Z1212,Z6170,Z1212,Z1212⟩,⟨Z2194,Z7259,Z2194,Z2194⟩,Z3211⟩,⟨⟨(R u78 Z697 78),(R Z5135 u60 60),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1495,Z6442,Z1495,Z1495⟩,⟨Z2402,(R Z7518 u46 46),Z2402,Z2402⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3886,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z917,(R (R (R (R Z5470 u42 42) u60 60) u91 91) u106 106),Z917,Z917⟩,⟨(R u103 Z1808 103),(R (R Z6778 u64 64) u128 128),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2701,(R Z7778 u46 46),Z2701,Z2701⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4565 u42 42) u50 50) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1114,(R Z5842 u50 50),Z1114,Z1114⟩,⟨(R u103 Z2014 103),Z7042,(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5013 u15 15) u42 42) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1271 121),Z6234,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,(R (R Z7342 u64 64) u128 128),Z2233,Z2233⟩,Z3351⟩,⟨⟨Z740,(R (R (R Z5212 u42 42) u91 91) u106 106),Z740,Z740⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z6518 u46 46),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u103 Z2444 103),(R (R Z7577 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3599⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4119 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z978 4),Z5571,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R Z6852 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z387,Z4672,Z387,Z387⟩,⟨Z1137,(R Z6014 u46 46),Z1137,Z1137⟩,⟨Z2044,Z7123,Z2044,Z2044⟩,(R Z2910 u128 128)⟩,⟨⟨(R u78 Z626 78),(R (R Z5036 u15 15) u50 50),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1339 u122 122),Z6302,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2274,Z7426,Z2274,Z2274⟩,Z3412⟩,⟨⟨Z756,Z5303,Z756,Z756⟩,⟨(R Z1605 u91 91),Z6606,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2485,(R (R Z7632 u64 64) u128 128),Z2485,Z2485⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5322 u26 26) u91 91),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1638 96),Z6634,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2498,Z7660,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z188 1),Z4176,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5666 u42 42) u50 50) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),Z6861,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),(R (R Z7826 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4692 u50 50),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1156,Z6034,Z1156,Z1156⟩,⟨(R Z2052 u39 39),(R (R Z7144 u64 64) u128 128),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z632 78),(R (R Z5046 u15 15) u50 50),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1358,Z6326,Z1358,Z1358⟩,⟨Z2287,Z7435,Z2287,Z2287⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z804 96),(R (R (R Z5378 u26 26) u42 42) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1692 65),(R (R Z6686 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u122 122),Z7703,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4292 u26 26) u50 50),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u53 Z1038 53),(R (R Z5769 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,Z6940,Z1954,Z1954⟩,(R u53 Z2756 53)⟩,⟨⟨Z493,(R (R Z4938 u15 15) u26 26),Z493,Z493⟩,⟨Z1180,Z6130,Z1180,Z1180⟩,⟨Z2072,(R (R Z7214 u64 64) u128 128),Z2072,Z2072⟩,Z3088⟩,⟨⟨(R u78 Z686 78),(R (R Z5082 u26 26) u50 50),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1444 u91 91),Z6394,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2336,(R (R Z7478 u64 64) u128 128),Z2336,Z2336⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3874,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z897,(R Z5414 u26 26),Z897,Z897⟩,⟨(R Z1764 u106 106),Z6733,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2672,(R (R Z7753 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u103 Z317 103),(R Z4400 u50 50),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1087,(R Z5796 u50 50),Z1087,Z1087⟩,⟨Z1975,Z7014,Z1975,Z1975⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4969 u15 15) u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1218,Z6190,Z1218,Z1218⟩,⟨Z2216,(R (R Z7277 u64 64) u128 128),Z2216,Z2216⟩,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u78 Z702 78),(R (R Z5153 u42 42) u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1500,Z6466,Z1500,Z1500⟩,⟨Z2430,(R (R Z7551 u64 64) u128 128),Z2430,Z2430⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4068 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z944,(R (R Z5500 u60 60) u91 91),Z944,Z944⟩,⟨(R u4 Z1827 4),(R (R Z6805 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2707,(R (R Z7790 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4578 u42 42) u60 60) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1122,Z5966,Z1122,Z1122⟩,⟨(R u103 Z2022 103),Z7071,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5020 u15 15) u42 42) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1316,Z6258,Z1316,Z1316⟩,⟨Z2238,(R (R Z7369 u64 64) u128 128),Z2238,Z2238⟩,Z3359⟩,⟨⟨Z745,Z5228,Z745,Z745⟩,⟨Z1568,Z6550,Z1568,Z1568⟩,⟨Z2454,(R (R Z7596 u64 64) u128 128),Z2454,Z2454⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 (R u78 Z787 78) 96),(R Z5331 u26 26),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 Z1646 96),(R (R Z6650 u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2505 u128 128),Z7671,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z4208,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1002 68),(R (R Z5671 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),(R (R Z6877 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4905 u15 15) u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1161,Z6058,Z1161,Z1161⟩,⟨(R u103 Z2058 103),(R (R Z7162 u64 64) u128 128),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z2942 121)⟩,⟨⟨Z637,(R (R Z5055 u15 15) u60 60),Z637,Z637⟩,⟨(R (R Z1415 u26 26) u32 32),Z6342,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2292 u106 106),(R Z7449 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z5383 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2634 u49 49) u59 59),(R (R Z7717 u64 64) u128 128),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨Z264,(R Z4324 u91 91),Z264,Z264⟩,⟨(R u117 Z1056 117),(R (R (R Z5774 u42 42) u50 50) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1962,(R (R Z6958 u64 64) u128 128),Z1962,Z1962⟩,(R u117 Z2780 117)⟩,⟨⟨Z517,(R (R Z4945 u15 15) u26 26),Z517,Z517⟩,⟨Z1189,Z6146,Z1189,Z1189⟩,⟨(R u121 Z2121 121),(R (R Z7226 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u78 Z690 78),(R Z5088 u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1469 u25 25) u61 61),Z6406,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨Z2346,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2346,Z2346⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z905,(R (R Z5428 u60 60) u91 91),Z905,Z905⟩,⟨Z1789,Z6745,Z1789,Z1789⟩,⟨(R (R Z2692 u50 50) u60 60),(R (R Z7762 u64 64) u128 128),(R (R Z2692 u50 50) u60 60),(R (R Z2692 u50 50) u60 60)⟩⟩,⟨⟨Z328,(R Z4490 u50 50),Z328,Z328⟩,⟨Z1094,Z5813,Z1094,Z1094⟩,⟨(R u103 Z2007 103),(R (R Z7021 u64 64) u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R u4 Z557 4),(R Z4975 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1223 96),Z6210,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2221,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2221,Z2221⟩,(R Z3260 u128 128)⟩,⟨⟨Z733,(R Z5194 u26 26),Z733,Z733⟩,⟨(R u96 Z1528 96),Z6482,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u103 Z2435 103),(R Z7562 u46 46),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4088 u15 15),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z966,(R (R Z5543 u42 42) u106 106),Z966,Z966⟩,⟨(R u4 Z1834 4),Z6822,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2714,Z7797,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z371 68),Z4592,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1126,Z5982,Z1126,Z1126⟩,⟨(R u103 Z2026 103),(R (R Z7081 u64 64) u128 128),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2897⟩,⟨⟨Z595,(R Z5025 u15 15),Z595,Z595⟩,⟨Z1322,Z6276,Z1322,Z1322⟩,⟨Z2242,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2242,Z2242⟩,Z3378⟩,⟨⟨Z749,(R (R Z5270 u42 42) u106 106),Z749,Z749⟩,⟨(R u96 Z1583 96),(R (R Z6568 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2472,(R (R Z7611 u64 64) u128 128),Z2472,Z2472⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z793,(R Z5336 u26 26),Z793,Z793⟩,⟨(R (R u96 Z1655 96) u128 128),Z6662,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7681 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4232 u50 50),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5758 u42 42) u60 60) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6899,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2745 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z436,(R (R Z4921 u15 15) u26 26),Z436,Z436⟩,⟨Z1165,(R Z6086 u46 46),Z1165,Z1165⟩,⟨(R u103 Z2062 103),(R (R Z7172 u64 64) u128 128),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z3026 121)⟩,⟨⟨Z651,(R Z5070 u60 60),Z651,Z651⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),Z6354,(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z7461,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z854 65),(R Z5393 u26 26),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1736 u42 42) u50 50),(R (R Z6708 u64 64) u128 128),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2649,(R Z7727 u46 46),Z2649,Z2649⟩⟩,⟨⟨Z277,(R Z4352 u91 91),Z277,Z277⟩,⟨(R u117 Z1064 117),(R (R Z5779 u42 42) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z6978 u46 46),Z1966,Z1966⟩,(R u117 Z2786 117)⟩,⟨⟨Z526,(R (R (R (R Z4956 u15 15) u42 42) u91 91) u106 106),Z526,Z526⟩,⟨(R Z1208 u32 32),Z6162,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),(R Z7244 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z694 78),(R (R Z5128 u42 42) u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1484,Z6430,Z1484,Z1484⟩,⟨(R u78 Z2389 78),(R (R Z7500 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3883,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z914,(R (R (R Z5466 u42 42) u91 91) u106 106),Z914,Z914⟩,⟨(R u103 Z1797 103),Z6761,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2697,(R (R Z7768 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4556 u42 42) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1108,(R Z5824 u50 50),Z1108,Z1108⟩,⟨(R u103 Z2011 103),(R (R Z7035 u64 64) u128 128),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u4 Z564 4),(R Z4995 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1231,Z6226,Z1231,Z1231⟩,⟨Z2225,(R (R Z7306 u64 64) u128 128),Z2225,Z2225⟩,Z3327⟩,⟨⟨Z737,(R Z5204 u26 26),Z737,Z737⟩,⟨(R u78 Z1534 78),Z6498,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2440,Z7567,Z2440,Z2440⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4108 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z970,(R (R Z5547 u42 42) u106 106),Z970,Z970⟩,⟨(R u68 Z1848 68),Z6836,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2718,Z7806,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z378 68),Z4636,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1132,Z6002,Z1132,Z1132⟩,⟨Z2030,(R (R Z7094 u64 64) u128 128),Z2030,Z2030⟩,(R Z2906 u128 128)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5031 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1336 u122 122),(R (R Z6292 u64 64) u128 128),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2266 u42 42) u60 60),Z7412,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3385⟩,⟨⟨Z753,(R (R Z5276 u42 42) u106 106),Z753,Z753⟩,⟨Z1593,(R Z6588 u46 46),Z1593,Z1593⟩,⟨Z2481,(R Z7627 u46 46),Z2481,Z2481⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u78 Z798 78) 96),(R (R (R Z5374 u26 26) u42 42) u106 106),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1659,(R Z6674 u46 46),Z1659,Z1659⟩,⟨Z2602,(R (R Z7687 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨Z244,(R Z4257 u26 26),Z244,Z244⟩,⟨(R u68 Z1016 68),(R (R Z5764 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,Z6920,Z1924,Z1924⟩,⟨(R u117 Z2750 117),(R (R Z7848 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4933 u15 15),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1176,Z6102,Z1176,Z1176⟩,⟨Z2067,Z7193,Z2067,Z2067⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z682 78),(R Z5076 u26 26),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1435,Z6374,Z1435,Z1435⟩,⟨Z2322,(R (R Z7467 u64 64) u128 128),Z2322,Z2322⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3861,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z889 u26 26) u50 50),(R (R Z5403 u26 26) u50 50),(R (R Z889 u26 26) u50 50),(R (R Z889 u26 26) u50 50)⟩,⟨(R Z1760 u106 106),Z6722,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2662,(R (R Z7732 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4384 u42 42) u106 106),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1070,(R (R Z5785 u42 42) u106 106),Z1070,Z1070⟩,⟨Z1971,(R (R Z7000 u64 64) u128 128),Z1971,Z1971⟩,(R u53 Z2807 53)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4960 u15 15) u50 50) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1213 96),Z6174,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2196,(R Z7261 u46 46),Z2196,Z2196⟩,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u78 Z698 78),(R (R Z5148 u42 42) u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1496,(R (R Z6446 u64 64) u128 128),Z1496,Z1496⟩,⟨Z2404,(R (R Z7521 u64 64) u128 128),Z2404,Z2404⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3914 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z922,(R (R (R Z5472 u42 42) u91 91) u106 106),Z922,Z922⟩,⟨Z1815,Z6779,Z1815,Z1815⟩,⟨Z2703,(R (R Z7781 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4567 u42 42) u50 50) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1115,(R (R Z5854 u50 50) u60 60),Z1115,Z1115⟩,⟨(R u103 Z2016 103),(R Z7049 u46 46),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2859⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5014 u15 15) u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 Z1279 121),Z6238,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,(R (R Z7352 u64 64) u128 128),Z2234,Z2234⟩,Z3352⟩,⟨⟨Z741,(R Z5215 u91 91),Z741,Z741⟩,⟨(R u78 Z1543 78),(R (R Z6530 u64 64) u128 128),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u103 Z2445 103),Z7582,(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3601⟩⟩,⟨⟨⟨Z175,(R Z4120 u15 15),Z175,Z175⟩,⟨(R u4 Z980 4),(R Z5572 u50 50),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),Z6854,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R (R Z7817 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4674 u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1146,Z6018,Z1146,Z1146⟩,⟨Z2045,(R Z7124 u46 46),Z2045,Z2045⟩,(R Z2911 u128 128)⟩,⟨⟨(R u78 Z627 78),(R Z5038 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1340 u122 122),Z6306,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2275,Z7427,Z2275,Z2275⟩,Z3413⟩,⟨⟨Z758,(R Z5311 u60 60),Z758,Z758⟩,⟨(R u96 Z1633 96),Z6622,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2487,Z7641,Z2487,Z2487⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33533 ok33533)
