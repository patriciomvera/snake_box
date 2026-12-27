import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32770 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136904768684216) (lf 7674566191972782178324) (lf 90117)) (node (lf 52228882915351) (lf 810743599364210734) (lf 52228882915351) (lf 52228882915351)) (node (lf 16711622809) (lf 8486529190285791756334) (lf 16711622809) (lf 16711622809)) (node (lf 122610110882003) (lf 846759199962005526) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 1138699) (lf 3293455) (lf 8191147084731138834454) (lf 1138699)) (node (lf 125906229502117) (lf 1026933973664432206) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356260921) (lf 954865383100809274) (lf 35738356260921) (lf 35738356260921)) (node (lf 52232909873183) (lf 1130506872374657072) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 11879456911) (lf 3522875) (lf 7674674284960909033504) (lf 11879456911)) (node (lf 103915728511147) (lf 9371729702649489375262) (lf 103915728511147) (lf 103915728511147)) (node (lf 4899528773) (lf 8412643151291691417676) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 5534689831825006821388) (lf 1908841) (lf 1908841))) (node (node (lf 10805780631) (lf 3457387) (lf 7674701319752812838968) (lf 10805780631)) (node (lf 797232803100295312) (lf 7822230229749414133804) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8191291231262545068174) (lf 1135043453861691504) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 6051225688587089690638) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1204359) (lf 115457101795695841518534718) (lf 8560117993903508357140) (lf 1204359)) (node (lf 105014166282383) (lf 98965106720820) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911211163) (lf 981883680853590068) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401685) (lf 1130511268944838682) (lf 5973401685) (lf 5973401685))) (node (node (lf 1155085) (lf 3277083) (lf 8191327228716233981974) (lf 1155085)) (node (lf 15503581351) (lf 1144031962022789206) (lf 15503581351) (lf 15503581351)) (node (lf 4362543137) (lf 1026932871938015296) (lf 4362543137) (lf 4362543137)) (node (lf 1144036915530088606) (lf 1022435875017654328) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 14161191059) (lf 3293511) (lf 7969930276531855818784) (lf 14161191059)) (node (lf 8707709974640019669132) (lf 981871586225684510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980291) (lf 954876378217087054) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899561) (lf 8559964867118130970636) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10404368998033136959498) (lf 3187075) (lf 8191291225207982391364) (lf 10404368998033136959498)) (node (lf 12550824099) (lf 1144008871808335916) (lf 12550824099) (lf 12550824099)) (node (lf 114912791199888) (lf 1022420478901846028) (lf 114912791199888) (lf 114912791199888)) (node (lf 16040714415) (lf 7231844330904412749838) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1220741) (lf 1024113) (lf 7010456384819777716246) (lf 1220741)) (node (lf 8191210140627843104910) (lf 981886982274367546) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570810925) (lf 8486457135990288580660) (lf 68723570810925) (lf 68723570810925)) (node (lf 12765696389844702937114) (lf 1022424878290599968) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 43433863667727) (lf 3326245) (lf 6936768489915630878746) (lf 43433863667727)) (node (lf 15637749927) (lf 1144039658738401380) (lf 15637749927) (lf 15637749927)) (node (lf 55530505183301) (lf 116555749425216) (lf 55530505183301) (lf 55530505183301)) (node (lf 811075) (lf 1022424880303865918) (lf 811075) (lf 811075))) (node (node (lf 12147925139) (lf 3539285) (lf 8560226089090658467876) (lf 12147925139)) (node (lf 131404458762415) (lf 954849989938020382) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980293) (lf 9371972926716181774420) (lf 13758980293) (lf 13758980293)) (node (lf 1941731) (lf 7231916387398939181068) (lf 1941731) (lf 1941731))) (node (node (lf 10805797013) (lf 783713205506916382) (lf 10805797013) (lf 10805797013)) (node (lf 101716973625493) (lf 9371927868729675431980) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569875) (lf 1130500273023090702) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 7674674275065304383502) (lf 811059) (lf 811059)))) (node (node (node (lf 335889) (lf 3211529) (lf 8191075027137100775446) (lf 335889)) (node (lf 11476967587) (lf 126452897726528) (lf 11476967587) (lf 11476967587)) (node (lf 69823350956079) (lf 1144013269855240244) (lf 69823350956079) (lf 69823350956079)) (node (lf 138553096569036) (lf 1022431475628900388) (lf 138553096569036) (lf 138553096569036))) (node (node (lf 7600842263877932630150) (lf 3309873) (lf 6493992592248802672672) (lf 7600842263877932630150)) (node (lf 12550791339) (lf 1144050653854679160) (lf 12550791339) (lf 12550791339)) (node (lf 56630687899719) (lf 1035953265466703936) (lf 56630687899719) (lf 56630687899719)) (node (lf 1044961022799544484) (lf 1022435876628267088) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10671546515) (lf 3375457) (lf 8191201142220318539824) (lf 10671546515)) (node (lf 62125695688745) (lf 1134993975838375966) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929432590) (lf 1026940569324912730) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389533805) (lf 8559955861018387841038) (lf 8389533805) (lf 8389533805))) (node (node (lf 1548437) (lf 1144001175697211422) (lf 1548437) (lf 1548437)) (node (lf 104465954128038) (lf 1026916379263500334) (lf 104465954128038) (lf 104465954128038)) (node (lf 14564368533) (lf 1022413882368851988) (lf 14564368533) (lf 14564368533)) (node (lf 7852564533) (lf 5682272796012252938260) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 548871) (lf 1007675) (lf 6789140490831622602772) (lf 548871)) (node (lf 52228882882575) (lf 95666571837486) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638710399003) (lf 1116988373153480750) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610110881943) (lf 1130517865746268182) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 1812062219) (lf 3227925) (lf 8191183113528157863958) (lf 1812062219)) (node (lf 8412526040113556504708) (lf 1144027564110495822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592313) (lf 9150566947541339553850) (lf 4362592313) (lf 4362592313)) (node (lf 69825364418591) (lf 1022431476434206768) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 14026940557) (lf 3547567) (lf 7674692299359418548256) (lf 14026940557)) (node (lf 97318390243469) (lf 7822230222052832739358) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 963882477960216652) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498665) (lf 6493920523659648335884) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12416393365) (lf 3375473) (lf 7674701321951836094524) (lf 12416393365)) (node (lf 1466419) (lf 837764096207568940) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 138001326563388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 7010456380421731205134) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 1335435) (lf 140204511576254) (lf 8560172037099036901396) (lf 1335435)) (node (lf 105014032031895) (lf 981883683739484212) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224218816401005428890) (lf 1116991671687970868) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048106303450790821912) (lf 1130517866014703642) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 81000834017446539126980612) (lf 3522847) (lf 6493974574551758274586) (lf 81000834017446539126980612)) (node (lf 3288670247) (lf 1035947770123173978) (lf 3288670247) (lf 3288670247)) (node (lf 4765294659) (lf 1135019264605519936) (lf 4765294659) (lf 4765294659)) (node (lf 6376071201) (lf 1022421581634715708) (lf 6376071201) (lf 6376071201))) (node (node (lf 12013756563) (lf 3457357) (lf 8560262115688654241824) (lf 12013756563)) (node (lf 26941189316623) (lf 1116979577060065310) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698537163) (lf 9371909873022863589454) (lf 14698537163) (lf 14698537163)) (node (lf 136355080093864) (lf 8559982881516640485388) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 14698143899) (lf 3441021) (lf 8560289158177139441734) (lf 14698143899)) (node (lf 33538930286629) (lf 8486421102795223040044) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167571) (lf 1022431474018287628) (lf 5839167571) (lf 5839167571)) (node (lf 7584161873) (lf 8191075022739054264334) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 188423) (lf 991297) (lf 8191048005539336503318) (lf 188423)) (node (lf 2214846489) (lf 1116994971095728186) (lf 2214846489) (lf 2214846489)) (node (lf 139100906021045) (lf 963869283820683316) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967070875) (lf 936836690067718176) (lf 14967070875) (lf 14967070875))) (node (node (lf 81605370723245044590043142) (lf 3260711) (lf 8191147086930162090010) (lf 81605370723245044590043142)) (node (lf 12416589993) (lf 1144040758115811430) (lf 12416589993) (lf 12416589993)) (node (lf 97926681115941660810297348) (lf 981902372551442496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859779) (lf 1022425980218163268) (lf 1859779) (lf 1859779))) (node (node (lf 1237015) (lf 3490135) (lf 7674692302657953431590) (lf 1237015)) (node (lf 131403384938639) (lf 8412679154799943008286) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432077) (lf 1144030862041284692) (lf 14027432077) (lf 14027432077)) (node (lf 1958115) (lf 8560081960708442816524) (lf 1958115) (lf 1958115))) (node (node (lf 10403094669) (lf 86870478815262) (lf 10403094669) (lf 10403094669)) (node (lf 846776247694688404) (lf 9372080991117006307372) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12544308436063486623812) (lf 1022421578547707918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056403) (lf 8191201123528620867598) (lf 2056403) (lf 2056403)))) (node (node (node (lf 598057) (lf 3326217) (lf 7674584207470803320854) (lf 598057)) (node (lf 1351717) (lf 9060614208) (lf 1351717) (lf 1351717)) (node (lf 69823216705567) (lf 981886979388473402) (lf 69823216705567) (lf 69823216705567)) (node (lf 8523604059) (lf 1022413883576811558) (lf 8523604059) (lf 8523604059))) (node (node (lf 1140973581) (lf 3522869) (lf 6494001599448057430048) (lf 1140973581)) (node (lf 6862972516324592599178) (lf 6641602572536254922782) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217821732469624815622) (lf 1144039658134208576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 65427989127239) (lf 1022439175700070488) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 7895918115861830975622) (lf 3457381) (lf 8191210149419573297200) (lf 7895918115861830975622)) (node (lf 35737416605713) (lf 6641611587432091074604) (lf 35737416605713) (lf 35737416605713)) (node (lf 122609573945543) (lf 1135026961187209306) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693645) (lf 6124994650483552600078) (lf 7315693645) (lf 7315693645))) (node (node (lf 18144022454295) (lf 94566925991980) (lf 18144022454295) (lf 18144022454295)) (node (lf 104465551376534) (lf 1144009971319963694) (lf 104465551376534) (lf 104465551376534)) (node (lf 1761367) (lf 846758100450377748) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 7305586274501646270484) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 286739) (lf 2056379) (lf 6936768486617095995412) (lf 286739)) (node (lf 86441664369572064459407374) (lf 1026916381478387758) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558541550665754) (lf 7822257255745224917044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 118211661586583) (lf 1022407285701640218) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 11476770955) (lf 3162391) (lf 8191201127926667378710) (lf 11476770955)) (node (lf 88859811084653856798556166) (lf 1026938371845161046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738222010417) (lf 1035930176393625658) (lf 35738222010417) (lf 35738222010417)) (node (lf 140202699612367) (lf 1022439173015715888) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 7674638256168252850316) (lf 3227973) (lf 7305766425083811184672) (lf 7674638256168252850316)) (node (lf 130304007577741) (lf 9297969747952281223198) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094345) (lf 1026932872743518284) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 8559955859918876213260) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14564139161) (lf 3359091) (lf 8560226102284798001212) (lf 14564139161)) (node (lf 3959840787) (lf 954857684640202796) (lf 3959840787) (lf 3959840787)) (node (lf 5436465225) (lf 1022401787203895308) (lf 5436465225) (lf 5436465225)) (node (lf 8523735119) (lf 8191048001141289992206) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1597603) (lf 1040509) (lf 8560226080294565445652) (lf 1597603)) (node (lf 122608365592731) (lf 98963563118599) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222026797) (lf 918833287546896436) (lf 35738222026797) (lf 35738222026797)) (node (lf 136354006221012) (lf 1022407286104293408) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 11610988683) (lf 3277089) (lf 7305631313796454940698) (lf 11610988683)) (node (lf 3825541157) (lf 1144034161046044762) (lf 3825541157) (lf 3825541157)) (node (lf 14161584323) (lf 1026933971449659456) (lf 14161584323) (lf 14161584323)) (node (lf 729169) (lf 1022425979681292348) (lf 729169) (lf 729169))) (node (node (lf 46732801122323) (lf 3440975) (lf 6936768495413189017636) (lf 46732801122323)) (node (lf 91277957943850287122169870) (lf 8412634118803669221406) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8043708269824413548682) (lf 9371981930616901648462) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 893003) (lf 6789122472035066576908) (lf 893003) (lf 893003))) (node (node (lf 14698111115) (lf 3383707) (lf 14698111115) (lf 14698111115)) (node (lf 93091568025198314593337380) (lf 927836088755142700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 1044959917515800588) (lf 14430150867) (lf 14430150867)) (node (lf 111225344864161882050265136) (lf 7674584203072756809742) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1237127) (lf 3227907) (lf 6493974572352735019030) (lf 1237127)) (node (lf 4362346521) (lf 1144016568860000314) (lf 4362346521) (lf 4362346521)) (node (lf 16980091061) (lf 9298140896832749518900) (lf 16980091061) (lf 16980091061)) (node (lf 16980336853) (lf 1022408385884373028) (lf 16980336853) (lf 16980336853))) (node (node (lf 113809185431691) (lf 3440941) (lf 7674692296060883664922) (lf 113809185431691)) (node (lf 3154485291) (lf 138546787516423) (lf 3154485291) (lf 3154485291)) (node (lf 125907840311491) (lf 1135024762163740736) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 1044959921273897028) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 84023517438318590189256710) (lf 3342681) (lf 7674674293757002055728) (lf 84023517438318590189256710)) (node (lf 8781505959783715651726) (lf 8412697169198452523038) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 8486529212276024311894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 7969840193544191967244) (lf 1859787) (lf 1859787))) (node (node (lf 1548443) (lf 963857190602063902) (lf 1548443) (lf 1548443)) (node (lf 12416606359) (lf 837765195719196718) (lf 12416606359) (lf 12416606359)) (node (lf 12544308436063486509076) (lf 1022435872199081998) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1728691) (lf 8560145012202737745934) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1384583) (lf 3244301) (lf 7674593214670058078230) (lf 1384583)) (node (lf 88253503491431971867082756) (lf 138547525812288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 1116994970222854202) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 1022425978204897318) (lf 6376054815) (lf 6376054815))) (node (node (lf 2214731789) (lf 3277113) (lf 7010555469509138186272) (lf 2214731789)) (node (lf 26941055082509) (lf 7822194193255813709854) (lf 26941055082509) (lf 26941055082509)) (node (lf 127007486173379) (lf 1144040757645852736) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563297027211302) (lf 5534662810227242549260) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3825410071) (lf 3457383) (lf 7674737344151785357360) (lf 3825410071)) (node (lf 91880723694654925561987088) (lf 7895990184446622285868) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 131405666967695) (lf 9150621013826612281444) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315497005) (lf 7010438366023221690382) (lf 7315497005) (lf 7315497005))) (node (node (lf 18144022421519) (lf 1026915281966759980) (lf 18144022421519) (lf 18144022421519)) (node (lf 66524279119913) (lf 927837188266770478) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232775720983) (lf 1022425976996937748) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121032793) (lf 6493947549655459119124) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 1204357) (lf 139105000063164) (lf 7969786154746709934100) (lf 1204357)) (node (lf 122606352326811) (lf 1116988374160179246) (lf 122606352326811) (lf 122606352326811)) (node (lf 105016045559987) (lf 918833285130879028) (lf 105016045559987) (lf 105016045559987)) (node (lf 972895731106496662) (lf 846761398985261082) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 13624270987) (lf 3293463) (lf 7969876227838769135638) (lf 13624270987)) (node (lf 11745435815) (lf 1117010363385823237) (lf 11745435815) (lf 11745435815)) (node (lf 4362575921) (lf 927853678659469376) (lf 4362575921) (lf 4362575921)) (node (lf 122609976598687) (lf 1022420481854636088) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1812127763) (lf 3162439) (lf 8560172043696106668064) (lf 1812127763)) (node (lf 6936768500368374268044) (lf 918821190502973470) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167996939) (lf 1117004865827897420) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205487591464) (lf 7231799293808627335180) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 50031738740763) (lf 3506547) (lf 8560181067388035842110) (lf 50031738740763)) (node (lf 12148170899) (lf 1035922479140831276) (lf 12148170899) (lf 12148170899)) (node (lf 7583965257) (lf 1022408384273760268) (lf 7583965257) (lf 7583965257)) (node (lf 16040911055) (lf 6493974567954688507918) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 172037) (lf 1040449) (lf 6051225692985136201750) (lf 172037)) (node (lf 122608365592719) (lf 102263641604154) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860077) (lf 927840486801653812) (lf 68723570860077) (lf 68723570860077)) (node (lf 136354006204568) (lf 1022418281220735008) (lf 136354006204568) (lf 136354006204568))) (node (node (lf 7527046280383705464964) (lf 3195173) (lf 8560009910810986151962) (lf 7527046280383705464964)) (node (lf 7046897705) (lf 125353251962980) (lf 7046897705) (lf 7046897705)) (node (lf 1613893) (lf 1144027563506122816) (lf 1613893) (lf 1613893)) (node (lf 1585318751787155488) (lf 999902478013808700) (lf 1585318751787155488) (lf 1585318751787155488))) (node (node (lf 83418980840614172431630340) (lf 3375445) (lf 7674674287159932289060) (lf 83418980840614172431630340)) (node (lf 105015240155303) (lf 8486430102297896402974) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124497688531386380) (lf 963886876006727764) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811051) (lf 7969714092754625363980) (lf 811051) (lf 811051))) (node (node (lf 120409073901723) (lf 3539327) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740197) (lf 963864885774172204) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698602707) (lf 1022405085873045518) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 7674638246268285353998) (lf 974947) (lf 974947)))) (node (node (node (lf 204807) (lf 3514795) (lf 7231844335302459260950) (lf 204807)) (node (lf 88521290481808) (lf 113258757996608) (lf 88521290481808) (lf 88521290481808)) (node (lf 35738356244527) (lf 1035926877858742324) (lf 35738356244527) (lf 35738356244527)) (node (lf 16980287693) (lf 1022420480512458788) (lf 16980287693) (lf 16980287693))) (node (node (lf 113811198697611) (lf 3522863) (lf 7969930273233320935450) (lf 113811198697611)) (node (lf 11611234467) (lf 139646433361927) (lf 11611234467) (lf 11611234467)) (node (lf 1026937276495052932) (lf 119854284357696) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307766132901) (lf 1022439174492110918) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 87421443301523) (lf 3473755) (lf 7231970450385677025328) (lf 87421443301523)) (node (lf 26941189365801) (lf 9150611968144450551838) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232238784527) (lf 1117010363386036310) (lf 52232238784527) (lf 52232238784527)) (node (lf 1663147) (lf 5682263785514463297550) (lf 1663147) (lf 1663147))) (node (node (lf 12684894349) (lf 86870479208478) (lf 12684894349) (lf 12684894349)) (node (lf 12819259559) (lf 927837185984954414) (lf 12819259559) (lf 12819259559)) (node (lf 14295916741) (lf 1022405086275698708) (lf 14295916741) (lf 14295916741)) (node (lf 8121131061) (lf 8560226076996030562318) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1253521) (lf 3162383) (lf 7231916392896497319958) (lf 1253521)) (node (lf 99517413499043) (lf 112159246647372) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 918836586081779770) (lf 17114325167) (lf 17114325167)) (node (lf 52232909938767) (lf 1044959919260631078) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 5436088337) (lf 3391803) (lf 7969786161343779700768) (lf 5436088337)) (node (lf 90673421238059478307651620) (lf 783713200876404766) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035941177349128326) (lf 1135043453861691456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071984270166999238) (lf 6789041407241773760524) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 5972893717) (lf 3309929) (lf 8191291214212866113584) (lf 5972893717)) (node (lf 97318524526761) (lf 9371729710346070769708) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609439662223) (lf 9298276031209849946212) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484301) (lf 7969669057857863204878) (lf 16980484301) (lf 16980484301))) (node (node (lf 52229017165839) (lf 1135001673023848492) (lf 52229017165839) (lf 52229017165839)) (node (lf 94300641436780481642561560) (lf 963865985285799982) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 65427317907479) (lf 1130531059751780372) (lf 65427317907479) (lf 65427317907479)) (node (lf 136904835801273) (lf 6125039689778361270292) (lf 136904835801273) (lf 136904835801273)))))) (node (node (node (node (node (lf 286725) (lf 1024123) (lf 8191075026037589147668) (lf 286725)) (node (lf 34636696870927) (lf 837765197128482862) (lf 34636696870927) (lf 34636696870927)) (node (lf 136901614280873) (lf 1026916380069101614) (lf 136901614280873) (lf 136901614280873)) (node (lf 119311441748167) (lf 1022424877619511318) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 1006739467) (lf 3326223) (lf 8560081966206000955414) (lf 1006739467)) (node (lf 6641602578041397330052) (lf 113258758275150) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356260897) (lf 9371900854828492554298) (lf 35738356260897) (lf 35738356260897)) (node (lf 69825364451359) (lf 1022424879364341808) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 14026940559) (lf 3309885) (lf 8191183119025716002848) (lf 14026940559)) (node (lf 103915460059301) (lf 6862999530218191224862) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436416071) (lf 927853680941187148) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 5903624713299868942348) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12416393367) (lf 3506539) (lf 8191291218610912624696) (lf 12416393367)) (node (lf 97318457409680) (lf 810742498443296812) (lf 97318457409680) (lf 97318457409680)) (node (lf 8781587041621250719886) (lf 1144050653250650224) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211047) (lf 6125012664882062114830) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 1335431) (lf 140203773386943) (lf 7674692292762348781588) (lf 1335431)) (node (lf 122606352326799) (lf 918833288956182580) (lf 122606352326799) (lf 122606352326799)) (node (lf 9224227824150620029098) (lf 1026919677798383668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426882133) (lf 1022425977399590938) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 42334217707533) (lf 3408159) (lf 8560262110191096102934) (lf 42334217707533)) (node (lf 8486285992611741450374) (lf 1026940570734198874) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362477601) (lf 1035940071326974016) (lf 4362477601) (lf 4362477601)) (node (lf 1144036915530023070) (lf 1044959920468590648) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 10403111059) (lf 3342663) (lf 8191291205416773091360) (lf 10403111059)) (node (lf 8707709976289488437388) (lf 1026907583170478110) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698520779) (lf 8412679181188222074958) (lf 14698520779) (lf 14698520779)) (node (lf 136355080093924) (lf 5903651734897633214476) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10671579283) (lf 3219847) (lf 8191327254005001420868) (lf 10671579283)) (node (lf 12550824083) (lf 7600977387255553949740) (lf 12550824083) (lf 12550824083)) (node (lf 14027440272) (lf 1022421578413490188) (lf 14027440272) (lf 14027440272)) (node (lf 62129856913489) (lf 7305631307199385174030) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1351813) (lf 1024065) (lf 7231817313704694988822) (lf 1351813)) (node (lf 8191210140627843072142) (lf 1026922978548154426) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11658900736126696718380) (lf 954862084565925940) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 12765696388194831515674) (lf 1130511269347491872) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 81604190059559036492267526) (lf 3162407) (lf 7010555466210603302938) (lf 81604190059559036492267526)) (node (lf 11879653541) (lf 126451354222597) (lf 11879653541) (lf 11879653541)) (node (lf 55531042086981) (lf 1117009263874179136) (lf 55531042086981) (lf 55531042086981)) (node (lf 811043) (lf 1022431477373730878) (lf 811043) (lf 811043))) (node (node (lf 12147957909) (lf 3408215) (lf 8560289139485441769508) (lf 12147957909)) (node (lf 131403519221903) (lf 9150539910550412492830) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432133) (lf 1035944470044786772) (lf 14027432133) (lf 14027432133)) (node (lf 2056429) (lf 7305703363693911605260) (lf 2056429) (lf 2056429))) (node (node (lf 10805797005) (lf 810734803271188510) (lf 10805797005) (lf 10805797005)) (node (lf 846777897163571364) (lf 1026915280557473836) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8043744303020015894674) (lf 1022418280012775438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 8191183109130111352846) (lf 679987) (lf 679987)))) (node (node (node (lf 598033) (lf 3227913) (lf 8560009908611962896406) (lf 598033)) (node (lf 12013838499) (lf 7516717061) (lf 12013838499) (lf 12013838499)) (node (lf 69823350956063) (lf 918836583665762362) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 1022439172210409508) (lf 1826911) (lf 1826911))) (node (node (lf 7600842271574581174406) (lf 3375413) (lf 6789140497428692369440) (lf 7600842271574581174406)) (node (lf 11745452171) (lf 1144052852743716988) (lf 11745452171) (lf 11745452171)) (node (lf 56630687948871) (lf 125351842578496) (lf 56630687948871) (lf 56630687948871)) (node (lf 1062975421309026468) (lf 1022439175163199568) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 118208171532435) (lf 3514795) (lf 8560136023695180660784) (lf 118208171532435)) (node (lf 35737416622097) (lf 1144001175227334686) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644899552838074382) (lf 9150612001129799385178) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194637) (lf 5682272792713718054926) (lf 7584194637) (lf 7584194637))) (node (node (lf 1548429) (lf 783720902088310828) (lf 1548429) (lf 1548429)) (node (lf 104465954128022) (lf 95665028333614) (lf 104465954128022) (lf 104465954128022)) (node (lf 119311307415701) (lf 1130500273425743892) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 5903633724897170210836) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 155659) (lf 2072827) (lf 7674584206371291693076) (lf 155659)) (node (lf 52231030431767) (lf 918829990421299246) (lf 52231030431767) (lf 52231030431767)) (node (lf 33539064422427) (lf 1135002771931398190) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311441649815) (lf 1022439171270885398) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 80396297311661228071944203) (lf 3277077) (lf 8560117995003019984918) (lf 80396297311661228071944203)) (node (lf 8412526040113757855876) (lf 1035944469373550597) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356162593) (lf 8486529196882861523002) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099727) (lf 936845487771353136) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 11879587985) (lf 3359043) (lf 7969840204539308245024) (lf 11879587985)) (node (lf 130304007577765) (lf 8043591150937750011934) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973286981) (lf 9298122895628379537484) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642343) (lf 6789068428839538032652) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14563877013) (lf 3408241) (lf 7969876248729490063420) (lf 14563877013)) (node (lf 3959857203) (lf 9297996777246626889772) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 1022395190134030348) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 7231817309306648477710) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1597579) (lf 1148555359906676926) (lf 8560181044298291658772) (lf 1597579)) (node (lf 122606218076311) (lf 1026919680013271092) (lf 122606218076311) (lf 122606218076311)) (node (lf 9224227823600260169882) (lf 1135006070465888308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136903762043093) (lf 1022439171539320858) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 9887797121270128132100) (lf 3178785) (lf 6789122479731647971354) (lf 9887797121270128132100)) (node (lf 3825541159) (lf 119855828041818) (lf 3825541159) (lf 3825541159)) (node (lf 97322144410151951708749891) (lf 1144026463994478656) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 778321) (lf 882808887701962812) (lf 778321) (lf 778321))) (node (node (lf 14161240211) (lf 3490125) (lf 8560289137286418513952) (lf 14161240211)) (node (lf 34637904994319) (lf 1134993975837982750) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893197963) (lf 981897975981359182) (lf 13893197963) (lf 13893197963)) (node (lf 136355080077480) (lf 6051252709085342334988) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 12550627475) (lf 3473789) (lf 8191327260602071187536) (lf 12550627475)) (node (lf 33538930286613) (lf 918828889500385324) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107603027) (lf 1022435872064864268) (lf 6107603027) (lf 6107603027)) (node (lf 7584161841) (lf 8560009904213916385294) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 319495) (lf 925761) (lf 8559982887014198624278) (lf 319495)) (node (lf 35736342749201) (lf 1116994971229945914) (lf 35736342749201) (lf 35736342749201)) (node (lf 12685107373) (lf 9150548929844295155764) (lf 12685107373) (lf 12685107373)) (node (lf 14698569883) (lf 1022431475360464928) (lf 14698569883) (lf 14698569883))) (node (node (lf 81605370723245044522893318) (lf 3309863) (lf 8560081968405024210970) (lf 81605370723245044522893318)) (node (lf 15637815465) (lf 1144040758250029158) (lf 15637815465) (lf 15637815465)) (node (lf 97926681115943859833552900) (lf 1035945568885194816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1859747) (lf 1022431477776384068) (lf 1859747) (lf 1859747))) (node (node (lf 47830836387863) (lf 3178841) (lf 8560226090190170095654) (lf 47830836387863)) (node (lf 7010555477762724118670) (lf 963857189192777758) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 9372062998708729348180) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056431) (lf 7674674273965792755724) (lf 2056431) (lf 2056431))) (node (node (lf 1269909) (lf 918821194328277022) (lf 1269909) (lf 1269909)) (node (lf 846777897163456660) (lf 810743594733699118) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12544182333624451366932) (lf 1022424877082640398) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056371) (lf 8560136005003482988558) (lf 2056371) (lf 2056371)))) (node (node (node (lf 79791760605869320014184452) (lf 3457291) (lf 6494001593950499291158) (lf 79791760605869320014184452)) (node (lf 55528894275619) (lf 136348368306240) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216607263) (lf 1026922976333267002) (lf 69823216607263) (lf 69823216607263)) (node (lf 6376087583) (lf 846767996055027750) (lf 6376087583) (lf 6376087583))) (node (node (lf 2214731791) (lf 3178809) (lf 7674593220167616217120) (lf 2214731791)) (node (lf 1417261) (lf 6862963501421172195358) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768226848774) (lf 126451354222656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427989127207) (lf 1044959922616074328) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1253401) (lf 3506533) (lf 7305793455477668479024) (lf 1253401)) (node (lf 62126769446957) (lf 6862972516317008347180) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858267791) (lf 1144034160576168026) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693613) (lf 6493929531958414721038) (lf 7315693613) (lf 7315693613))) (node (node (lf 18144022454287) (lf 918828890909671468) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515577) (lf 7600977388355065577518) (lf 1515577) (lf 1515577)) (node (lf 52232775721043) (lf 1022420479438716948) (lf 52232775721043) (lf 52232775721043)) (node (lf 7986798679) (lf 7674521155976508391444) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 548899) (lf 2072701) (lf 7231916391796985692180) (lf 548899)) (node (lf 88521357615255) (lf 95666438012974) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124558541550600218) (lf 8412553066105004310580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976533143) (lf 1022408385213284378) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 13624254603) (lf 3211543) (lf 8560136009401529499670) (lf 13624254603)) (node (lf 10847144904496058220550) (lf 1035945571099918422) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738222010401) (lf 1116994970223247418) (lf 35738222010401) (lf 35738222010401)) (node (lf 122610245034143) (lf 1130525564072607792) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 1204243) (lf 3260741) (lf 7674701306558673305632) (lf 1204243)) (node (lf 103915460010125) (lf 837756396404949022) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047159881) (lf 9371972922318135263308) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738601) (lf 5682272791614206427148) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7969822190145161576596) (lf 3391859) (lf 7674728344649111994430) (lf 7969822190145161576596)) (node (lf 1482931) (lf 963864884029161516) (lf 1482931) (lf 1482931)) (node (lf 7583965263) (lf 1022405085738827788) (lf 7583965263) (lf 7583965263)) (node (lf 8523735087) (lf 8559982882616152113166) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 7158066364012550996100) (lf 8523817073) (lf 8560262109091584475156) (lf 7158066364012550996100)) (node (lf 105014031999119) (lf 1116991672560844852) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723839311931) (lf 9298077846437966217268) (lf 68723839311931) (lf 68723839311931)) (node (lf 119311374647448) (lf 1022408385615937568) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 112711552835723) (lf 3359011) (lf 7674566195271317061658) (lf 112711552835723)) (node (lf 7046766629) (lf 1035953265466703877) (lf 7046766629) (lf 7046766629)) (node (lf 14161600707) (lf 113257214492736) (lf 14161600707) (lf 14161600707)) (node (lf 5973352481) (lf 936852083230507068) (lf 5973352481) (lf 5973352481))) (node (node (lf 46732801155093) (lf 3457359) (lf 7231916400593078714404) (lf 46732801155093)) (node (lf 91277957943849737030778894) (lf 918821192918990878) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 1117005965339525198) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 6936696424625011425292) (lf 892971) (lf 892971))) (node (node (lf 14698373275) (lf 3408255) (lf 14698373275) (lf 14698373275)) (node (lf 93091568025198314593337364) (lf 7896161321232462676012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698586323) (lf 1022398488803180558) (lf 14698586323) (lf 14698586323)) (node (lf 958563) (lf 6936768483318561112078) (lf 958563) (lf 958563)))) (node (node (node (lf 1368199) (lf 3260675) (lf 6789122477532624715798) (lf 1368199)) (node (lf 4362346513) (lf 112159112134720) (lf 4362346513) (lf 4362346513)) (node (lf 16980091053) (lf 1026919678603984948) (lf 16980091053) (lf 16980091053)) (node (lf 1794261) (lf 1022413883442593828) (lf 1794261) (lf 1794261))) (node (node (lf 113811198713999) (lf 3457325) (lf 7674701303260138422298) (lf 113811198713999)) (node (lf 3959791659) (lf 138547525812336) (lf 3959791659) (lf 3959791659)) (node (lf 125908377247941) (lf 1144031961552699456) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280644) (lf 1130531062973005892) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10256777027746147745798) (lf 3359067) (lf 8191183127821809025072) (lf 10256777027746147745798)) (node (lf 8781505959783715618958) (lf 981871587702292510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 1026938370301657174) (lf 1695823) (lf 1695823)) (node (lf 1859755) (lf 8560226075896518934540) (lf 1859755) (lf 1859755))) (node (node (lf 10805747853) (lf 981871589111578654) (lf 10805747853) (lf 10805747853)) (node (lf 12819308711) (lf 9297996778346138517550) (lf 12819308711) (lf 12819308711)) (node (lf 14564368595) (lf 1022439170734014478) (lf 14564368595) (lf 14564368595)) (node (lf 137454121795762) (lf 8560172033800502018062) (lf 137454121795762) (lf 137454121795762)))) (node (node (node (lf 1187973) (lf 3260685) (lf 6789194535126662774806) (lf 1187973)) (node (lf 88255274378863047984037892) (lf 139646903238720) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866543) (lf 1135009369000771642) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523604047) (lf 1022431475763118118) (lf 8523604047) (lf 8523604047))) (node (node (lf 3288473613) (lf 3309881) (lf 7231916398394055458848) (lf 3288473613)) (node (lf 33538393350157) (lf 8043555122140730982430) (lf 33538393350157) (lf 33538393350157)) (node (lf 127008023044291) (lf 136347495825472) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 5903597691702104670220) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5972893719) (lf 3506535) (lf 8191246178216592326704) (lf 5972893719)) (node (lf 91882494582086001678942224) (lf 8043564137036567134252) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609439695047) (lf 1117018059967430756) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980484325) (lf 7231799294908138962958) (lf 16980484325) (lf 16980484325))) (node (node (lf 34636831121431) (lf 1035922479140667397) (lf 34636831121431) (lf 34636831121431)) (node (lf 11511056563710483300376) (lf 9371873826633658515502) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 48934106488855) (lf 1022431474555158548) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121032761) (lf 7305604288900155785236) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 8191147083631627206676) (lf 1335429)) (node (lf 88521357582479) (lf 1135002772669693998) (lf 88521357582479) (lf 88521357582479)) (node (lf 105016045559979) (lf 927840484519837748) (lf 105016045559979) (lf 105016045559979)) (node (lf 999917878962077846) (lf 1022420479841370138) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 11476885643) (lf 3326231) (lf 7674737329858134196246) (lf 11476885643)) (node (lf 11745419427) (lf 1117010364258517078) (lf 11745419427) (lf 11745419427)) (node (lf 4362575905) (lf 954875276826345536) (lf 4362575905) (lf 4362575905)) (node (lf 140202699579551) (lf 1022421581366280248) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 10134659219) (lf 3211591) (lf 7674737335355692335136) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 927828389891932190) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 1135019264605814860) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205353373736) (lf 7305586270103599759372) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 50031738707987) (lf 3539315) (lf 8191291221909447508030) (lf 50031738707987)) (node (lf 1532083) (lf 94565516705836) (lf 1532083) (lf 1532083)) (node (lf 114912858316945) (lf 1022413881831981068) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911023) (lf 6789122473134578204686) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 303109) (lf 8389599345) (lf 6125012669280108625942) (lf 303109)) (node (lf 7010483411371519295630) (lf 918836587491065914) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977645) (lf 9298086853637220974644) (lf 35738221977645) (lf 35738221977645)) (node (lf 1794139) (lf 1130504672277626912) (lf 1794139) (lf 1794139))) (node (node (lf 1171471) (lf 3227941) (lf 6493992588950267789338) (lf 1171471)) (node (lf 11342766245) (lf 125353386180708) (lf 11342766245) (lf 11342766245)) (node (lf 55530505150531) (lf 963886874261880896) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 1022439173821022268) (lf 1859683) (lf 1859683))) (node (node (lf 10182981059645083369476) (lf 3424597) (lf 7674692301558441803812) (lf 10182981059645083369476)) (node (lf 97318524477583) (lf 927828392173748254) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124496039062568972) (lf 981901274516242516) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 614443) (lf 8560009903114404757516) (lf 614443) (lf 614443))) (node (node (lf 120409073868947) (lf 8926003207) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995749) (lf 9371909854331165917228) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134467) (lf 1022407284896333838) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 8191147080333092323342) (lf 974931) (lf 974931)))) (node (node (node (lf 204805) (lf 3547567) (lf 7305631311597431685142) (lf 204805)) (node (lf 2617548835) (lf 117656804573248) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244511) (lf 9298194940028278063156) (lf 35738356244511) (lf 35738356244511)) (node (lf 1745101) (lf 1022421580024102948) (lf 1745101) (lf 1745101))) (node (node (lf 113811198828687) (lf 3211569) (lf 8191291202118238208026) (lf 113811198828687)) (node (lf 12550774955) (lf 139647037456496) (lf 12550774955) (lf 12550774955)) (node (lf 1026937276964839556) (lf 1117012562409111616) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108474179749) (lf 1044959921408114758) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 118207768879251) (lf 3490139) (lf 7305757426680649449520) (lf 118207768879251)) (node (lf 35737416622125) (lf 9371972897029367824414) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232104501263) (lf 1135024762163953750) (lf 52232104501263) (lf 52232104501263)) (node (lf 9224444023323630321834) (lf 5903624714399380570126) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1319053) (lf 1116979577932939294) (lf 1319053) (lf 1319053)) (node (lf 12819259543) (lf 954858784151830574) (lf 12819259543) (lf 12819259543)) (node (lf 14295916693) (lf 1130491477332590612) (lf 14295916693) (lf 14295916693)) (node (lf 8389566549) (lf 8191327224318187470862) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1384593) (lf 3211535) (lf 7305703369191469744150) (lf 1384593)) (node (lf 125906229436579) (lf 1144026463994478597) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325151) (lf 9371864826031473524794) (lf 17114325151) (lf 17114325151)) (node (lf 69825364451415) (lf 1022418282294476848) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 5436219409) (lf 3440955) (lf 8191147090228696973344) (lf 5436219409)) (node (lf 90673421238057828838834188) (lf 7527055295275178770462) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1035945575395639430) (lf 1144050653250650176) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1071984270166999206) (lf 6936615359831718608908) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3825475609) (lf 3342697) (lf 8560226095687728234544) (lf 3825475609)) (node (lf 97318524526737) (lf 6862999537914772619308) (lf 97318524526737) (lf 97318524526737)) (node (lf 131405532684431) (lf 1135033558256975974) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484269) (lf 8191029986742780477454) (lf 16980484269) (lf 16980484269))) (node (node (lf 52231030448159) (lf 1144008871808172037) (lf 52231030448159) (lf 52231030448159)) (node (lf 12416622745) (lf 9371909855430677545006) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151174) (lf 1022401787874983958) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712007896) (lf 6493974571253223391252) (lf 16712007896) (lf 16712007896)))))) (node (node (node (node (node (lf 90119) (lf 1040507) (lf 8560009907512451268628) (lf 90119)) (node (lf 52228882915343) (lf 837765197262700590) (lf 52228882915343) (lf 52228882915343)) (node (lf 1116994424494424216) (lf 1035923579323858990) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 119311441748119) (lf 1022425977131155478) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 1812045835) (lf 3178773) (lf 6936804516513626652694) (lf 1812045835)) (node (lf 8412490009117514285188) (lf 1117005966212005966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356228145) (lf 963872582355566650) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825364418639) (lf 1022425978875985968) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 10805715085) (lf 3350935) (lf 8560118000500578123808) (lf 10805715085)) (node (lf 95119232770189) (lf 810734798640676894) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286983) (lf 9298086866831360507980) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755045) (lf 6051198665889813790732) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14563877015) (lf 3539307) (lf 8560262128882793775160) (lf 14563877015)) (node (lf 97318457376912) (lf 9297969755648862617644) (lf 97318457376912) (lf 97318457376912)) (node (lf 8781650092566125297806) (lf 1144052852273938544) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523751535) (lf 6493947546356924235790) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 1597575) (lf 140204511707358) (lf 8560136008302017871892) (lf 1597575)) (node (lf 122608365609119) (lf 927840488210939956) (lf 122608365609119) (lf 122608365609119)) (node (lf 9224227824150620029082) (lf 1035926877187342388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901719) (lf 1130512368456482842) (lf 8120901719) (lf 8120901719))) (node (node (lf 9887652990688889487364) (lf 3473695) (lf 8560289131788860375062) (lf 9887652990688889487364)) (node (lf 1384489) (lf 1026940570868416602) (lf 1384489) (lf 1384489)) (node (lf 96716463925156082222497824) (lf 112157702848576) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6376071249) (lf 1130531062167699512) (lf 6376071249) (lf 6376071249))) (node (node (lf 12013723795) (lf 3375437) (lf 8560226086891635212320) (lf 12013723795)) (node (lf 1433647) (lf 1035914782559436830) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 963883577471844430) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542568) (lf 6493947545257412608012) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10671579275) (lf 3375485) (lf 8560289157077627813956) (lf 10671579275)) (node (lf 1482805) (lf 7822338316140471222316) (lf 1482805) (lf 1482805)) (node (lf 14027423888) (lf 1022424876948422668) (lf 14027423888) (lf 14027423888)) (node (lf 7584194641) (lf 7674566188674247294990) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 1613957) (lf 991345) (lf 7305604289999667413014) (lf 1613957)) (node (lf 8191210140077751713934) (lf 102262098051077) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665325) (lf 9150539922645040398388) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825607806998102042) (lf 1022425977802244128) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 81605370651179753903570950) (lf 3211559) (lf 7231916395095520575514) (lf 81605370651179753903570950)) (node (lf 12416524453) (lf 126452897808486) (lf 12416524453) (lf 12416524453)) (node (lf 97926090784102505085681668) (lf 1135023662652096576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 1022439173955239998) (lf 1876195) (lf 1876195))) (node (node (lf 14295670933) (lf 3424599) (lf 6936768496512700645414) (lf 14295670933)) (node (lf 105015105904783) (lf 9371900839435329765406) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724033677) (lf 1117009263874408532) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 7674638245168773726220) (lf 1941707) (lf 1941707))) (node (node (lf 12684894363) (lf 837756401035460638) (lf 12684894363) (lf 12684894363)) (node (lf 846777897163571348) (lf 1135001672419770412) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1744981) (lf 846754801915494414) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 7231970431693979353102) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 335897) (lf 3260681) (lf 6493992586751244533782) (lf 335897)) (node (lf 12013887651) (lf 8926396480) (lf 12013887651) (lf 12013887651)) (node (lf 34638576082975) (lf 954865381221597242) (lf 34638576082975) (lf 34638576082975)) (node (lf 6376087639) (lf 1130525563267301412) (lf 6376087639) (lf 6376087639))) (node (node (lf 7600842271574514024582) (lf 3424565) (lf 7674584212968361459744) (lf 7600842271574514024582)) (node (lf 12550758563) (lf 1144052852877934716) (lf 12550758563) (lf 12550758563)) (node (lf 98530627489893313900199942) (lf 1117018059967332416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 1044959922079203408) (lf 1892455) (lf 1892455))) (node (node (lf 14429642899) (lf 3375461) (lf 7305766433879904206896) (lf 14429642899)) (node (lf 62126769446959) (lf 9298275992726942973982) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609573945547) (lf 1035947768579670106) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584194605) (lf 5903633721598635327502) (lf 7584194605) (lf 7584194605))) (node (node (lf 846764701211852940) (lf 810742499852582956) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 101167016493206) (lf 1116988373153087534) (lf 101167016493206) (lf 101167016493206)) (node (lf 14295802005) (lf 1022418280415428628) (lf 14295802005) (lf 14295802005)) (node (lf 8121147479) (lf 6493929535256949604372) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 286731) (lf 2089211) (lf 8560036929110215540756) (lf 286731)) (node (lf 86441664369572614550798358) (lf 963865986695086126) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638576050203) (lf 1144009971320356910) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631495) (lf 1044959918186889238) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 9597722763) (lf 3293461) (lf 7674692293861860409366) (lf 9597722763)) (node (lf 1368103) (lf 116557293158484) (lf 1368103) (lf 1368103)) (node (lf 4362592305) (lf 1026922977138868282) (lf 4362592305) (lf 4362592305)) (node (lf 140202699612375) (lf 1130517867491098672) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 14027071633) (lf 3178821) (lf 8191201133424225517600) (lf 14027071633)) (node (lf 103915728511117) (lf 8412526032412612132894) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028805) (lf 981896876469731404) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 7231790286609372577804) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12416458905) (lf 3457393) (lf 7969930291925018607676) (lf 12416458905)) (node (lf 3557187603) (lf 918828887084367916) (lf 3557187603) (lf 3557187603)) (node (lf 5436465229) (lf 1022398488668962828) (lf 5436465229) (lf 5436465229)) (node (lf 7449927759) (lf 7305604285601620901902) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1335443) (lf 1148555359906676926) (lf 7969930269934786052116) (lf 1335443)) (node (lf 105014032031887) (lf 1035926877187244037) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548349) (lf 1144013269854847028) (lf 1548349) (lf 1548349)) (node (lf 136903762043033) (lf 1130525562596212762) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 9887797121270329483268) (lf 3211553) (lf 7010483408616565243930) (lf 9887797121270329483268)) (node (lf 7046766631) (lf 1117012563281772634) (lf 7046766631) (lf 7046766631)) (node (lf 13356277955) (lf 954876376337989696) (lf 13356277955) (lf 13356277955)) (node (lf 6376005665) (lf 1022424880169648188) (lf 6376005665) (lf 6376005665))) (node (node (lf 7748434236364146507923) (lf 3359055) (lf 7674593222366639472676) (lf 7748434236364146507923)) (node (lf 34637770711055) (lf 1144001175226941470) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698504387) (lf 1026933972255146062) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 6125039685380314759180) (lf 893027) (lf 893027))) (node (node (lf 14698111123) (lf 3506557) (lf 8560289163674697580624) (lf 14698111123)) (node (lf 31339638464533) (lf 9298077842039919706156) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 1022439170599796748) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 6493992582353198022670) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 581639) (lf 3162371) (lf 6051252714582900473878) (lf 581639)) (node (lf 2214846481) (lf 1135009369605242938) (lf 2214846481) (lf 2214846481)) (node (lf 16980091067) (lf 9298122882434240004148) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 1022435873407041568) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 87420906365067) (lf 3326247) (lf 7674674281662374150170) (lf 87420906365067)) (node (lf 15637881001) (lf 138546787516421) (lf 15637881001) (lf 15637881001)) (node (lf 97926681115943860034904068) (lf 117655261069376) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876069) (lf 1022435875822960708) (lf 1876069) (lf 1876069))) (node (node (lf 47830836371475) (lf 3211609) (lf 8560289140584953397286) (lf 47830836371475)) (node (lf 8781505959783715651750) (lf 9150548917749667250206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906480325) (lf 9372081013107238862932) (lf 15906480325) (lf 15906480325)) (node (lf 1958091) (lf 7231970430594467725324) (lf 1958091) (lf 1958091))) (node (node (lf 12684845197) (lf 927828393583034398) (lf 12684845197) (lf 12684845197)) (node (lf 12819308723) (lf 810743597954924590) (lf 12819308723) (lf 12819308723)) (node (lf 12544308436063486623764) (lf 1022425976594284558) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859795) (lf 7305766415188206534670) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1187975) (lf 3178765) (lf 6789149499130388987926) (lf 1187975)) (node (lf 55528894308389) (lf 136348502523968) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 1035930175722225722) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 1022420480646676518) (lf 6376054863) (lf 6376054863))) (node (node (lf 3288473615) (lf 3211577) (lf 6789194540624220913696) (lf 3288473615)) (node (lf 24741897609229) (lf 774706001621647390) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821735768159698950) (lf 1117019159478976576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 1044959923018727518) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1677910037) (lf 3408231) (lf 7674728336952530599984) (lf 1677910037)) (node (lf 62125695672337) (lf 783720897457799212) (lf 62125695672337) (lf 62125695672337)) (node (lf 131406606508239) (lf 9372063002007264231514) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389501005) (lf 6789077437138304417806) (lf 8389501005) (lf 8389501005))) (node (node (lf 34636831121435) (lf 954857687928700972) (lf 34636831121435) (lf 34636831121435)) (node (lf 35737953542169) (lf 918829989012013102) (lf 35737953542169) (lf 35737953542169)) (node (lf 52232775721031) (lf 1022421578950361108) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 8559964871516177481748) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050675347516) (lf 7305703368091958116372) (lf 77978150488493595035746308)) (node (lf 88521357615247) (lf 95666572230702) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178115550791936065562) (lf 837768494254080052) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999917878962176198) (lf 1130500273828397082) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 10403045515) (lf 3227927) (lf 7305793441184017317910) (lf 10403045515)) (node (lf 10847144907794660253702) (lf 117656670568534) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4362575929) (lf 1135009369001164858) (lf 4362575929) (lf 4362575929)) (node (lf 140202699612319) (lf 1044959919931719728) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1543675923) (lf 3293509) (lf 7305793446681575456800) (lf 1543675923)) (node (lf 130304812884133) (lf 837756399626174494) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 1035940071998275660) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 5903633720499123699724) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1269787) (lf 3424627) (lf 8560172060188781084734) (lf 1269787)) (node (lf 12550840499) (lf 981879282807078956) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418185) (lf 1130491476795719692) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449731119) (lf 6051252710184853962766) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1089541) (lf 1040505) (lf 8560289130689348747284) (lf 1089541)) (node (lf 122606218043535) (lf 1144013270325116980) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064504365) (lf 9371864822732938641460) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117012018962530456) (lf 1022413883174158368) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 11611021453) (lf 3424547) (lf 7969714100451206758426) (lf 11611021453)) (node (lf 3825606697) (lf 1035953267547095140) (lf 3825606697) (lf 3825606697)) (node (lf 14161633475) (lf 1117005965339246656) (lf 14161633475) (lf 14161633475)) (node (lf 729121) (lf 1022431477239513148) (lf 729121) (lf 729121))) (node (node (lf 10182836929063844724740) (lf 3490127) (lf 7674638258362913259556) (lf 10182836929063844724740)) (node (lf 105015240155307) (lf 9150503881753393463326) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535388872717) (lf 1135020364117442638) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 7231844329804901122060) (lf 909387) (lf 909387))) (node (node (lf 120407194820755) (lf 3473791) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568025196665124454420) (lf 954857686519414828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916739) (lf 1022399588314824718) (lf 14295916739) (lf 14295916739)) (node (lf 958547) (lf 7231916388498450808846) (lf 958547) (lf 958547)))) (node (node (node (lf 1630343) (lf 3293443) (lf 6936696430122569564182) (lf 1630343)) (node (lf 10625612834976808763408) (lf 112159246352448) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1135011022429913260) (lf 9298185932829023305780) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1794253) (lf 1022418281489170468) (lf 1794253) (lf 1794253))) (node (node (lf 96217938911371) (lf 3457327) (lf 8191210137324945391642) (lf 96217938911371)) (node (lf 3959808043) (lf 139646433361925) (lf 3959808043) (lf 3959808043)) (node (lf 954875284410613892) (lf 1026940568519524416) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 107598678076773038304280612) (lf 1022431477910601798) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10256777031044749778950) (lf 3391835) (lf 8560118009296671146032) (lf 10256777031044749778950)) (node (lf 8781505959233624260750) (lf 8486529181489698734110) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232238784583) (lf 9150611998930776129622) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056395) (lf 8560289126291302236172) (lf 2056395) (lf 2056395))) (node (node (lf 12684894357) (lf 1026907585385365534) (lf 12684894357) (lf 12684894357)) (node (lf 12819308695) (lf 9371783754641110941742) (lf 12819308695) (lf 12819308695)) (node (lf 119311307530437) (lf 1044959917650018318) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121131109) (lf 8560181040999756775438) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1253509) (lf 3293453) (lf 6936768487716607623190) (lf 1253509)) (node (lf 88255274414891845003001860) (lf 139647037456448) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866527) (lf 1144016568389730362) (lf 140200551866527) (lf 140200551866527)) (node (lf 6375989279) (lf 1022435873809694758) (lf 6375989279) (lf 6375989279))) (node (node (lf 5435957261) (lf 3326265) (lf 7305703374689027883040) (lf 5435957261)) (node (lf 59927477755949) (lf 774706004842872862) (lf 59927477755949) (lf 59927477755949)) (node (lf 127008023109831) (lf 138546787516480) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 6051171644292049518604) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214797333) (lf 3178857) (lf 8560181059691454447664) (lf 2214797333)) (node (lf 91882494649641645491159056) (lf 783720900679024684) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 113813078204559) (lf 1135032458745348196) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676941) (lf 7305586271203111387150) (lf 15906676941) (lf 15906676941))) (node (node (lf 52229017165847) (lf 94566926385196) (lf 52229017165847) (lf 52229017165847)) (node (lf 11511308765289616048152) (lf 954858786031042606) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 47834326425623) (lf 1022439171136667668) (lf 47834326425623) (lf 47834326425623)) (node (lf 8120901689) (lf 7674539170375017906196) (lf 8120901689) (lf 8120901689))))) (node (node (node (node (lf 1597573) (lf 8523604031) (lf 8560081965106489327636) (lf 1597573)) (node (lf 105014166282391) (lf 837768495663366196) (lf 105014166282391) (lf 105014166282391)) (node (lf 105016045559963) (lf 954862082686713908) (lf 105016045559963) (lf 105016045559963)) (node (lf 999917328870719638) (lf 1022421579353014298) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 13624369291) (lf 3162395) (lf 8191291199919214952470) (lf 13624369291)) (node (lf 127005338427555) (lf 1117010364392734806) (lf 127005338427555) (lf 127005338427555)) (node (lf 35737953509409) (lf 963882476215304256) (lf 35737953509409) (lf 35737953509409)) (node (lf 140202699514015) (lf 1022424879901212728) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 10403094675) (lf 3227975) (lf 8191246169420499304480) (lf 10403094675)) (node (lf 8707655931444491223180) (lf 954849988058808350) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521035) (lf 1144026463994773580) (lf 6107521035) (lf 6107521035)) (node (lf 136904835916005) (lf 7674521151578461880332) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 50031738707979) (lf 3252619) (lf 8560226103384309628990) (lf 50031738707979)) (node (lf 1466531) (lf 1116987273641459756) (lf 1466531) (lf 1466531)) (node (lf 14027440332) (lf 1022418279878557708) (lf 14027440332) (lf 14027440332)) (node (lf 17114718415) (lf 6936696425724523053070) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 565253) (lf 1024121) (lf 6493947550754970746902) (lf 565253)) (node (lf 8191075032088930599054) (lf 927843786745823290) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311925) (lf 7896161325630509187124) (lf 68723839311925) (lf 68723839311925)) (node (lf 12765696389844703002698) (lf 846764697520144416) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 25840603766799) (lf 3260709) (lf 7674584209669826576410) (lf 25840603766799)) (node (lf 11879653543) (lf 1117018060839911524) (lf 11879653543) (lf 11879653543)) (node (lf 55531042021443) (lf 981901273039798336) (lf 55531042021443) (lf 55531042021443)) (node (lf 827491) (lf 1044938474623098940) (lf 827491) (lf 827491))) (node (node (lf 10182981059645284720644) (lf 3473749) (lf 7674701308757696561188) (lf 10182981059645284720644)) (node (lf 131403519221927) (lf 9371873817837565493278) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432139) (lf 9371927890719907987540) (lf 14027432139) (lf 14027432139)) (node (lf 109412288176133264657432618) (lf 7674584201973245181964) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 120409073868939) (lf 136348368306183) (lf 120409073868939) (lf 120409073868939)) (node (lf 99517816152213) (lf 981879284283686956) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1022408384407977998) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 8560081961807954444302) (lf 974899) (lf 974899)))) (node (node (node (lf 335877) (lf 3383707) (lf 7674566193072293806102) (lf 335877)) (node (lf 87650737709102135901454371) (lf 119855693643840) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823350956091) (lf 1116991671688364084) (lf 69823350956091) (lf 69823350956091)) (node (lf 2072789) (lf 1022424878559035428) (lf 2072789) (lf 2072789))) (node (node (lf 6420178585566483398790) (lf 3244337) (lf 8560226083593100328986) (lf 6420178585566483398790)) (node (lf 11611234443) (lf 1135043454599921784) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 1135026961187029056) (lf 1630279) (lf 1630279)) (node (lf 1062977070778040516) (lf 1130531063107223622) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 10671562903) (lf 3539291) (lf 7674692308155511570480) (lf 10671562903)) (node (lf 62125695688749) (lf 1035914783230836766) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929465414) (lf 1144031961552912470) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 6493920524759159963662) (lf 1941613) (lf 1941613))) (node (node (lf 1548449) (lf 1134993976442454046) (lf 1548449) (lf 1548449)) (node (lf 12013854871) (lf 963865983540789294) (lf 12013854871) (lf 12013854871)) (node (lf 117112149942421) (lf 1022407285298987028) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 8560262105793049591822) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1384601) (lf 3244303) (lf 7674638250666331865110) (lf 1384601)) (node (lf 125905692598437) (lf 1144026464464650316) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551768223) (lf 927843785336537146) (lf 140200551768223) (lf 140200551768223)) (node (lf 52232909938719) (lf 846773493613166640) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 9731956877) (lf 3473723) (lf 8560081971703559094304) (lf 9731956877)) (node (lf 90673421238059478307602444) (lf 783713204097630238) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1035945575865442438) (lf 1144052852273938496) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1044962122311188646) (lf 7674485122781442850828) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5972959257) (lf 3359083) (lf 8560289146082511536176) (lf 5972959257)) (node (lf 797232803100295312) (lf 810742495222071340) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 131406606491791) (lf 1144040757645934694) (lf 131406606491791) (lf 131406606491791)) (node (lf 15906480301) (lf 8559964868217642598414) (lf 15906480301) (lf 15906480301))) (node (node (lf 17044242358287) (lf 1144008872278605868) (lf 17044242358287) (lf 17044242358287)) (node (lf 16711622837) (lf 981880383795314734) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151126) (lf 1022405086409916438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712007864) (lf 6789122476433113088020) (lf 16712007864) (lf 16712007864)))))) (node (node (node (node (node (lf 155655) (lf 1007707) (lf 6493992585651732906004) (lf 155655)) (node (lf 34636696838159) (lf 95666437619758) (lf 34636696838159) (lf 34636696838159)) (node (lf 1531963) (lf 9371981913024715604014) (lf 1531963) (lf 1531963)) (node (lf 122610110881991) (lf 1022431474689376278) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 2885787659) (lf 3195157) (lf 7674674279463350894614) (lf 2885787659)) (node (lf 8412526037914533249156) (lf 1144027563976278094) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356228129) (lf 981886980865081402) (lf 35738356228129) (lf 35738356228129)) (node (lf 52232641437727) (lf 1130512369932877872) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 11879456909) (lf 3375425) (lf 7231970441589584003104) (lf 11879456909)) (node (lf 103915728511141) (lf 7527082316872943042590) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 954875278705459276) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498697) (lf 6124985642184786214924) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805780629) (lf 3285391) (lf 8560289150480558047288) (lf 10805780629)) (node (lf 97318323159184) (lf 837764092986343468) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092566125265038) (lf 9372081032898448162936) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 6789095451536813932558) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 1204363) (lf 140204511707326) (lf 8560145015501272629268) (lf 1204363)) (node (lf 87421577519247) (lf 954862085975212084) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150619963546) (lf 98963563216948) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901717) (lf 1022431474957811738) (lf 8120901717) (lf 8120901717))) (node (node (lf 9887797105876965343236) (lf 3490079) (lf 6051252716781923729434) (lf 9887797105876965343236)) (node (lf 2751782949) (lf 1035947767908483077) (lf 2751782949) (lf 2751782949)) (node (lf 1597507) (lf 1117004865827602496) (lf 1597507) (lf 1597507)) (node (lf 778329) (lf 855787289937690684) (lf 778329) (lf 778329))) (node (node (lf 14161207443) (lf 3440973) (lf 8191327234213792120864) (lf 14161207443)) (node (lf 34637904994343) (lf 86868935311390) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893198019) (lf 9298122896727891165262) (lf 13893198019) (lf 13893198019)) (node (lf 1117020816129425576) (lf 7674539165976971395084) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12550660251) (lf 3416479) (lf 8560226107782356140102) (lf 12550660251)) (node (lf 29140480991253) (lf 8043699245025388494892) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 1022425976460066828) (lf 1728595) (lf 1728595)) (node (lf 7584194609) (lf 7969714093854136991758) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 122887) (lf 8121098305) (lf 7674539171474529533974) (lf 122887)) (node (lf 1318945) (lf 102263641997370) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 9371900851529957670964) (lf 12685107381) (lf 12685107381)) (node (lf 14967070931) (lf 1130512368859136032) (lf 14967070931) (lf 14967070931))) (node (node (lf 81605370723237347941498886) (lf 3227943) (lf 7674638252865355120666) (lf 81605370723237347941498886)) (node (lf 15637749925) (lf 1135033558256893957) (lf 15637749925) (lf 15637749925)) (node (lf 97926681079912863791333380) (lf 1144030862041055296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 1044959920871243838) (lf 1892579) (lf 1892579))) (node (node (lf 7822230218758660702340) (lf 3473751) (lf 7674674288259443916838) (lf 7822230218758660702340)) (node (lf 105015105872015) (lf 8043744273325080887326) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906513101) (lf 1135023662652325972) (lf 15906513101) (lf 15906513101)) (node (lf 1941675) (lf 8191147079233580695564) (lf 1941675) (lf 1941675))) (node (node (lf 1319067) (lf 86870344597534) (lf 1319067) (lf 1319067)) (node (lf 828761849185206420) (lf 1144008871808729132) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48933972254741) (lf 1022420479036063758) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 7674692289463813898254) (lf 2056419) (lf 2056419)))) (node (node (node (lf 598041) (lf 3293449) (lf 6789140491931134230550) (lf 598041)) (node (lf 8338730055520019054755) (lf 7516717063) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705583) (lf 963872580610555962) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376087631) (lf 1044959919126413348) (lf 6376087631) (lf 6376087631))) (node (node (lf 1187857) (lf 3473717) (lf 8560027928508030550048) (lf 1187857)) (node (lf 12550758539) (lf 6420241643651337650206) (lf 12550758539) (lf 12550758539)) (node (lf 98531217785703672605851654) (lf 1135032458745249856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 1130531063778312272) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14429708439) (lf 3424613) (lf 7674701315354766327856) (lf 14429708439)) (node (lf 62125695672361) (lf 9372080983420424912926) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858300559) (lf 1117012562409291866) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501029) (lf 6051207674188580175886) (lf 8389501029) (lf 8389501029))) (node (node (lf 1302559) (lf 810742494416699399) (lf 1302559) (lf 1302559)) (node (lf 104465954029718) (lf 1135002771931004974) (lf 104465954029718) (lf 104465954029718)) (node (lf 972894631594852500) (lf 1130504671472320532) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800679) (lf 6789077440436839301140) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 548875) (lf 2056411) (lf 6789194534027151147028) (lf 548875)) (node (lf 86441664369572614550798350) (lf 981880385204600878) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 94905178124558541550665770) (lf 837768491032854580) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976631447) (lf 1022405086678351898) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 10403029131) (lf 3326229) (lf 7969840199041750106134) (lf 10403029131)) (node (lf 10846892702916925472774) (lf 1144030862511161428) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4362592289) (lf 9298185936127558189114) (lf 4362592289) (lf 4362592289)) (node (lf 122610245099679) (lf 1022435874480783408) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 14027202705) (lf 3195205) (lf 8560136014899087638560) (lf 14027202705)) (node (lf 130304812916909) (lf 810734801861902366) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973352521) (lf 9298140910026889052236) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227529) (lf 7674512144379207122956) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14563942553) (lf 3482023) (lf 8191291220809935880252) (lf 14563942553)) (node (lf 3959840803) (lf 927836086473326636) (lf 3959840803) (lf 3959840803)) (node (lf 62127843434573) (lf 1022399588180606988) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927727) (lf 7674539167076483022862) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1597587) (lf 8523849849) (lf 8191291198819703324692) (lf 1597587)) (node (lf 122606218076303) (lf 98964972896308) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026805) (lf 7600977391653600460852) (lf 35738222026805) (lf 35738222026805)) (node (lf 136903762026649) (lf 1044959918455324698) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 9731940491) (lf 3244321) (lf 7231844337501482516506) (lf 9731940491)) (node (lf 3288670245) (lf 1117012563415990362) (lf 3288670245) (lf 3288670245)) (node (lf 13624713411) (lf 981897974504865856) (lf 13624713411) (lf 13624713411)) (node (lf 778273) (lf 891816086956720188) (lf 778273) (lf 778273))) (node (node (lf 1220629) (lf 3408207) (lf 6789194542823244169252) (lf 1220629)) (node (lf 91277957943850287122169894) (lf 7600977379558972555294) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698504331) (lf 9150611994532729618510) (lf 14698504331) (lf 14698504331)) (node (lf 1007725) (lf 6493974566855176880140) (lf 1007725) (lf 1007725))) (node (node (lf 12550627467) (lf 3539325) (lf 12550627467) (lf 12550627467)) (node (lf 33538661720085) (lf 9371864818334892130348) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586579) (lf 1130525561656688652) (lf 6107586579) (lf 6107586579)) (node (lf 7583965233) (lf 6936714440123032567822) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1171591) (lf 3195139) (lf 6125039690877872898070) (lf 1171591)) (node (lf 4362346527) (lf 1135009369739460666) (lf 4362346527) (lf 4362346527)) (node (lf 12685058221) (lf 981883682330198068) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 1044959918857977888) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 96216999387275) (lf 3375405) (lf 8560117997202043240474) (lf 96216999387275)) (node (lf 1400875) (lf 138547391594608) (lf 1400875) (lf 1400875)) (node (lf 117111747289283) (lf 1117010363385823296) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930430971973) (lf 1022439174357893188) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10256524826167014998022) (lf 3277145) (lf 6936804530807277813808) (lf 10256524826167014998022)) (node (lf 8781442908838841073806) (lf 9371909846634584522782) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758931085) (lf 981902374027870294) (lf 13758931085) (lf 13758931085)) (node (lf 1958059) (lf 7674692288364302270476) (lf 1958059) (lf 1958059))) (node (node (lf 1269901) (lf 954849991347306526) (lf 1269901) (lf 1269901)) (node (lf 12416606375) (lf 837765192497971246) (lf 12416606375) (lf 12416606375)) (node (lf 12544308434414017740820) (lf 1022431474152505358) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859763) (lf 7674701296663068655630) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1253511) (lf 3195149) (lf 7305658333195195957270) (lf 1253511)) (node (lf 55528894341157) (lf 138547391594560) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 102262098100282) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 1022424878693253158) (lf 8523604055) (lf 8523604055))) (node (node (lf 5435957263) (lf 3227961) (lf 6936768493214165762080) (lf 5435957263)) (node (lf 33538393350181) (lf 7527046288075924013086) (lf 33538393350181) (lf 33538393350181)) (node (lf 118211393151171) (lf 1135033558256894016) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 1130531064717836382) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214797335) (lf 3424615) (lf 8560172052492199690288) (lf 2214797335)) (node (lf 62126769446929) (lf 7822203208151649861676) (lf 62126769446929) (lf 62126769446929)) (node (lf 122609573945487) (lf 1035953266137808996) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389500973) (lf 6936651389728249266190) (lf 8389500973) (lf 8389500973))) (node (node (lf 52229017165851) (lf 981879285692973100) (lf 52229017165851) (lf 52229017165851)) (node (lf 66524816023605) (lf 8486430111093989425198) (lf 66524816023605) (lf 66524816023605)) (node (lf 65427317923927) (lf 1022424877485293588) (lf 65427317923927) (lf 65427317923927)) (node (lf 66528440295481) (lf 5903651739295679725588) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 1138821) (lf 16980484285) (lf 7674638249566820237332) (lf 1138821)) (node (lf 105014166282395) (lf 1116988374025961518) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124557991190806554) (lf 9297996781644673400884) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 999917878962176150) (lf 1022418280818081818) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 11476787339) (lf 3277079) (lf 7674728322658879438870) (lf 11476787339)) (node (lf 10847144907794593103878) (lf 117656804786262) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738221944865) (lf 1144016568390123578) (lf 35738221944865) (lf 35738221944865)) (node (lf 140202699579599) (lf 846777891659677752) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1812111379) (lf 3342661) (lf 7674728328156437577760) (lf 1812111379)) (node (lf 130303739076749) (lf 9297996769550045495326) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107537483) (lf 9298194953222417596492) (lf 6107537483) (lf 6107537483)) (node (lf 108807751456828358694338600) (lf 6493929530858903093260) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 50029859659795) (lf 3473779) (lf 7674737351848366751806) (lf 50029859659795)) (node (lf 12148170915) (lf 1026915279751872556) (lf 12148170915) (lf 12148170915)) (node (lf 7583965261) (lf 1022407284762116108) (lf 7583965261) (lf 7583965261)) (node (lf 17114718439) (lf 6125039686479826386958) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 106501) (lf 1040497) (lf 5903651740395191353366) (lf 106501)) (node (lf 122608365592727) (lf 102263507386426) (lf 122608365592727) (lf 122608365592727)) (node (lf 68723570860085) (lf 7822347327737772490804) (lf 68723570860085) (lf 68723570860085)) (node (lf 136354006220952) (lf 1130500274231050272) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 13758734477) (lf 3178789) (lf 8191075029336124031002) (lf 13758734477)) (node (lf 7046832169) (lf 1035953267681312868) (lf 7046832169) (lf 7046832169)) (node (lf 8338874188302428700867) (lf 1135020364117164096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 663585) (lf 972880880249536572) (lf 663585) (lf 663585))) (node (node (lf 10182981044251920580612) (lf 3539279) (lf 6936804524210208047140) (lf 10182981044251920580612)) (node (lf 97318524510351) (lf 9371864810638310735902) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124497688531386436) (lf 1144027563506401358) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909355) (lf 7674566187574735667212) (lf 909355) (lf 909355))) (node (node (lf 120407194820747) (lf 3506559) (lf 120407194820747) (lf 120407194820747)) (node (lf 103916265447603) (lf 9371900847131911159852) (lf 103916265447603) (lf 103916265447603)) (node (lf 14295916691) (lf 1022401787338113038) (lf 14295916691) (lf 14295916691)) (node (lf 958515) (lf 7305703364793423233038) (lf 958515) (lf 958515)))) (node (node (node (lf 139271) (lf 3326211) (lf 7010483406417541988374) (lf 139271)) (node (lf 10805829777) (lf 113258623778880) (lf 10805829777) (lf 10805829777)) (node (lf 1564735) (lf 9371972909123995729972) (lf 1564735) (lf 1564735)) (node (lf 2072795) (lf 846766896543399972) (lf 2072795) (lf 2072795))) (node (node (lf 113810124955787) (lf 3506479) (lf 8191246166121964421146) (lf 113810124955787)) (node (lf 11745468587) (lf 139646903238768) (lf 11745468587) (lf 11745468587)) (node (lf 1026932878448541828) (lf 1035947767908483136) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 1022435875957178438) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10256777031044682629126) (lf 3440987) (lf 7010609521500759752752) (lf 10256777031044682629126)) (node (lf 1450033) (lf 1026907583976079390) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 9371981935014948159574) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056363) (lf 5534689832924518449166) (lf 2056363) (lf 2056363))) (node (node (lf 1319061) (lf 86870344990750) (lf 1319061) (lf 1319061)) (node (lf 12416508055) (lf 918829986595995694) (lf 12416508055) (lf 12416508055)) (node (lf 119311307530389) (lf 1022401787740766228) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121131093) (lf 8191291195521168441358) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1384581) (lf 3326221) (lf 7010555464011580047382) (lf 1384581)) (node (lf 88255274414894044227608580) (lf 1035940071326973957) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819226783) (lf 7600977394952135344186) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 1022439172344627238) (lf 8523603999) (lf 8523603999))) (node (node (lf 3288604689) (lf 3359035) (lf 7674638256163890004000) (lf 3288604689)) (node (lf 33538124849165) (lf 9297933719155262193694) (lf 33538124849165) (lf 33538124849165)) (node (lf 963883583311200390) (lf 139646433361984) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108608413863) (lf 6493893502061884063756) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3825410069) (lf 3211625) (lf 7969930285327948841008) (lf 3825410069)) (node (lf 91882494649641645356941328) (lf 9297942734051098345516) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 122609439694991) (lf 1144039658134306916) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906676909) (lf 7674521152677973508110) (lf 15906676909) (lf 15906676909))) (node (node (lf 34636831121423) (lf 1116987274514333740) (lf 34636831121423) (lf 34636831121423)) (node (lf 11511308769138242289688) (lf 9371900848231422787630) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 52232641372183) (lf 1044959918052671508) (lf 52232641372183) (lf 52232641372183)) (node (lf 66527500640313) (lf 8559982885914686996500) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1138823) (lf 69826975227999) (lf 7674674278363839266836) (lf 1138823)) (node (lf 122606352326807) (lf 98964972503092) (lf 122606352326807) (lf 122606352326807)) (node (lf 105015911276699) (lf 963869282075672628) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 1022424877887946778) (lf 1777753) (lf 1777753))) (node (node (lf 7453250302387237781643) (lf 3244315) (lf 8560226081394077073430) (lf 7453250302387237781643)) (node (lf 15503515811) (lf 1135024762902249558) (lf 15503515811) (lf 15503515811)) (node (lf 4362543153) (lf 981896874993221696) (lf 4362543153) (lf 4362543153)) (node (lf 1004422578034032798) (lf 1022431476971077688) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 12013707411) (lf 3260743) (lf 8560181050895361425440) (lf 12013707411)) (node (lf 8707709976289488486540) (lf 963857187447767070) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 9372062994310682837068) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915945) (lf 7969669056758351577100) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10404224882845061103626) (lf 3449251) (lf 7969930296323065118788) (lf 10404224882845061103626)) (node (lf 1466515) (lf 1135001672419377196) (lf 1466515) (lf 1466515)) (node (lf 114912791199888) (lf 846753702403866636) (lf 114912791199888) (lf 114912791199888)) (node (lf 17114718383) (lf 7010483402019495477262) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1155205) (lf 8389599297) (lf 6789095455934860443670) (lf 1155205)) (node (lf 8191210140627843104918) (lf 954865384510095418) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311917) (lf 8412670159695316156468) (lf 68723839311917) (lf 68723839311917)) (node (lf 12765696389844703002650) (lf 1022420480244023328) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 25840603750411) (lf 3309861) (lf 6789194537325686030362) (lf 25840603750411)) (node (lf 12416524455) (lf 1144039658604183652) (lf 12416524455) (lf 12416524455)) (node (lf 46734412161093) (lf 1026937269984591936) (lf 46734412161093) (lf 46734412161093)) (node (lf 843875) (lf 1044959920737026108) (lf 843875) (lf 843875))) (node (node (lf 10268876947) (lf 3490133) (lf 7674728330355460833316) (lf 10268876947)) (node (lf 105015240155279) (lf 7896161313535881281566) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082829) (lf 1026937270790029396) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 6936768482219049484300) (lf 1958125) (lf 1958125))) (node (node (lf 8043618172539877081226) (lf 774706006252159006) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916265447589) (lf 9150566939844758159404) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569923) (lf 1022413881966198798) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 6936804512115580141582) (lf 811091) (lf 811091)))) (node (node (node (lf 204817) (lf 3178761) (lf 7969714098252183502870) (lf 204817)) (node (lf 11208532131) (lf 125353251864640) (lf 11208532131) (lf 11208532131)) (node (lf 35738356146207) (lf 1135006070466281524) (lf 35738356146207) (lf 35738356146207)) (node (lf 2072781) (lf 1022425978070679588) (lf 2072781) (lf 2072781))) (node (node (lf 7600770206283894702214) (lf 3260721) (lf 8560289133987883630618) (lf 7600770206283894702214)) (node (lf 11745452195) (lf 1144050653720461432) (lf 11745452195) (lf 11745452195)) (node (lf 56630151028807) (lf 1144034160575987776) (lf 56630151028807) (lf 56630151028807)) (node (lf 1062977070778040484) (lf 972891875365814352) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14429659287) (lf 3318163) (lf 7969840213335401267248) (lf 14429659287)) (node (lf 35737416622121) (lf 9371981904228622581790) (lf 35737416622121) (lf 35737416622121)) (node (lf 100949364644900102929465358) (lf 8486529214475047567450) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194661) (lf 7674512145478718750734) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220749) (lf 1134993976576671774) (lf 1220749) (lf 1220749)) (node (lf 12819161239) (lf 981880382318706734) (lf 12819161239) (lf 12819161239)) (node (lf 14564368581) (lf 1022408384810631188) (lf 14564368581) (lf 14564368581)) (node (lf 7852564565) (lf 8560289127390813863950) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 756688309946728580) (lf 3260687) (lf 7969786155846221561878) (lf 756688309946728580)) (node (lf 125906229469349) (lf 1144026463994478599) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019321196232862) (lf 9298086856935755857978) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364451407) (lf 1022420481317765168) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 10805715087) (lf 3506491) (lf 6936804522011184791584) (lf 10805715087)) (node (lf 97318390292645) (lf 9297942726354516951070) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466157489704943750) (lf 8043708269816829296716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 8559928838321111941132) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10268893333) (lf 3391851) (lf 7674692312553558081592) (lf 10268893333)) (node (lf 97318457409704) (lf 7527082324569524437036) (lf 97318457409704) (lf 97318457409704)) (node (lf 8781650092566125297862) (lf 9298276032309361573990) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413527748780) (lf 5903651735997144842254) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 34636696870935) (lf 1144008871808172039) (lf 34636696870935) (lf 34636696870935)) (node (lf 16711622825) (lf 9150566940944269787182) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038389123694614) (lf 1022413882503069718) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16711876792) (lf 7231844334202947633172) (lf 16711876792) (lf 16711876792)))))))
set_option maxRecDepth 524288 in
private def p32770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c37c428380860a0a145c04305150a1e02182868513010c14444d7808a135a26ac04509a9136602284d889b7011426d44239022108a212c8110849109e40884268853204421446e38d8a1b8a40cc80b10314b7e02792dea583010c960497d80a625f2976c43925d925fe4bf873ca5db06648f091b6909b213400a409981ba025c04c875aa2971eac3d7914a96ef4bb45bb8be706ba2e7a5bbc36506d62dda976ccf518160d6c5e252eb89f61b2425987d2a5d31f4c09692e0a5cf1d4c17382e525cb1f4c971c5bb0b7a00ca8c6d18d22121ac4885518d8d6e1ad48c652e18ea61d4404f922ca5034a041f050ffa5c243fc24f90eea5c31284251914ea5bf040c2b392dd8132037a96dc76b04de0be2966d2cd00aa186a96cc6cb0ea60a1c18e52d78a2a16342af52d58c5e1ffa969c49f0946440a962c15f25894b4631587fea59f0b6c22581c3063d4b3630d8617096613e2965c5b10bcd4b260c281830ffd4b1e2ec87d2a58b18b430d52c399de138c66852c180e2008c14350afa2223e7c2ab91129f433e8482c81fd215d4afe200815d07c523de0bb920c90bb217447b52bd8c0a1ffa95dc6bd12ca238c36a83b10e024ae61f587fca56f0ec417c92b591ce234e4c788d2a567146c8dc52b1894639fa8e0c2d523814abe180875a9267263c49952ad8c061f4a953c26f254d4aae1c583b0a5530ec44b4c969131e239a953c7e10d7a1dac1ad82d108761b5417c92a592ce267c46852a391aa23f2950c04100864a7e1c983fd078d4a761378e58a5370a9c73c5287a50e01aa94cc06b250e02b294bc3ad075e129294ad2190a6d25be4b7899f12614a4e4c7896890c72674431806aa523060c03f528f86720a8a4a5c94b11232684448527d831a49f24c9c9a713261f12946d28b170e10dc5be528b8872110460748879346221a944c06b014a4a1e4378860a50b04540a84d298cca199c3348d28a507014402983e8932b1f844a3c99f132a1f1243cc9a110f11bbe3f585fb128e1bba437c9a310dd4a0611b83e4a4ff063c93ec10b00fd49ee086807e982710f42198c12a4f306443fe527790de268c449527589721722552caa5154601fa691c67b0cfe348a45dc99d11752b0655f8ac100fd49ce081807ea4e3064403f526f85a610e4209526d8826240432243a387460e849174473901a1e7c2394901920224244ae526b901a1e5c4135269821609624a2c99f1289499e3c3858f0e7a25fc2ae493592c624d2932c10f00fd498e4848900985331744258c2892e3263c4b849a5a3a62692930c5ad0cca18f292fc809033219ac320525d821e169292dc45b236d24b64d8892ca44b1afc91252598202037a92bc4e30ddd49568d792538592101244ec9a111394946458886590ca01aa927c8af11df2674477497f92fe269c49748f392be23ca926c5ad0bf9492e37b872690bb2174467498193021cf2918c8110fa20e841d192310c9d492606d8584a48b069c92249539362254a923c4f523654916408839b08de1092415c5b50b6e00ca1c1c81110550dfe1c1807b06fd20ae23a882aa48720444125241902206e4347523f82ce0fa291ec52b0a4e00ca378c6bf0de148ee363879909ea1bfa915c51f245511ce2398826a47311e4413523785820aec36f497d8d8e1b2c151495b90ba25f439e485990b2256a91ac0b7064148ce4d38954a46314b4019522f8a4a1484019522d8d921b2c019468f8b721a3c3274929931e24a2915c77d23e948a636287730dbd23663e8861c90b7216c46c5227933e25ba197c2d106ba0cba8ddd1bb0e79489627186f0a447066485b494792e2263c4a35221820e0e1290fc73d12b2263c4c0521d8b5217ea90dc63d0a7248664a989b11249485e3d787a922f948564a989b1134923564c788d4a427201416a84670666208446a898f1369484608d8146a41f12141f9520d87ee01ac4788865930e219237ac39f0fa6049c1f1433d80a61bd419e82a2a417010c15d825f050d482644389a31159481e0788254a40b048408f87d280bb018402e80850149480e1ca8422a4030e4c1f151ff8c021f4a8fec041031201fa8fdc25f078a0a0a8fcc25f0509445e1638726a22b44542818501222d445688d8509222947de8fb911f0a0244628fbc5070a1a44528fac81105b61d6a8f9c19123e10c5e01f83170a9602e28f8c053057e01fa8f7c2b509220fca291c2d70efa148c3ad460d8c1a1f4a8f6c5690b4547ae02a807ea24b1eac3d79124a3d30c341c351e78d8e479640687d29173268c45c51e3831a0962000c00f000a000403584e510be24664d0891891f323e44d388a2a3c3200c47b88ff10ba21644d2895b0c7e19043da87311029477e23280c1041d477616d8321039e10a28edc80b0ee62062396c72d0e661f142078995133e23ea8ecc0790c65475e495873d10b2260a8eac7a10b11474e4d888f6a3a3059c12251b5a36a193a8dfc6bd0fc21dac8df51cf92a616ac261885d127217228e6c80b0ef6114c40c46dd8d8a1b728e5c895133a21f28e4c199082d471e40785b90d1614a432751c3a38635f28e2c9a711f1470e41c8ceaa3830e2c20751bf84de1b5a8dec19905aa18fc3e18416a377269c4bf51b9900e16ac31e51b7900e066420951b58b7e170401951b38d8e1e6c15086fea36319b428a84e30ab946be03c807d070d) (ReplayFast.packedGroup 6 0x12a409a8551110a222c2c5884d10e61ae428e80bf0116158e07880ac86ef0b540cc851b0f2a03049ac91df0ac64d7c108833301f2140c154837702de4c2a9c7c19908294e360cc8c78a7171dbc5cd538984de0ec29b7c47107364dbc41353878b5618fa9c2c4c30dad4e0e14083c8987330c42c68c38a6cb111c9b25203872a4b9c9015381828a0f129bfc51b0f2a158a9bec1d108554dee6598ca525ae2f8a9bcc83d19e54dde4218be2a6eb145c92f473d90b61cf29b9d2e708514dc628f933d8f324cf29b3c7dd0ede4d9a9b7c74f08560744211536d811a00ca9b5c63d0c7e145c0cc865b18f14da614086dea6cf110440a5365872a10929b1c83d1062360a8f4c79523d14d860a285e68a9b15343ad535f81821e541985251a4a209529aec86310f94b5e060879525ad4d6e2d685ab1a714d6628d80c10f2a157a9abd1e108214d5639f8826a6a7063c31c53518e7619129a7c0790b494c561ca83c4a143112c98a4fdba14207c47ed534d862a1d6a9a5c7770dc54d2603c8638a68f10c41698412a68b063c31b5343872a1f4a9a0c09701c94cfe16d9202a67b13d42bf533b8d624ce62618536a66f12c426a53358f2e209293ad2750aa14cce38087faa663216431f532f84c60a0a996c10306a14cae25684f6a6531da431087df0b524c9e26185c90a6e24a449e4949929222d2992c90b098d4c8e31091aaa6431314482806aa63f216445a531d89864bf298dc09501b94c660c88638a62f0b34392531585b610a2989c2cd0e514c46223842892e7146c2d6896d12e648cc49a89490c8a158c0fe85fea61f2184465828ea61b17ec4a28956a6172384430530985c2108a983d2f90c814c1639287faa60709bc8ee5301812a039297fc70524731da491c52fda4ce46e297dc28107854be690a8814a5ef1dbc40a52f5898618842d487df0b914bce427887aa5e3054c4488856a5df025406f52ed8a2e25ea96cc79f10494aee3cf882ca5331b4c947c5c9127e25aa269c77509a61b724cbc58d132d4a2e08180e2a50b24cc4ac527d8a2e18f2937c2cb0e4949b628d863ca4cf172449d8956a4c321844708376a4af03fc03f523989861b4a91ac2d5082d486e1658728a4271e74412520f926225142fd51fb8202038a8f4c2d112f116063a68580829b216431e414b829605344268856a373145c8dc51dd8fc24aea8e4c03725314706404926ca37b145493351b5900e486a8d8c81123b926c623291bc93470b4c9764099809e02624d0c6c525b11bbe35f86ee933f203c8da472f808647ea396c72f0e5926763f5925693370ad490747938f26484a4ccc8092391265e3c691b0932310fc945498f901a48e24c6c8092381261e0249284930b014c9474983859249f24c0c80924dd25ee4039260865f1e2419749638efa48d248fc10723d1104e40484128da71af43694135807204d2139c03b04e509d601d827484e300ec13844cb807a132a263c03d098d131601e84c4899300f426440a9806e02a2055c0370155029601b80a4814f00dc05340ad806e02b20a9c04902a50546024815082af01240ab4155809205520a7c049029d04e601c81388187011c06140c7808e031a062c0470189032e02380ca8193011c064429180960a42149c04b05250a3e025828e852f012c14b413d807204f2266c03d099909de01d8276852b012c14a413b807204ea09bc039026d139e02684e689d3013427444e5809a1392276c04d09d913ae02684ea90d726c443544ab936212aa433c9b110cd214e4c388529227261c48948c9930e232245ec987117921ce4c3887291bf261c46f487f930e21fa48ec987123d21464ce88509223267448848c7933a231a44ac99d112922264ce88889213267448e48e9921223a2454c909115125264b18948927f258c49f492b92c624aa453c963114d25e64c789808117263c0454967931e263212ec99f04b923964cf88e49277267c49d4917933e259a482c905122d257e482897a92a324144a84923920a248a487c95f12f1240e4af890291c3257c47048cb92be232a45fc95f117d213e4d1884e9217268c487484d93422132461c9a111851f164cd87c4916b26643e248b3932e1f12435c9910f891cf64c2873c90d3260c39e44ab921612aa12ec8b504b9219e459825c811721ac045406b90d201aa430c86700d5217e430806a90af217c035401590ae0052429c8530029215642a801490a3214400a484f909e00524d3c9b910411cde3418469033210443e1880508261cec3de8737104225564d989a712aa1912207c809081d105e40484168823202420844159012105240ac8031029208640288208c83201c3204645900e191231ec8070c7918fe403863e8c87201c32146d58d7a1b5236bc6bd0dad4b7602792dca4b3013c92c433d857a0cf291bc6c5246d484602092108d1f203c34752039022480a8fcc2bb23f10c5e08483168547014c15144fb80aa13ea27fc05509fd13e602a84f889ef015427b44fd80aa13f2414c80d1051209e4068826904b2034412482d901a20b2142c043050910ae408842a8c9f203c32742678d96099a25bc6c9096d038602780e081cb013c07246ff8d8e1bfa0b4c05102d1038e02780e281bb013c06e40df809e037a05cc03f0171051e02081468dbf1b1436f46e18d8a1b8237ec6c70df91bee36386fa8df3)) (q (ReplayFast.packedGroup 6 0x20c9eb53e190de21ea9efc13524ea05429eec39f00654f6e41e8cfc818f020c06353d9a75a21f29ebc0c527ae21ea44fc1190342054444a889ea7af21bc05353d5811a03f406f53d38f9e0f92349c5290d26193a9e8c2c3050d4f3e1628284a79b042c8f153cb83e205bc9db811910fa22540a853c9808a01fa9e3c6db09b54f166158b9f086a31ca60bcc1708622e129e1c43b085e2e2a9e0c08d01714efe2dc8616a77b170c3e945fb8fca189433285faa77704640a753b981da03ac87b53b7811203129dac0f901de3e629d6c895029d4ea615482949daf3b5c73a86ed1dd51c6e430890f0e354e869718616a73f04b4019539b85aa0cc29cbc25b04e10c261848284a51b0cfc080837c96f74a344c88433087a2dea47cc46505aa477c47c84128117022c32b9397273320e44188cf4a72f022c32b936f27194e5640893a08e6b0e6c39a538da6b633da9c2c0ff01c54df63cc9379853e1bfa045c08b26de12ee25d8cd8a5ef04d493ac88711253e7e0fe8f9e9b0723941d949b988920e5440c8747085122a61d68f308e6f20e44248d82897720e46b544258fb64bda17ec39b08e24eb49d740bd884e1d3c413408b817a12ec32e865f271a12ec04584250332252c04580bd097610940cc824f12a625844ac88d312524a4c32f8c790a2e197464085ab13721dcc8ed842d08a611440ee81e103c62e2460a87710fc61cdc34b8c850c424bf435c84b90a6a212437186dd1e72324c13487f905fa127c798473798f216749d986b90a6e171c800442592ba498c05e865f0cba12ec04588a912961cdc8ed84248e6f10b422984510e6e4e5a212c959252610924a5c839192d22a625d808b115202f432f865d0976022c4a59274a68f1da49c2533b90e6222a4a5c95312c2257493180bd0cbe197425d808b03a2114c22881dd03c6252c9a393391705252e6408c79182a093c2d587e31e46252c34b8c850c424bf429a86b8a4eb2574931895912524a4c8ed89b9268e49d440c5339871610bc20852758ef62ed45d58bc30b56145c3ef931d24ea188434b8bb8a4eb1d743bd8bb517562ec45e1858d267126e66408c79191a16ac3b487df09864c749cf9398929716749d990b29153117c22d898f17a11eee03c83848e6b11b4170842a8e27145c29d44bba6de02f4045865d097620e49ca44bb92b24a4c226865f0cba476c212c83926f10e3e4a5862885b74b9c211420d85420fa205fc12302d102f604580bd267602fc64a819908b6497c31f873b0e6a146c3dd87c30b5a105c69a8d5b24c61a5c4dc88211b0902fe045933b017e20e46c240bf81164cec127839b08e202fc1068b7706fe302c22f90f103ba109205ec08b107202f2107c45f05a24d7a106c2e126fa4c220a5c3fd26a902fe16d844b084502f6045935b24ea022c31d81e726de4e6c34f879d2752257493188a912b24a4c4c7882708ae210c5688acd1ab63254605824f268e493416a820f041a2f143db838907160e3c92d80bd017e317c216865b028a346c1e483c504d20a041fe8d751b021da436a86d7098212ec389814aa76731f42c68c78a7631e749d7c471104d4eb63a7842aa4eb022c93a935b9086361293ac08b26de4ea431d866103ce4e6c34f851f0f3a4d6c045898f104e115c93a88431a8d49d64a9896112ba498c4ab893b1086356c64a8c0b049e18849a3924d0d722f143db858b016e1df493a53ab85aa46da9cdc08b27364ea60cc93a7908632529cdc69712ba22a4045898f108634d464a8c0b049e477a99dc84301174e6c0458cf70cba4cea9d2c77b10314e861cd87d2a677330499d91b914cd4cee66085ab12b225744949263106a33cc9d08c6f0e6e10b48ed881919c61d743bc87df194a145c99d931ca7471ac429b53a192b24a4c66085ab0cbe113465291db1032338c3ae87df09864c749cfc6d3273b187c999539b99ea022c4188cf6a71b4e3464093751a0d4e362d591b9271a18fa9cccc930c4e4e629bdc7e326f54e662d58c79263a32329bccd1d1aee1da49bc5397992e31845e3838b05a64e3a9bdd37b18854e566a491b90cbe34729c9c79909ea1be29c8c26f0fc21b529bdc7df18a54de66a48d1d1aee16ac3ef931d0986187c31386d32666360a212c1c708491ef63de8820a6d710dc4c6535587260f12533c65f19490bd69aa88188117022c9b78cf518de263c5f182f506ef197466042f585aa11940cc8a6314ce16ac31f895d24c649348db87b705ea10b465991db0d2e338c40c8ccd0ef2188498e8ca485eb2574931924d0f82119416a91b71152256449988d5100e146c1bb935f05ea47a24c7c79f131d4c2e1ce82a2a49b119416a89988c830ff43ff408ba6de022c6378199249a209c3ce879f0c8149369b78c6f0332022c22b847917c60b543208697199a16b49b5895d24c626648db8389071610b46138145078a0ff49bc46419966146c32089590cb624cc9bd49a387260ff41e1437788ca0dda1c8c2d70eb5022e9b78a6714c6330463785ab033218fc4ac895d11aa24cc454808b104e1e743cf8cb317c611944d183768117066466085ab0c7e254c4b0895d24c622a44ab89451276256449988d50fb6298c53388130c76115c23c89a317c62e6c16a91b7133210dc3de8391071e0ddc6598697199a198431085330efa02dc28f85fb0b9a1724926816d0972) (ReplayFast.packedGroup 6 0x55fe2a7957d8bbe1352abdc04d09524c82abcc3b9050d55de1668726aaeb07d4a7455738f321bea049c17527e5024604880930eb555c63049556aadf22540a9556d830a1824319556b8db6135aab4c32d0185528e15d94a2aacf22bc12a55658aae0312ab1c07b017200ac26a556183fa4edaa1cc0392871557e01c81790a1e50e2aaec4a90dda139aaadc22d2635556604185350151555e0c280beaaab00fc082807e8acf159c2b8875aaaa7242c48d55518f3a20b2aa7c42f08b22632aa6c6972425552e330834383a2476a19bc33706861d6aaa4c22b017d551e2f98150aa8b045c1d68134aa870aac1f95541830a18240b4553f91960a4aa9ec60f024e05a2a9dc57725b954e62bc84f6aa6f0a9c12d82748dbf0b3416286deaa6b15e497755338b6218ac2f35531807a142c432552f8a86179426a552d8112030aa95c453103154a62f98e0c9cf739ec73f849d1d3139ee24984971cf5549e04a922caa4b03ac9e5551f8ea6547aa91c3fd29755426028805327a53956607824f16053796a848e551d320ebc6f2552181d6373aa8fc32127a20c7aa8ec16d2a3704540a755198f9e088410d83e8aa0f1c2c6705503aa063b442848ee4a537541c94d8e66aa2f0ebc9cb551581fa023406e5513808600fc190551181e2543e04280a4a7a31b1436593d0aa1b062c2f08638aa17088c1aa5509aa1237ac1d48ddcaa130eac1d68e58aa0f0acc1568e50aa0b00f401d8e5caa0714442868ecaaa03154ca5f54ff81e203e46d453fd910e4ff2a7ec039007a37baa7dc101067e0e12a7cc3c1297553de02580471b793ba604680e086e71eb41b94e699cd23a541548e789cd30adc1568e689dc33ba477086a91dc53ba635986ad1dd153d63818ceca9e7307461184c3183153c64558891029d52ee36286cb297553be8e988e29c2f385c70883ad1bad53b62b584f8a9d71b4472054e982de0542a73c913112d53960c88404a9ab03dc9304e05809a01247024ea18f9a1b1c36486190c2e15a427c47f58fea1fc43f98ea08feb3a8c3fa8eeaa99b5334a6a54e38d8a1b2c1638286a5331da42619298a9bb537472054e18ade4f52a6fc6650b5a18faa6ec6b71d95536e35b8ee4a9b31adc73054d78d8a1b242ef84d8934301cc03d8109021e2682a6ace4b0d623932a69c6c50d8e4c5c93794b4a9a3243c43054cf8d8e1b2430384fa86e70ca41b954cd8d6a1adc77054cb90de029239bc84b0e6d52ce02094b2a99304242a285a4a98f1b1436380710e495316084942ca9873b943d78e94a983064403f82c9058a0c72a5fc1090b3d52f63e786c70d9601f40c881b785460f920dac1b7036a48b2a5dc2c5050d52e63f086d1076152de71c8e31075a3762a5ad4b51c72127c71a54b58942128c73d54b3823a023c91654b18d8a1b1ca57c07d0e4952b64ae9263082106b60d881ad006552ae3ce869d10590e3e20287ed071e054aa54c86111e6266a4a7c5050952171c2748629123a253aa53c7770db9492e160924aa94b14a42c2521182fe4842a51c25f050517ee2d685faa9431b8c16386dc97d7165c2c98beaa93f1dd426886e2a8d71f54a35549d820e043c2a852318fa248c2172c75905ca0b9c4cf549b8b5a1912a4cc4c30da5525e162828aa92b00b414354938d8e523aa48c4491031523e2d887d2933b1afc4ce548d830205a2a45c781104d444e87b9113090a4402918c64f0a5e48c2a44c5b90c29521e0b3861a91b703cc1b880a510de236aa42c399240a0f22a41c36b05f14aae1f792aaa9030e6c211547f92f222ca966c7fb0e3a1ffc909882907aa4b32a3ed29312b11b4e369853728f724ac4b55479858e0a2aa3bc71d100151d6499855ca8e7066499c46ef89c61bbaa38c80d280951be13486e2a8db0b4c207546b8e1a1b4aa34c18f28cf043412c5465873205041e2520187fa48029b4c77726d1480e4089202a8c7515c0c2816928c318141edc3db0fa5517e23d8168a8bb00b4013815b2741516e196828ea8b30eb41385457824e04943e954558a3e1e841c8488389ca248c4415453830a182c0b454518b8e045409c544f8e7e1d342a8544d8dfe1c92a25c13528930fcca23c8f31119508e28084a9026e508c26254458dda0a42a21c56b0b3d51063768292a87f2244461814f051e079ca1ec32501b950ee31c807d0dfe1ca2379c03701ea215a2bdc6f30af613e2a1cd3f110bd50de0c680ff279150d61e08146a86709b426454319246226aa17c5c7095213122c3c12f075a171c2f383c7187d16062c0858686e721844708372a81b503445b4877920a21daa16c5490b4950ae08485a28f7701f43dd5429829e004414754278f3e509623e882c87231df41c85423920a223aa10c07b0b45507e38184c6a83b1fe4394541b8a0e218aa0cc10f0b45505e1c983e091b3059c46c923e8a971e6c15086fa8a7f14fc2a5875aa82b0b343fc872aa82705e408a85f302a550462ea87d2a81f15ac070540d91860a429e0c0fd2781502e36d84d8a81304a43e95407822a04daa02c3930fa5500e1318286a8031b6c39553ff80ce018c0348271117e223443a93fd826a002c05253fb8bd218ca9fcc3d10fa54fde1ee87d2a7eb22fc43a53f3822e04da9f8c887026d4fbe00580a6a7db09d49f5c29327d3230c45b53e7917e22329f2c25b05254f8e4488152a7af))) (q (q (ReplayFast.packedGroup 6 0xa1c1cc87d28deb03d48ae43f187e21414280915f0dea45621f8d01102da012401c805d07e2457c37a915909524b948a794e7105e17dc8b092c300d624144a786cd099217143198631031e1fb487f920c929f00b44a78286a587008400c80e700fe063c87780f101f203ac79f915d1f6615bca15482fa9ce4b948a784a9009201740898021003200b40a994331132225c37288f3123a219427280e70aa601fc0c790ef01e203ac79f8fb31dd243fc1f983f7131e0e946698287105e476c96154e78952012402e8113004200642f481532866224c44b86e51216247443284e501ce154c03f818f0c5a43bc39380f101f21b3479f915d098e14cca5f52e58092017408981910ff25644ae280e70bd24bc24a7c39920220fc48af8e7f1d02253c97283c4a867054ca08d43109d14b961cc80270042006401692e52b91253e1cc8027004200640168e7f1d02564a37ac02d005e39fc740940b0db60a1c1cc941087e305b4089802d005e504c449888707e24564a0586db0b8a0a1c1d2813887e3504c449888702da18a4a2886cd074a0a1a02ece7f1d02481402e413f827e01fa02ec05d229e0aac8a282a5005a39fc74083f105460e7c3e9832500ba453c15591452b8241d40328061022639fc740812b0dea43041a38fb303fa4f64a9646298b8e12a4a0994e709910fc6017805d229e0ac489882b922c650cca05915920220aac8a295c120ea019437286f722b6570c8af86290be60fc44a755c380ba453c15891310572458ca19802d054a570c143871d0c6200b40138021003239fc74092e312a157360c79554ab870174a42c399078950ce0108019005a009c4158e7f1d0225461cf87d28c5312a403480650c5251442e386cd1116244c26446298be601a403294510b8e2214447891912a218a43f6948488030634ae1438f8d66457202ec02700420064016802f1cfe3a041cf805d22620a9c159914522c60e3c37b92e509f50e3e02e91310566458c1cf95c120ea01a403282a5022639fc740915b286610041fe87f9240a1f4c8af90110b6e17cc1c794130b8e224c8ac886f2b9950ce1cf8027004200640168e7f1d0250cc97295c4a867456c1cf8027004200640168e7f1d02457ca19959390561f4aa42c069054a12a427486e50e4d50ce08995c120ea01942f981531126242c443886f00ba44c41599163073e5214ae69159095250cc80881892b2550ce034806528a2171ca1955cd80c200bc73f8e8109aa14cc3e9812b2182153cad38f3ea90b017473f8e81290957160c8863680bb0e7c73f8e812b8a1f4c8b182ad228a0f4c8ab95c120ea04842de85b70256404486081ff00ba571c8af55cb8506529c14355c7832218ca02ec0652b8241d4089814f1126221c02e83a50269017603295c120ea044c0a7889310de0a94016828305d6570c02e95a8ab8b571cae255c983221fe431a55c79cfe3a049029011005e0e94ac683fd07f616f42db812b281643048ac95c70c6a457aae3d5c120ea0194089802f28a2221444881532826053c2f8915b03fa4584a9c8fb2ab8b39fc740920520220e7cae09075054a044c01682870db61f4c8ac85bd02564304ae28191031a457c87785c703d2546aae2d5c120ea01a403282a5022600bc202871d0ff2457c27d85c722b617cc1c754f1a9e209529f8c021003249ea4a6c62927e22532ae1c6b521dd482609a920904a9570673f8e8128ad56fe35990eeab7b07c40f5907502464302addc5c50b8e13548ac55b9895a13522acc5590c6556de2a99582ab6b15142cf55b1831e18caad3c085014d554634b9550ab2f140c272524f859a01fa444c6b721dd1566927818f2b4e430444490752b2e15640fe95b11f6556ce0c795b181fe09622acd5972b4e430444490750232493cad880e7021a03fc082915d1f663cfc04495b3014e4f5c43685530ab222748b081a10c761a7aad9c5350bbe4562ad8d597249e56be0c78258ab5b23cc44c5597ab4e43040f3888920ea04642e295972a3705b4a8d55ab8ad63eca444c5e1249e2224ad4c1db1e7d2226ad390c12022045c92785c51cfe3a042ef865b0ba64564ad481e7043e086c8b08fb301d256ac8ae95830aa64edc43e8889026e1f4c0bb83d1229d56ae07485350ab24f5aad4c18f1cfe3a04ad055a7838e493aad2c213017d568e04180e90189493e92795978bc24042acac56f285b040c2d1524fa1de493caca916103ce565c2e285df0ca6456434f95a3218255c4a16907522ba07c42b78fb2ab47079c73f8e8103d241d40c295a1a8ae05a2a16c1cf2ae23cfc83a853503e20454a118fb30af2456a927d0ef285a178480885d32b2e17149279075022a546e09b88851122546a927ce7f1d0206141ed863722ae1fb43e983d107ba453c8a284870556095492783f6a85b039c07880f91e7e50b48ae55979cfe3a04acb559f8aa615ac8ad84a92b3b17dc272559b879a1f4aaccc2c723d556560f381ef03ea5652acbc17502f605bc808914f20ea175c9fc5595a0ea555c8605593859a1012a80c0eb10fa07aca8093b6a8370134a0d55918032008403f558f802e007c03f558d87721f4aab8c22b2ae14ff643793fcab17511c09e5589809207a49285587809205b442b9439112217149fd8152ab0b515caa05583821a167a4b6c4af09ad1bc64c9896d0de156062b4860709ed) (ReplayFast.packedGroup 6 0x56ec0418533014d094e27b85692a7245740778fb28257004c8b1812b22ba144412990ef01f20c148ad8193202200e402e802f062e13dc2a9853f20ea048c86083491f66011cade935d276d14fe07c915b00720174089802f0092215c44886ad2586458218bc607062d0d268778579062f1ab48b0412b860a456c1298013004e008400c802f2b0204ac081856b00fe13e406f80e1030a1e6c37d8347034608fa095c2530326004c8b18fb30252430487780eb008e404401c805d005e07942a4957f2a0245642868862825304a409583f0860b094c87781930026458c808803900ba044c02685070b424574182907502460614860959101ce040ca0d94391f6621f42e295bd276e156cab69160860b009c808825321de16848ae81930026458c02e8113004200640168e7f1d02492c2a780e701e203ac03f8f3f029e3ecc0c888991126453c4658887026a0e941d69131062e0a0c18285671dd20c9429f8349129d153e12990ef0b42457492590110026458c283804d032600e402e854ea497079c01381f52b7a45847d9856f0206037a4a7d14511131bb414a45a184a622222a7c8571122044c0a742538026458c808805d004200640c785a122ba1444ae0907500fe039c0c780390226561a0c9d01102da20ba009d0110042253c009817502f243bcae6915e8027253c97281932262404401c805d0226008400c82530026457cae690ef0a9e01fc31b80e701fa04242f48fb322ba56f4925898720ea048c30590c122b60224281935d2ac9492e4498887026e171431c454f804257340c8914f075a044c8a7805d21fe512a009c253129e404402e8113005e0c8c09b88851116230c48994370a66153c8ac850b285e1334262915b0d9a004c9258727228a1b941495437a0224b944a7802f0646044c02e943722ba557c07c940ea86f253c80892e5005e0c8c2d2805d0226039c084955f22b9094e4a781932262404401782530b8a50dc8af85c722b2153c26a54378fda017408980212b9a1fe487f914f075a04d4a2383f884a71fb44a781932262404402e8113004204dc44688f304a6457cae687f921fe453c200c3ad07f1094ea1b9159129e4b94808805d0226094caaf94c922b9094ea1b915903261fb44a7802101ce4f242008252a86f40440c98113026e222c3f6894f25ca0174010953104a61ad4877818d2aa9094e0899011026e2234479913100ba453c1d683f904a6503e0ed90ee92a3182c31b494fa02239fc740894f02da539a4a7cf3f281e40440898021003204dc4a780e701e203d407490ef22ba3ecc2d0807f22be0604a1b895122b550de83a88851122504a4a8c02700420064017856b09ee037c111945c929f3cfca07811320224b9402e802700420064016802f1cfe3a04a1c94370a66253c285915909aa20ac4a8494fa0223cfca0794370a664b94089805d287204dc4428891005e457c4a7957d22b1253e73f8e810a0214248ad915d0b42515c877894f20e950de0898137111621cc73f8e81014e0214a28540fa5ca064c8989011007201740898021005e1714a07915f02f2171c8ac84d50a66150c8ae80f50a1e219442f888b10de04d405383ad0106453c7d994372b7d4b9602492e520e9503e2e281932262404473f8e81281e539ea2b9074a81f0174089816d281e1fb43fc914f075a04d4a42c88d11e60fd2a07c16d0072044c9a990ef01e2503c09a83ad2632453aa07c04900ba00bc442888b1122219431c940f22b61404281915922ba150c26a43238b8e56ec2a7915886330c643a38322a5cb00bc026804b22b645140b286f709f5064e0c9882fab8241d21f8ce7f1d021f4a0c9d01100ba044c0138019005e39fc740816d07e2456c41791590326142c284915f22ba56048b085a121de4b948f5940f1132232ca428fb30ad613e407086e50dee0c9414a9144a90b05b4285915f0032044c017850922ba56048b085a121de4b948f5940f112e21fc0318e7f1d02168c2a9956128a34304a04c12b281112fe04184bea5cb07d4284915d00c605b408181091f663cfc04184bf10f6224c062866d2ae912fe031886f110e029c25f81368b43063c9f841939d0239fc1f8915b105e4564808816d009200e402e8021005a064c2d0807901ce215c431889110e24b944a790ef2aaa043407f8f3f22ba3eccaac82eb290a0a0a2d0c16d009200e402e801923d6503c44b85a110c9503e0c790ef129f044c017894f22c2181c961d5391f6656f40a7494f83ea053a2d0c18f21de03e4075915d1f6615ee2b585a283273a0473f83f122b620bc8ac901102da01240a4805d0226009c00c802d22be171c4a786d925860a0c2bd85a123d6064ca1c81db1e7e0c7c07a80e905ae4574a078fb28b43171c0b6804900ba044c07394388af700b4141816d009201740899439003200bc73f8e8101ce47ac0c690ef01e203e40758f3f22ba3ecc182856b0af614fe29f85a0a587253c36690111d0239fc1f8915b105e45642e3816d009200e402e802700320e941cc828128a20f14445891310ca1334073853323d602e40c68f3f01e243ba4a7ce811cfe0fc48ad882f22b240440b68049007201740168287074a0e64a28888b10ca0f1400c80e723d600b4143802f1cfe3a040c690ef01f203ac8ae8fb32b1a15ac2de84f6905f009c0108019005a00bca0586db1056)) (q (ReplayFast.packedGroup 6 0x131616384c4a97b0b14abc5401858e50029cbc2a7272d26863a089a0a8d71d7ca3554ab8e82547aa4fc22f2a6952060c294bca86b0624a1a541787fa505a4cec78d1339031e07480c686130b0c18453b981de4ee29dac0fb2769261e0b68986930b0af44c2491f8592247a774c0fd1dd1517623d94aaa3f3010c8fc54518f42036c1aa409da81202740df4fc383e207d47e1515988e252021ccc39922b1510647f88590c854aae3ec92aaa6b31a049ac54378502258ca4f82dd05b200cc1cc8141079150be4808414a4e30b24938540f85961caaa03c50f01f6215a9f8c56909f921de07a8535099a21dc056528b846a4a2a9f1c6dd05094f6615686d12797096c13953b78dee13e29b2c1030ade4d7611792ee898b1b6c1434009807a2444431800909894d0e080931aa6131d3c3ac8588a5cb0eb409e52c38946095293dc5330b3d495e2b785a2a49707aca9651f584ca0ba28c6c1092b69094e0848252a2c70b2c9325161813a026c3ad45dd8bba1f4a8afc5430bbe56e28adc10d0b4945661cb8032a2af0eb417893fe895b12b4a9751458ade43be081859e9e7f1db428b85369d03060493d494f90224d0a4a6c79f08fa209a44fd0a123ea06ae0d781ab2459222628a853686a7558408c93d886970d4c3a7834a86631e24198482f88de4d9237ac6bf0f06256a356c71d0a9516861cd93088ab31b2436284d88aab03fc977454f84de44c229fc69510510fc608a951a873f142425485552b390e3e0b69406862f54f43e9430590de569a129c54501710916461828e823f24844658294802720bc73f8e81060a004a02ec3f52b5a053a009c11f0bd2004c03e805d0ab2457a095c4f72ae613ea02ec11f0bd2012402e802f0c3e17cc2f8915b22c213dc12995390aa615a47d9915d0a1e04ac860811d202200e4431887d048a03140418f3f03864632122d5bd0327071c877415781060c5a095c11f0be245842f9915b005e17a427b95391f66154c129811303fa4f649db411f823e43bc0c9815722be05cc0958113048a04dc9f18884848b00bc2e395bb0a8645620adc32d1111055e0ab914f02e2047c877812b0292004c03e807b0226009c0108019005a09640d1855903ce430497181511126225c437887f02b60914111857b0c3909168608fb3048a022434c95830a6656a418bc0e9014d056e0f382211f6602240ed8f3f01d2029c06285332b6d055e08f90ef0292004c03d815722ae478c10b815a860b05b4902901082b7009c01680190042004c03e855925c6075c1cf812c82af004c15f9145058a44c412d82cd22c604ac02e802f02ae226446582932882516c372915b29da3eca0abc11302a6055c0b681ff20220474860412ba2ba04ac0b6815a8327075c808412b8256056e808811f03ae43ba0acc5552b2d04ae01c804900260174089802f02b222f40ad81290256219444991590a22221c8b182c1058e0b348a29131229e096c1d6827502721b342e284d882b703d479f811f281d056644b81298226054a08fc11f0252430208fc11303d253a44498897110e247408f8fb302b245740c98063060a0c5c0ad9158860b03c41828f3e8647096c14743178ade567c8b04305802601ec2a4859e832705648ae804902de044c0f494e9112e047c7d98893110e004c02e815b22b200f4432850122b615aca10415b805e150ca9784d5202217140494159809205bc08981e929d2225c449886f00ba00bc07c86b322be04ac8ac957f0bbe3cfc1c784d4825700f42848864823f03ac9e58553022607a4a74889710fe224c437816f0092004c03d805d005e04ac8b0811f22b613dc303915f0d6654c48ae91590a86167a08fc08900f6047c8ae859f0a66029c2a48f3e82570224075816f03d24f2c333889e823f0224ab240138026048408f83f080270c140ac81810026011c7d980ff2b21004e8088305024643040ac812b22be0c8c0ad801322c6144c0c9803900ba00bc42f886f062e0414add8f3f071f14ccad34317860a0c5c0ac4323860a05640c0815b0026458c095915f0a26064c808805d0226008400c9439008e495c7d941598256457c877838f060a048c0f29011060a056c00991630256457c289819300ba044c01380210032042419191590b8e50e4026804722b63ecc2b5807f02b2037a191d01100ba044c01785452b7650e40268047297e56ac8ad415b860a04ac8af9011005e056c29f90ef01e20c8c79f453f83024fc40ed853e82b7056c8ad80e7060a004c8b1812b22be144c0c990110226008400c807f030606048a790ef0fee03e407580f1129a45747d98f3f0bda45841a4c23529c1056e07383050692056cac8453f8dea3cfa1a4c12b22be00bc1a490ef0d6603ac8ae8fb30ad613da1a4c30501ce0c5e0c09590860b004c8b1812b22be144c0c9901100ba044c017907500920c148ac85c728720c5c2f485f10be64584129915a862f144c3f8894c860b41d400991630256457c28981932022044c18b830521de0d2409b86b3110a4574448924b130d0d2601795bb0a860e3a18bc04900ba044c01785e90be217cc8b0915b04a61884a1c4305ab5241d4024801322c604ac8af85130326404401c805d022600bc18b914f031a564407380ff10be50e47d9886f06090c5e289805d022600bc3fb894d2b760c5c2a1915c862f01249f186f2860b) (q (ReplayFast.packedGroup 6 0x2222b35c73f104959a61528290accf20d4422884919ed59962cc9250ab3b1dccace488989862222a17c0db23a9475e28a91d691131634444510385a650ba5e5cc2717960d745be48b3a20622ca9efc11527bd598e16a840eacc319a466c565f8cd235a2b2ec42f0761542e112950aacb7097c262565990120b4c3b289789a03164c2cb8d00985f165c61756578cd249f2a06c25b281a09d2b2ac451184d19fe27a861c86171e4433f882085ff0bfc185875a916b1af426188b4aca703049bf5629ac52584ab28c2d5084d593e1ca9372934b0084b274427881e269440a4383884e1d3c1c1564f80de051ab26c6bf0f1e487aa44c4ef096d4d8e028804f0475360e6c189a890771fb441d9362a5ff1a34a44510390120b4c28a91028faf1f5c97f55d18dc65744abc52038892480ab25c76b10d159268fc83e4ac8f4a9496d54ef87160b4c137841529de0ed2924d2490eb20d42b22c8050d7e1e2ca3f5643a3a62592b20c47b2c2958fe2288818ac7b11348ac49af85c60d524c0c43913021092398c199236e23fc9318859135e1cc2af8c51b2be158ee41388290f3a1a7a398c8150e6255fab1cc1c7238d14be3e893dd0a5a193a268c4d1096d06c60d8852f0c9d09fe13f83c6a9530ad4a5456378ebe25e2b1ad16103c94eae23293aaac671a3496c53dd873a4f72b18c7590a5a14bca898032ac5f586cb09841d2c531d34b144981934a26025e9d59d17a558b61dd87d2ac57074432755e791aa579ab14c5b90d1a193ab13c04300820f22b12d1d328d9557e0bf955e841f0d6c10753838eee4e0a13fc27f04f60a8a8e8c47723a1576e22d95daac4721648dc5245889a491239cc809238a1ce2b10c39108a920be0d3882e8153020c07480a8ac3f0af41be561d8d2a581ab0dc68d1051148e406879f0a45586634892128a7f11ec29f56178cc6484ab0ac69b1051584e3468824ac2311ec41347398e72264ab07c45b081d490e323924287071a6c1c1560d834e1cd2b05c901270d582628d819908b61a048e0560788f620b2b02c47b0d3620b297bc11502da4bda2d0c44d0b41258e16b896287f70e4c0a183fb07891be63cb86f8a3af475c44454258f3e5092b01c7730dc556fe169843108b656faa12c69b2849567602280430dc506be36281ae97a756745e941af929e0e542dd937317a606bc13d92e2a8d71f5c261928f28d5580633392b2a63b16ac98e55ff8a2a5752afec06d00653cce79991090a6a441aae7c6bf0f1a146c4bc538385021b8cae79382abf7060c92955f98ea21f4aafbc39525ce4c42afac5a92b811ce639c87c1081d251e0a4828d07d117be2f78946abe71b442635311872a4c420dcc1b92ae557c63ca8978abdf014c02a86feabdb0a3c4648896abd71a0495955e9979a0d6c5c146438b56190aaf3c45f26bd579612f82a2a5ef4bdc0a755e3807200f42e755e188e220a2aefc6bf0fd621aaae0c6bf2b8157764658854abb70664ad5933992024ce2aecc58f11111e8e26187df0d7a145c3b19293125225e491c87a30a6d575e23b820c8e2751ec38948b58b9224fc45a55d58d7e1e344bc44139202104a97dc5b90fa51b7e227828127064bec36f8319016a47f2ae9c03109a255e2ae8d4a3073a48faa35c4c328d54aae21792aaab9f12e409785ceab8b1e842bf55c3a85e56aaae0c7eb128d105e404895712ba251c9318739082d25ce27189731339190e28d864284cf0b7c14e8266ab7f16ac0cc8517288246da5e9c4d50dc52bfe5e98b1708b22bfaadec02f037d56eea0481be97a7116c22f8bd280f301f403c837ca67f43ec854820120a1440e3b88978a1230b241be508984f20c8282ad05f04123e9a7cecf9d20aa08248864fc989263dbe7e1909103f23dba7e1c1f503e23f227cdcf6d2206414c1048f9a9edb3f0c84481f91ed91116222933eab6f16ac340851b0c8948c60fc8f6a865f0a3419742e585ca48c421455b59aea1c146bd559f8fbe130cacf95ab8b56145c32155a990d62592acfd47d0dad567613d80328b4311b42d0558189aa55e2257c4af09a92de6ac08b79178d565e0c581468a9f10ec2a75593830a05a2ac4cfbd0ab645d2ac3c2cb070d56061b5835b181955fe2d58642aafb043c1c344b5896a170a5bcc36516f15286a5087290db948de91b82a2aaf704041c355798dc652841415573873611bc21552498f424922ab2c18302d1557e08d81688e7b1e541ad82d10e7955761ca90a08e7b146c39e935eaab310ec1ad82d125b545669d7874f22b1555613782d32905551e27b91b2a60f145c9834ba58ed21dac5d2546d871610d4a3646f18d7e1bc2aa2c16f2b1154e636387d2a6e720449b942db90220b6a04ec755013912fe0ba84beaa6b533c3e9552f8a0255ea02ec17100b9512e0bb944a92e71a044b952e790224b9a975c05525d546f63b191bca36b145c8da49b1901226c2a1bc44f286d21de284887686a707f41a9415b855a056a314c5050c515076166941ca5fb16ac97e531d8fbe4c72397c2bb0e5d4b960bb92e49d030144740551f82ee5512a8dc50d2ab9545e0b99546aa0303bcaac54e7854e545aa70c175026d4f5e07493d6a88b0ab4a225459856251629bdc5c526f54e6641b93988117198c04552d78cea4b5aa5fc84126c512ae36084aa84bb1b0c12e48678d86219a945c56f2515) (ReplayFast.packedGroup 6 0xfac67b96890d8a35dc92a83fd18c22b545e391cd0e112b561c587e105a609bc96d92b507611c263628d770d8e35f49cf87070e1231841c59255123e0fac67b9689080e2b5456c8d8508aa0bac3b387010fc207740e888151a8a26a447294b9250e535c3fd52879c82369470f80f102ea4a1a9cfcc6107d633dc3628d770fc20e2cb4492a9178e47349ad5255907e47342289254a53b1b146bb86c71afa4a749cf87230df61c14b55539fa53a0fac67b96890d8a35dc56d8ad70e921f343a987cf0d961b241fe952318c21f841c596af178e2174169826f181a394c1d888e323a651b420a845708b6122c0ca834d06a22d8c71883d701aa07549cf56af8ea61d04b5656ab8d8a35dc3a987412d5652ec6308e6704de2f1cb56c1e306395aae1fe8451107f1bec67b883f1b094a7667b96890d8a35dc3638d7d253a5a661fe86fb0e0a1c8c75f5689886210ccb44529d8d8a35dc3a987412976318418d842f253a2f1ab44cbc7239a3612a93c1232a4d579e36286c705821c92adac07b0e4956669a485a29aff52fc5cd4d79ab321bec4208d791afd566641e88452b6952fe424884b0df54f6e0788d8782ea095241dd4bf10765a6267dccfb107221244218d8699f74f6c67c883119f54f6e41a93daaae7145c28d8c98a64b2f7c1ae8b94911333046598ce311123292979c84b1aed49064258d849b0700c414f84f888df11bcb0a4d81834e55ca509c35b06d6284a6a2cd831029346631587fa98130e2c4ab895d11ca498cb2e8489081d2a564258bc692df265c4b7899c8cdf16e46b942e58f2e57ba0dec4fb285d06ee0219598827304e400882748373302468c8d45037206ec0de866f1ab506f622681b30cc619bc54a8a9705c906e60dc81bb8cae36120dcc1b90cee14a492091c70376275c0de89d9245a16e49ca41b99b0249043ac81b89b0319dc3398b3a9ae7014402a861c9a8b30244188d449acf4c9442f4d59aabe052a6a2c84319ed34ce97980c49a33302464b86571062325262ec39d0fa530266048c5d08ea346432b8c949a33302462e8475108631ba62ecc5d162a19c433a8c852a9a31f2679cb2710862d82649c6c909f131762388c098cc620a245ac837109633ea37dc6fb1ace33cc32b8d808e6f1f7c45a46fb8df61cdc67946fb9a6631746a286fb0cbe34646048c93089a476c9d18d7298bb197437d4c098df61974604485daa9e2174aac4c0999e634cc6a28d591a3246e44ae92630df64e8c4c78d7318121dccaa7963f18b9356632f86fa9a67199c3328d332a9a35626c0c8431b011beeb448d8084f309e437d464588b61a04451851b05aa0664b048645092e579c4ac5553aaa613a2213c38b0fba109a912c7eb244957e640795f90c9d5aa69ee87d281af14ac06b8588ac6f1af4b1b52a385aa4d7c95191b68e4f1b1c3628726ac971af440482d32c95421616382849f7f3efc0f89084ad4f0a84a2852258f1a4892b52c2c107cd5a8e0478032a5f7203c97d46fb84f647e4b4286fa8dbf1ddc36f56a181822f9ab4fd26b1af525e635e8978ad3b1c343828ceaad37096c9f59396a9ab2024a6a473d88be1cf2b41c705133957c60cc938f0f8618faa6ac6810332146caf888fd12b247a68f4924c8b23119433a8591246b093c451459188ca066428d88a30b2223f44ac9234a3d31f0c3224591849203043ca851b08ca0b5440486bd11aa24ccaf891e926be0ccc9ac875f05521644a6a48a38332146c8ef88a32466471491ac6450f8648d2af5c0c12bd61a04b415699908a36128f4c6bd23d122263b4888924715a5e0f18550ac3f040419d961e8aab08542aa569585f603cc17c51e98ed647a2444d47b11114df633593a285db1cec17649478cfe13d499e937d02ca48f22bac7590aea0d522ffc9470bfd5a4e26191d6abe30b54af85691a5f24acab47c4170c8925e626187692d1d20162d488048b9f16ac26185ce900b18842e447bd900a1e4428a897911fa26d43de840ead1f16348eb47198a2e16ac3b484c3100a1af4a1491b9263a25644ab9293125225e449d92390a7614dc3c585cf0566144407a81790e311c4e2618713268d5a3645e88f0a52b1d7c26185172372165c94a49738fd625cab45c62125f952fea5f8d86ad13210c679568782ea48224d8c95323a626c2b42c2c70e555a0e4ac893326fd5a063048630ab77164cb00928526b101e603c9268a9a3336c3868cd49af31c2c3818d789dc73a443d78ee285db0bb429d53298b1a145499453a3a3722564494851709861da49d1931c8e33534438c5429a37251f49a352498f3a15fa91fc1d70bcd45868b095baa3a3042c1c34c91a6760e3a636c095037d2366648884b18d91a4e0d48692853311ec414424382ce1a643d080db08ee4744121924911b20a6c14c923f2742185c04d87d106a2260c1f1523f831e01fa46cc4770d32236491f945109de0b8c9ee524981b61e84086810b2491225644a88c7285159fe04180c2acfb263c1c2567b8c0a1f4ab3cc107070d59de91c84c30e254c7e40392ed0b5a4c7a98ac447028a4c52936c5ad0cf249b2943d2872a2159d608a9438ace7145c4bc5671a452528c37d540d854e5032af9c50d2be5574e3ba95d2a68f1f7c9a352398fbe48e29c8c76b272152f613194bc8b0f0fac2c352a98ed64e4413792a8acdf05d4a1c566d8ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c38893a9281e3b441f781d5051e096c72e804329760b1414283bf088a3ab427f8dcb01da03a49e944ff80a21b1c36495271c3e102446c86ed1d9215e430984fe851f516c149828f1b961bb4192823501c615e4764540f8e220f54760818300a22314166940f1cba096ca2d828f1b960c9411a958f01b9503e166804300fd4f4e6d283091d054ea6156938d9c723b42388c6c50d8e1c4415693171da11c4607383d51d82012c46286c50d8e217c1f78ed12aee548c3fc8e5d1d9a096c287945b1d96040c6e544e19cde012c462889300721f3c3e386c71c060fa40b681152a3a054c2f4935b1d060aa49cb8ecf27a61c44073938d25d6217c6e58ec9065213849d4471183ce1c4412c8dcb03e239029e9c16d022a054c2f487cf0f8e1b1c0c892eb1d9a504c764538d8f9e1f1c36380e702064bac9c6885e8e23079c12c8e4101ee07a442f8e1f26ca3b2ca4f8710a72f17a436386c90bee13ec764535b83ce4d6c6e58101067e556c70f81e923c639029adc1e703e24f347204d4585920f4c4be83d706763b047018dcb040e54720eac04b055a217a0c3c04b009239bc1eb8e0280f3042c1f5828d0f9e01e41f08d4507c901e61f5818127a5000e155804b0d8a1b2c03c8041272e503c9ad94fd1c82042c0c381d507ea23ac47888c3051e000c12d88651cba0b0c1848da501d2372c027807ea9fb01e49ad940f272e0aac02586c50d9612841fb88eb11e2230c147800304b6219472e80f1061236929adc16b02f605c47208e0302360144b76935aa61f012c72e950504b64c3a9cbc07907d60a349e9804100a205fc1f78ed12d6e458c9cb87fe80f30fac1228078a72f52e49c6cecb0e23140c7644481a81e0fe21f7d6bf0a0e0da6a5c8ec8848b1f3c41f83c527a101e66f7817729fa0aac146804b1cba096c1d6828f118a230c45c88eb271a0fcc1fa8079048a215c3888ed083ab0e949e88e5d075a0752122c7ed2d6d01e615583ef1cba096c24f8e83048a128472080791b9603a46d284952dd501e62508e41116e0fbc72e825b00f20bac9cb945903ab0ea46f781d51d5901e62508e41116e0da447583ef1cba017c15580791d8212041fa8ead075a07546f7407984420cfc03c436987de0da2b76c21b24d10fbe1f78e8301ee03cc2488e411b4a5bae0ec8eac87df20fc24a8eac86d30fbc72e939706d23a0ca07c7ed0d8a503c3f98ed0add30fac146814927a55b9e0ba8134adcb1c2417580a4adc74bac76456e185560a3ab6fc1a524595b7676796db905a5b6640e846cadaf33541378b948e0f2e5c381870724c15b5607580f71b7d4d6e020935aada720d441c8ce4ada31c1438186faad9b5b340f481eb1b695b3e36286c724de1ff2b66cdfd03fa36e2b65c0410d961b2404a811d00654d5e0cc866b26ad5b268e991dcab0f4a74ac356c7ad8e030aa96d52d2d8f21e44558254ad871ad47664e7b96f239ec67b4ed5ad863b52b60d6c11c895b1617891c8ad873b943768e72ad8338cc3768e4ead7f14342898ecca71b3974a9b8e6e9cbf3b243688e5ea48336946d585c71b193b8e9c692411dc55af6164957cad77077440c539fa73e393a2bfc57f1d1d386e6bb8e1b18c1579e3a987cf2bcd5ae611091e2a483210c9204e759cea1ad47195643a722590ca3656b785961c9ab5ac74103c62062384c6c50d961c22b59c1dd2999158e4378562a123041c18681cd08aa1cd484856b19b423ab429a8eb4ad5f364c71a82f11c6157f636586c900e657f2b55cdfb1b6e07c4707569985820a8ab44c07700e60df2af3c1ab085153ae0c08d449d3712e42f34ded9cb63a6c1d68deca9731b1c364860b09f5394672886d11cdd52463e786c70d960f8c4c293d2a73f53ac718535b83a6070497052cf8fd64c7a850c2c703765132754cd8f1c0e14d4701457f9bc2171c741446d88da212c2bf846d0d8a33a47548e39116a21041fe952319fa30b473391cd04de2e8271cc6c50d8e4c5a2bfc46d0f9e1b143638e390e4652c4850929d0ffe579c1f083e51a8a534c2bf85a51082197c67e457f8afe18cc32e8ee3908233f22bfc7490ea2182c30481670afe2cb465c86751dc54a9e3e687cf0f8e087410b92e8a53b1b1436395b4a4ab0fd4b46939699271b1c64950a18d8e1b149378e399c7211b2754c6c50d8e33a43818cf09cf72fa41ae8ba09c731ff445a4ad98f9e0cfc19d83e0916b211445a489f9cf638fc71c84911c6920fe36286cb060e1c26161828488db20fc23686c50d8e1d9c56c446d907e11b46308709192e1f3c22383c2907f11b46308709192e1d041fe9491107d11b656b8709192e2b6c3a487510f9e1d041d2846d2976227c67b86c51aee2f1c21d826f1cb211349ad4e1b84de2f1a236c709192e33dc3628d770f9e1d043638ad90e02579c1f0846d24de534c60692a7178e4b3c850470999ee1b1436387cf0e122b64a5895e707c20f9439294d300f6351610e825895b333dc3fe94be8ecf0b1c392470999ee5a243628d770d8e35f438487672d3231823b3c6c51aee33dcb4483eb253a0d5c56a8bc7239a36141d2870929562b6c56b87cd0f9e1b2c36480b10066073c70d876703be04b420683d51d511d9e3628d770ece0e2c3f08cf72d121f343e78ad9076604bc213812d08b605845b14ad98d8a35dc3b388e513522052384d29d06ae) (ReplayFast.packedGroup 6 0x543c438886328360fbc76494ed25d1000e00181c71c81000e0478e9d02ee04bc00180f701e203ac7418da51b96091401f81cd009e4d94a938de51d9e380c9cb81f527bd000e0478e9d0942023c74e80c50d8a1b2c00183a5075a0eac72e8ead00864b04144920b06260bac7378da502b60294040922d02465ba4701415b90e221d44708186818b1b1436382a505721c947684003811e3a740bb815b04aa031476081e70d8e1b2c10a887111ba0dc422289851cde000c19293431b9607e40f88ecf1c0655c4b614445811e04bc3e783c71cba3a740bb8e83088a14640e78da48a3300e417880a527fa279c00693ff10bd11163a98741063a073418d4371811e04bc36286cb048a3a0c222828924160bac4d08e6f06e20c94194931b1b951116047812f1d3a05dc01c87cf0d8a1b2c1e283f3289623c4003800b022a21940e68e0307de369476880a505d6421210ac08f1d3a05dc47783f282b7023c74e8177025e1b1436388af116223bc46f815b1cba091474182b5030e0e941fc87ed0fe6445c7684187811e3a7409782451d060ad40bb80390d8a1b1c36586c929c60a249058ed105d639bca0d83711d920ca427c856b1b95056e45788ef019305dc15883ad07e503160fd81f71d9e4d946e5408f811e3a0c10a8e4101ee05d422280c50b16056c43780390ea61b143a084a3039e07440c38da5063e03245cb80ad014a4ff43f085190ed21b4a0c3ce83056e03dc0c387530d8a1d0436381cf03a23694756831f0192125c3838b98842b071c222408f888a056c44386c50d9608546d2803f011e0c240e68e5d1d5a0ebc0e18e4102ea04d40898115245a01447014215888a056c4378d45042a372c04180a505d61c2472e82f70c2508566a2881d1c723b44222815b110e013ca0980951cba0acc10a8e4102ea4ff409a82eb022604549168e032d120fbcb0f8325261e39ba6a2c44501e203a47208dcb042b063410a9268903b11141d294bb1cba0ebc309cead0c2603c40e28e408c270314087844502b621bc3a48613014a020c6e593651d9e2094236881d1d821c4619f955a8c271c44062444582b621bc70f84451b4a35143098e829a8b03cc064950e8c27184c72080c5021a063470f84451b4a056c43782c91a8a03a46e58385067654649344d45aa1e1c4617596bc8c27387c2228da5018a056c437951105d60324b5e8e82888b387c08b818702b6221c6a28e4102ea04d41d294bb1cba184c22282b32719184e06286c70d92018c30987111da20fbc2838e0327523b2444b84f910fe154c2b595611b95184e084803f1d9a5afc30985051da2060c76482cd23d535166a28e8321225bac08b815b110e04d41d283af29763972848c18d018a042401f815b117205b470191f11d0239bc1628e5d03b23ab417794e69a8b031401f811702b6221c1648d45026a05b47408e029a8b1b2c36283091cba0ebcb7544459c3e045c0ad88871c8205d409a83a5297639741d78ead088a3a0cb5a9090888b39040ba8e1f007203dc431887d088a372c9258329065639bc1e98ec0888b00e4720817501ee387c01f80c5025e1f343e786cb0d92013c0468033025a0d2476781ef09464942062d4dd018a3a0c0ad837510de11140ed8da4888b0324a8793d281931b1436582eb05e24f3c72e40c582b622e40648e6f06ea21bc6a28dcb287a369404180c51c820294175870923e63972062cd451b9650f46d2808302b60324737837500961114765886f007205d4b728e5d02ae0a9c431887d018a07dc9ad8ec0818b1634062535ba6b60f54701543d9a8a372c16480c91cde0dd4025844500721b143658309020e3974153943d061a07341be8e1f064a02240ec8e4102ea07ac431887d018550f636586c5061239740ad88871d5a0ebc0e781db1c3e3904a07c1172dcd35160ad8375110e013ca098e5d281e39040ba8d45007e0234916811303c63ab4943c3af0269351601c80c91cde056c45c83752826397415384450096503c72081751b4a3514756943d05d60744943543d9cba0a9c08082c906fa0c949875413809e0b240ad886f0d8a1b2c02194bb050a0c241d282eb1b4a4ff4a87816d1c3e549c701540f82b622e40648e6f1cba076c6d291f383ba3ab46a2c2f729cd0dd676580f501f236940ed8e408193111476582bf12fa032407d80ef1d060cec6e540c981920f5c701816d057e25f419283d31d82061c01c886310ca237444b8d4506ea3a0a064c2bf12fa0c941e98ec107ae380c8f9889710fe503c741833b1b96081c06485530aae324c764540f8d8a1b1c15782b71cba3b44a918722a3e70f4c76083d71c060afc4be87490ea63514a8e8e8306a2082c0f981ff055e3b3c7208e1f1cba03fca4f80431d9247cca098ecc82b7224c0ad83d707a6380c760951d03e607fc72093d3838e387a9d4ce030d8e1b2422286130e223b442838ec909f213ec2b4856b0bd23b3c6e58209130d1c4616687f90e4d184e3e787c70d8e3b342828ea12dc5111636286c71d96143ca8184451d9913fe3a4882686eb03ec24687af06e9138610d825882b739bc3a484e107aa3b040ad96dc851f089c98d415b87aa3b0446287cd0f9e1f1c36286c7051e01940ba81791c823b34a9a821f2a823b24013815b1da211163fc957682b7056c3768dcb052a03fca1e428f87aa3b0446280390d8a)) (q (ReplayFast.packedGroup 6 0x1b440f3804f007e48b408982150d8a1b1c11f83af03c63aec7368eb116a3348c3768d5e847f017c03086c5026a2214445889d117a54dc13a8e131cee003469181a0829325f404680e7023e038419f925902920dd47068ec70692509cb6c8eec823f0524027803f011a48b4089897d06ea1b2c362830901ce1d242a9856f0ad6322c08f8e0d1c5620b4b6c8ec6823f1b2c4be86c506120dd4046804f007e48b408981490aa615bc2b58c8b01ce08fc0f7811e847f085400187490ea61f3c3638e131c2237ec711951b04b638ac3768921105a10ac70e88d9119611b42339444823f1b2c4be86c506120dd4046804f007e48b408981490aa615bc2b58c8b0f9e1f34afc821500c2039c00184b90e92382c715882d047e11b406e832516a2394472f951b0dda047a5a8c6c50cd22d42715c233067e0372705c7cd0f9e397211fc08d009e00fc916856f048e058411f4c8b8f9e1f34afc897d042a015c0738003007a1d4c36286c71cee398c7158e0b1db23bb412d8e8309521b44376951b16aa357c48d8233109e10ac0ce8c8a9d07079c0f680dd067e3b120a4c08d009e00fc91687cd0f9e052472e4e419c820542738c4a909c939beaf6814e9c83225c48e84e492fb03dc07c87cd0f9e5b544be8e89009e023401f922d1c8205240e78e5d83be04b2720cdff06921abc7484e1f81e2024c701d33b2b4d37be28188649b973a7c2498eb48e2304043884da5860a217a6bcc8e107ae38126a2c11728712b6616693c8857f1d243a986c70d960afc15191f107a6043c99641d580a207524f3d39908d925f607b80f11b352386026804b1ce1237e07c952091bb3baca948eda919338c410a8e3304b6044c04680fd1bb21f343e78dfd025a0734a1f8e3f110a4a1a457c2cd23f921d63d494c2903b0ca446d47ad904e33ea383c16d27bd184e6d3855b1b59146611288268347068cb6f44d782da59d2240c8cb11011116086820303fa368ca758d8e86eb1b14363926e80070dd400143ef887220521bac6c50d92135c32d855886e71b14363872286d3119c23643138302569208ec05102460da2003d3e10149000e0018def000e3b340eb86b51c8103163e6805100aa1862003c11d018a182400342718d8a1b1c6bc411d800637bc08e955f000f380c0018def0396075c70f8e4104e2001a08ec0c5000637bc02087510ea60474028817f0236552411a922d03be027a08ece03023a0c4c70f411d818a000c6f780410f9e04740d28231250648b2189c0031bde075c1894371809e4db2189ce4103ce001e0b78119000637bc0f081df1d5a36940039511275a21c2138c0031bde07a40f88e1f011e372a0eac11b2459056e0b896e107ee232447840c59d9e000c6f781d70d5e3902047c04f2d9501e636386c909f5001e17582f705e639743848e828007000c0478e9d025e0ad41588e83048a3972001c0031d96023c74e8177000e380c08a80c51b4a056c09a807901f65244741415b811e3a7436286cb074a0eb41d58e5d1d5a0c4c14440c5800e380c08a804900063b2c0478e9d02ee04bc01c86c50d9603d403c8135074a0eb472e824529c60a247418ed12a060bac3d6849f24c101e608a80491d96023c74e817700721b1c36488851116224443285031d9213ec2f48152800f000c765808f1d3a05dc01c8051018a056c4458079000e372c023885f1172075472e83ad2a3e04d470f8113002209c41b48da505ee074475643698d961b2401f96a283ab000c7658079018a023c74e8177000e372c0ad888b025e1f3c0ea83a5078a04d408b81d11c3d0756047812f048a3a0c0238e9d02ee00e436286cb2416538c1448e6f1da20bac1b9400780063b2c03c815b11160314028808f1d3a05dc01c86c50d960da474180071cba010ca938e1f022e04d41d283ab2416538c1448ead1cde3b44175831303aa36944378186800f056c44583691d06000c7658079018a01440478e9d02ee00e41d6951f026a387c00380112a4e217c01f88b91b4a0bc41384369811e3a7409782451cba547c70f822715b24d0a03cc08f1d3a039c07d80ef01ea03e47418dcb1b4a390403c808d043639bc19d80dc82b7000c1ba815a842b0af419d897c82b700e40018ecb018a023c74e817710ca011c6e5804d1d921b1c36484f9297215e476686a51d9d0316287850306d23b32001c08f025e1f3c0ad83c7048a3a0c74e849f0006387c08b808f1d3a056c1d280c52895056e0018e1f022e023c74e80c502b6085472083711d061274a254371842a39040478e9d0942023c0018e1f022e3a740bb815b026a223447980c5090108560018e1f022e023c74e817702b604d4442889d0e921d4436386cb0d92043410a80791cde0af4a4882a303022b6412c8dcb03ce087c0b396070112068476781bd1a51085610a8e5d0006387c08b808f1d3a05dc0ad8135111621cc74183711b4a0bc40c343719d06000c70f8117011e3a740bb815b026a2234479808f1d3a05dc0ec91ef1d5908560018e1f022e023c74e817702b604d444688f3111621cc062812f0d8a1b2c12294e305123a0c76882eb030e36941898ead09221fcc1fc4187810a03cc052415b8006387c0478e9d018a05dc09780390f9a1f3c3e386c50d8e1b2c36483ad075639747568043048a538c960828924160c4c7418ed105d639bc6d280f30096) (ReplayFast.packedGroup 6 0x1dc0218d911b32365c04493d901960bac192837c823f36b43a4811e827f36b400a8d930e92088408fd6db1b45047600a8d9303ae023c6d38079000612e40478da7023a36b4a6792411b1a363c2f48115002a364c02f838f110a22440a8811f038e364208fc0e703fe07f46d18d8b029215e46d480e301f60cfc6cd411d811e369c00a8d9301ce1f3433180792b5e185a047cd8f00061f3426e84a900ae363408a808f0cc617dc30e811d023e04fc6c582090ab62d4209fc5f7000612a402f806301ce4bbc2a984e51246226c0a9411f823a17dc331800309521f343e78d912bf208045a88667168d04762fb8663000612a426e80151b261d240f38b510c26362c110882d0ce611b2047c0151b2636b40478d8b044604746d480fb1b36047c0c69490823f00546c980e704b104766d6808f1b16039c92b408f80ae363c04780151b2603bc6d480ed1b36363402f81c703ba36446d0844527be0e941d793d11b2d023e0778da901da366c1ba8db1002a364c6c68115000612a402f80630bd217cc2fa8dab031e18cc2e281c71b221114044838f28462214445889d1226068426486cf2369015e00a81d71b25005603180e7000603c4075897d023a53fc6c58375042a36c46cc81491b4e12a437680151b1e015c6c8811903d2023c274943129d1023e0a48da70bee495c6d64057800605246d384a9011e4d946c68dad03ea17dca088986802b03c408e897d29fe0dd46d880eb1b1608546cc81491b4e1bb402b804f2a4e005202bc0030d8a1b1c021811f1569005608e80f112fa03ac6c582151b3253fc1ba8db10292369c376804f00061d4c3e786c50d8e364400a804102fe015c6d0842911b210246d1833f04664a2c6d6927303de0b0c5aa811f8da2365a02bc0150082075408e80f112fa03ac6c582151b3253fc1ba8db10292369c37680030d8a1b1c41f8d970da2015c1198b550496338202bcd910e921d4c3e786c50d8e368c21581ed11b22d5411a80d5105a0da4600401581e204746c8897d01d6362c10a8d9929fe0dd46d881491b4e1bb402780e700061b14363811f107e365c3688015156a38ac9168da303da05845aa4015823a03c44be80eb1b1608546cc8d9704b6000ca7f83751b621b446c681170292369c37684a900ae018c01e86c50d8e020409f8da303da00544298b551246228411a951b09d2068433c8dac827f000c1ba8db11b2e1b446c687cf0d8a0cfc119928b07aa36b46ce83c703de0eb4586411f848e079208ec97d01f2017c07380030ea61f3c36286c70d9600fc184811d11be078c730804f011a085475a922d1ce6044c08f86d11dca073c7138429027e07547158189079237cc761888d075e120c20481ed11e62c0caa182351d3e5074770413f81f204744be80030d961b141848e61023e1b4477282cb11be013c01f808d245a039c3e687cf027e04b20c4ceb5007e0d2208fc0f90d9625f43628309023a398446f82151ce6096c027803f011a48b408981e31d6a017c3a987cf023e108c0c488b7117a222c11f8e07069307549438df2847f017c03080e7287d062612d806101ce1b14a9b827305d6110421a80b90cbe323a08fc97d023e0b2408e88df009e00fc046922d01ce1f343e7833f1c56556c8fe812c823f047407c897d11be085473981e31d6a1b2c36283091cc2017c0308e9f1b960ea4a9b88b911da0fca08ec6cb12fa1b1418480eb00061b1c1ba811f1baa36ec36883491b9a062411f8dd11522014c4c28dc90c5204741eb8db71002370c48f81ed0fee34bc5ac84e302ce3552314cdc91ba2373412380030f9a1b146da86190be618a40f98db3169252cc11d4a9181d6047c11f8dd106923734001897d06ea375436586c5061236ec36886c71b7a1bb454887fb1ae12a461ba87f11ba9247e6e88dd50d8a1b1c4008dc30fee35c211fc0eb023e0d246e6800312fa0dd46ea86cb0d8a0c246dd86d1007e039c363891f191636f43768ab7047d247e0c4800301d6047c1a48dcd095225f41ba8dd50d961b141848dbb007e039c028818500fe0af46de86ed0b0e245493d95f28b0f096c030953e8313000c075811f06923734254897d06ea375436586c5061236ec368803f00c6039c3a487510aa616240c480510b0e55b40c285c500fe132415e890d1b7a2464a8d4587807e047c365897d0d8a0c240758dbb0692062408e85531b9a000c1ba8dd50da21d4c3e786c70b0e0f5c48f8dbd1b8e10a4a8d86ed1236236445c9537086a4f622c3c0eb023e3744001897d06ea375436586c5061236ec36884b90f9a1f3c6e1858703be36ca0c4c55301d637340758db5000612a44be83751baa1b4403180e70d8a1b1c6918dd11d4217cc2728d511522246c376890b1b7a132415e85c7292201fc0c48db29a4703ac001897d00c2039c6458dbd2a361bb449088cb27c9322e029823e96a3017c0318e40869325f4073805500f2324c2b4834901d6047c64985691ba652e43548dd0869300fc3e68617047f49c4a4841498ad6324a08fc1cf009e00fc046922d12fa1b2c362830901ce047c92c80e1067e382c1a48149284e398cb6c8e5a8293000c0a486d1011a039c08f80e112fa4964027803f245a08543e687cf0d8a1b1c0ea834902c657e4a13807908da08fc6fa8ddf16a237c211fc08d24b2039c070942708da1f3c3e695f90006))) (q (q (ReplayFast.packedGroup 6 0x553437f85c307b2479a1b4c4530906115c32b865f0cba0da450e8a1f1452288c4e189e52b7e289a1b4c6572b3a01041b489c5138e27044df885d13a90da6216865f0cba1b4c1f5836907161292369d59d00ee135e39287fc894b56741b486d3081e23ec8e988e5120e129452f88a113d11296ace88130082093c25284d711420d6c50844d789ae27bc4f5937d13d90da64098369148228ec9be8a3e8907006c03b8041054601d40398259002e0374125842d2b3a202c01f801d008620a441383850e4a198c39f874f0e9a1d243ce87fb0ffa0c74ac284f90b460fac0e883e90e32197432b83890daa120c39e8a03146e28f4127845f215d120e32b8813139e120c4e9473d80821cf445bc46508b6281a39ec6d300ea01cc12c801700820374ace840f0afe23ec472873d1142093c52f48a18fc24e2239ec24f13d11b560208a011456287450f8a2514521b544e189e50d7a202439e483f8cba18ca369c04105aa0b4c4f144098fca4c7a125c83f081220fc125865d151d092e41f824b0cae2ac2125c83f0496197c53e424b8b5620fcace8abf0fbe1da42618517114249f4125870125321a94369424b907e145cace8abf114225ec5508853150e16ac3ef93930ff6187c12592989143130c2d587df12b2255c949893b24724e742e44853acda4864b00483f907220dc53248018a36487cb0047598b2e44d238cc03f008a1de42a846d594461da45154651870a0c7226bc9f92b3a27c2222c7df0e3101060208837008220e4532442b8092135a0e6c04925e101064c78409039a194c4c7807500e601dc56b8041158256744208ae2808307344c7844514fa2ac456b85970ec601cc2d28045008254cc55092ed12b24a4c4ab92a1146a194423b85ad100e007436687e108561b549c889fd05ae1d64b5395468eb3010403b8ac90e4a57041d39030888b07344c7865908891cee35e89948e070eb48534651931e29cc328884315c519460e68045008254cc4c787030ca22ac2381c98f13c229cc127807500e6096455086710032005c31d86a10b4229440df92228ddb21244e346cf87160664881925e8c53497c39d95f08c271db498345fd840a07f483045f59f5208047b245e78a6a055a2bfd0ad1f3e415a0e6c98f039913960cc8422890727744eb959d0cbe275494a89ca884752b431f41cd888a567455f8423146a2a3c0e689fd04de2b5cace8abf00e6010c022865f14fa16942618597227d1116571884115ad10ae380854b0495108e950898f08132b7c4248a7286fb4bdc2fe4371909228da1b4ca432b3a29321a4c08301d2001cb3f41bd81b61e8423b835106961d6415081bc86131f7c94c424b95ae1c0c5644247a72210d4b23423f87264bea110c4c3237d085e22881d4839b114c0e641d58726589a0e6c2d70ef6544a0e1c4a900d654bc49185c527f613920d0c1032885062616086f70e4904fea2c93e72a3d047e08e8be908b62f5208ec46908c62f3a065c1e902de53c2051d2110bae1f4a02bc7692931004600a801100ae076c6fe408f8ad2324a02bc01103be00440e780a3002200fc00a805f01ce000c25c87cd0f9e1b14365812d00ae023c6ec8db9022a03b471a830906ea322c718939f1c66078c71f83af026a4f9ca9b40a38022028c065811d03b6005402f80031c9a37646dc8e0f0b8e045407796cd026e392c4428ea100f22244a8b8e44823b1b2c36283090f9a000c25c85e7002a1f3c0e181cd1c9a37647188e3f0792171c1d78c3f06ea4e7a065c6cb00221b14184801500be01843e687cf00ae04b40e188c881471f3400880150f9e023c71a80ed1b72015c0e7812c811f076c0084057807e1b2c36483708023005402f800309721f343a9874100ae03cc04780cb1d4201e40088e851c6a37fc74785f3247e075c0ee8de10afe0c7c08a942301462eca008d491011e015c074801501ce000c00882151b7236d46e891e303ce04740eb8db2823b171c1f84011a922032c1ba808f1d4201e400a805f00c601840738003023a047c7268e332d82391425485f309d250cc49080112a7d047e1ba87cf0e8206348f187fb24a60fa4b1f847b19f50476a48805701d2005407387cf1bfa04746da408f811e032e02b80f501e63a240748dcf042a005472580e70f9e032c08ed6b907d1032e02b80f501e65244744408f81ce168c00180cb00ae03cc0748dbf02923a142548dff011e063c03187cd0aa615bc30e8e910c6617dc2e284e51236221c1c785e11bc1032e047805701d2039c36386c906ea032c02a8079299e13e40a48dd31baa52440c780e700061d2436282c924e2096402196391b761b4455286692c0a11b2065c18f023a5244164825903ce032c0298215191647f46da80431b6636ec97b83af03ba371a065c375019637546e686ed1b7904761ba811d023e524208ec0030d8a1b1c10a8c8b1baa010c08e411f831e096416487490ea21d4c2d183852a1650ba08ecab50da236ea065c18f2a320962047c05701e603a400a80e7000612e436286c71b7238d4027814906ea0854b60949124e2010c9cf8ab480af023c6d380151b26047402b94cf0446362c0778da91d4201e202bc11d03ce023c6d380551b1e00546c980e700061b1c36586c900f217a402b8d8d09f2261c2a98899112e22fc43f813f1b1603b46cd83751b62047c9538217130a) (ReplayFast.packedGroup 6 0x2fec580923b09ea059c14f80d781ae283c30e41bd8f3257bc2a591b30542491c2788b4f08ee06f406d94510aea161416b829c81ab199c33586691a522cf45448bf308ee059c8d982a10f3608342798a2b01aa26ba51dcc071aae2b2c5af82431a610c8e02595dd064528b6403967293e74814acb471394762b1c3898657154d1c4e51d8ac714821c4c5168a3b158e00dc01e851713e614ec493893b149229343f18a42949b28ec56395e31485292651d8ac70b56290e32e8a8a93e728ec563875d0ee254ac4f9471394762b1c22887129483197c53b4a3fa8f646fa389ca3b158e197c53b80370076476c32e8ab30e262a2a51ec3b5256a0bea51dc841158522f6a7383af117a222c00442bf8fd6138c3c686790a3616b4907855c802f005c15f41a3802e068a51bc01724e506ae00b81aa946b005caf34a33802e5aa24a3c017128d090e00b8242945f005cb274a2b802e4f72297c0170a5d28a600b9202835f005c0d74a27802e57da512c0171d01288e00b94368733005c1cc4a1f802e49c20d6c0170359287600b9162836b005c0da4a17802e5302509c01726e5284600b93a085b7005c16d4a0f802e4b8a506c01725cd282e00b92e8940f005c9704983802e260a1d1c0170745280e00b923c9403005c917482b802e20aa4fec0172459267e00b899e93f3005c8f849f7802e47aa019c017006501fe00b807e93c30bc44f049f580de09624f8c2a9056a451a4f7c2f305de3bd24f6c2f305de3cf20e1c5010385253e00b95e7129d0e0e0d3847507050a8e3cf8797054527ae00b926484fb1514ab1827d09b5271602689c481970464065403f871600fa0adc2ab02b5109e21b842693d3119495148a388ca228a176c73305d911ae3ed969082c71a640b1411d88d60472123c2d3048d21d621a8ad48edf162c43a43ef8ede0fba4f2c0ff2d71278e3658c5c93c30a9cb4d45cf8fbe173a2bac7a10ae925ce3c6897293bb1da4b3b47138ed21c4a4e6c4351399276e3b4959e801305b400446ed82061bb24ebc5011ce1036629580d886470a9c19149d58d1a4efa4e9c0e92cfd19be346866e93a31dccae847e78fce5912398c7db0e61273e1c5965c939b1f84a7749cb8e8a58c23d1c765290504d640387a2813b1d4404e40738ec65762007c017059649fa004c1150269001629a800910e2029c002800f00e5271e37b92ea938b03e46f746738ce62cb433a8cb88ce719dc3398b1a93730ff461343e187d20f840939564889326e422481cb0295270e1698b9b1062473467a483395a620cc56e49c190822b924dfc06d003e114c05c49bd8e7e1d142c149bb907229a24cac055009e448c7d48557223925f6127922292f746e4a3e9238923f4bb49428996862b0c0c18a857c827f096c09f457d8afa15dc3ad48df91be189c3108b4c91bf2cfc3128b429193060ca9e93f8916f0e4ca47483f85e6061a3eac017249d1ed601b8da48eb307a40a8473d895214042644719858a0f04a4a9434862f087c18b46ed8ad6037a36ac4e30bf51b4e03d872887c70f9c98583e2853b005c8d7916282c7005c3d084f50dfe50bc06b829d247a4b8c0b1861c8ca303c4ad345d1807200dc78145cb85560fdcad681548a631d94168835d05f112966a0838b094a120c66344a5886a3504137876b0e02331c25288e711a655546a444a5998e0e2c6a087e125560ec495c8d4a89071f8421a82d3048e4aa4242964287030b4c218960e81671df416e80b306390dc600b87d11ae65224019436982e6054206cc2e301b2027a174c5d10f6a172a125c77b06320c7c1308286842f005c03f927105961ff20eac017021e458c93887fc829b005c028929080ef1f6c97c957e80eb4d6494295b680e700f429a85092641011639f874f0641010e7cc832d21d100fe3ee84372ca1005e01f8a651082005a020c841107a1bea00bc01714de00fe421801710962b3a01ac3ad21c1007622b926a803751b413796c8802f005c10b801b143d005e039801710321de42d2804100ee1dec1c0801b2b3a010c5038a5f14ca27a4529826f06ba1d6200dc04100e601dc1c280170082010c00d8a13006a153c0ea801c806b56744258ab8803b212c517401b802e00fc0218319109627d200bc451002e11341b88657002e205cace824b089a01cc01f8045003a11eca2e88272c2a168c241944f06d2006c42482e88037006c532401d8cbe113400b824b085a00743ce954d2426209c1b4866308ae053200ec0412b3a007403a84a5006a22dc37644a58cce19ac4e64483808201cc01f804300ee1d3c32842e9957a28cc42e89f6806b010401a82e886e30dc4524414d829a28cc4ed8a9b155a0e2c204c1990b5a108a0a6c075029a2124529414d85aa145c2419663081223fc3da814c89071f0c1c591c10332270a204d663120249f43df85170812497c4e84369ab3a01045088a171402280c5068a0f14161af43ea838b08110ba64248a06806b00d44ea8a5f150248d455140358dda01d401a884914ad01d64248a5c806b00d42c888a3049e26ea00ed59d008200d450b89bd157a292454289db0b222ab200dc84514d5006688284a322a9005e226824b2b3a01d403b801708f649acb0a8725107e1fea00bc041002e006c1b4845305d2092c93593350f2e1b1c4058019002e007440b865f0cae19743ad85310ae6)) (q (ReplayFast.packedGroup 6 0x5cc3fe801316d6202c40c91db0e7e1d0441288270a32357c03d865d289a56c41ec91fe82e7004c40581dd10321cfc3a08825104e14646af865d1925004e00980bb83ba476c32e84da80272a240e381db1aa21fec3ff8b5f05d60f3c07780bb0b16202c0eb865d03ba355432b881923b601b412b8d2f0e821d143a3875d2b6a232404f8d71131e190417e959b079a12cc306824b09ee170c2a98d7300261ebc4a38aa10d6205cc7a88535231505ce24c84351371004e0098d8b06a605cc0b690189b1742ec17b8f249ae71ac483f8f1f05e6423a6b8c73f137a1a7c9bc8a0f0c3134be9358d2f2b69357e8f18259031e1ffa5afc3cf0cae077440c873f0ef620946af8b5f1779357e42585971719355e652858d196534c615482b520d90f3e69783ce9923324405243cf879e2a266988824879f0f3c0e38a8916d6063c40581dd10321cfc3a087450e8e146412c806d020a03fc32e809f2b6247fc30084b71455293680f90232016293480b4b6b8cba0774ad888190c0e59aa1e7c1db079e2dac697c1dd23b52dae3fd87ff16d64cd498b4b6b8ff607740c48b6a9a53517428c869b0f2e13f25b5c24b038e1fec3ff818d059a27dc0868e3901fe039c6a8880b10321cfc3a39317104e14641a786e507aa19049b783cd03ae195c306869f0aa627845b5902d1ebe3fd40b9835296d70c640b68b6b218e0d4c7dc4b6b954a31dc5b5912d075e45225b5c16d1a520d4c19490d116d610bc5b64d299f6222f47e34c7796fa212c5c149e1a0fa41a47f58f1d211a41c41d789e084971fec3ff82cd1aa219040ee824b28f10f3e1e781dd1032476c3bd91f91a510f3e3fd87ff101634a46ab8e3907a60f3c93588271a5e31dcada4d578ffe35560ee91e310321cfc28c4d518ffe1fec166810b2d7635163bd83869a831464698c73f2d7534be3e992c7266d34a63ff87fb059a077440c91db0e7e51321f8c1fd07e1146628c88249a4712dc1cc4c93a3b20f348ff4c8b90fa568a267c4cf00651bbe3c686ee98ef1cfc3714c5d8f3e209a62bc4b7006530fe4258d20980f16b4986926c980306644a991d326a246da5b7c36b16dd2fee36394048fab063408687d497e71b143bb875a884b4e1c90a8424946f013c51b4bef89522424488941f09cd0d463a887490b050586013816101b9026e04a809b06a104e60bb83ad02712f562998e1e92db097c19e80530db647e417f8a0112d92f0e08a95749767515ca464b9788b6497c0cc933896bf198c32e865f03ba2ed45d591db09e229aa2fec1eb0bf9098e36286e32af200b413193bc96ab3e1485481f120792d3e13792db254a4d1a5a6c6bf0fd618842d48b4989c6264c4a1921c968f42dc35b90da967f1aac35790b2967b3e94875832921ed2ce683e909b212e3fac07b804d0a023512586d19d227a1b448c94b01a1b21adc85a4ae3820201fa56fcadf1e1e03cc80b4adf81ea03ec7844add9f2a41341a990a695af18bcad04ad58db651e2567c26f098644fa3ccc79915152b2e33581992c164e3a564c053058201fa563c60507c92a865508c8095872094331929495831f7c8e795aa957f098c144401b871610d400d4a3facda130c51f4aa593da2a9255ec7890f0e1e0c5f74ab98fbe1f8c62b4ab78d6e1ad48d54969914225a48df4ab585ee2ace3688a6a95634ecc556c5970b2631da553caa70f5e1eac86e4aa7a18e1ea48654aa5a2760bc47a749ef93de3ebc1788efa95471eac8bc4aa1991a321c9bd8b89182a31e41378a5c894b311c5db84a519052a6e548918f0d5e4422548c6ab0d6e4432547c76b26052a2e38e96709513177c26d4a87a09207c47c84a8580fa18ca540c6d10a1a1c6a0adc25b02b529f61a292df0eb529de1cb828494e716b43224a6b94d62f0a537c3fd0ff929ae4258b96881f0e2c217840e89070e2c2414a659e2e07c477b4a5f978e165c5d74a5d8b56145c2619347285229744b586a5125614da52ec4c3251e4d1a26bd26b09ad295e16382cd078d294e28584c894a3294432e8ee294a319749cc473b87161cea06dc2a101b52936177849107522df2524c2f12a21290e25884d8948303c40654a3b8a8a13524e1c03701e621924d7c6bf09c646f24a3c94706d60d745eb4947994a0d6c5f648958d8a1f4a3e1c29d0cd24cc2395c29d0cd2588a278c97b273a4c721aac3930785030e01c817501ee215a006c2a9112a21f4061800b001a39ba171c18b0bc618ca16fc22524d1036e3cc86ff09e2036c23b835505c60b7c515803302c2575a33fc71d0ff90a769cc829d0c87197441b857590723302279cc1517124e4464644118f86104214ec29d107215d441b84f318dd15d641c883711fe4e642ba838b2ca915d621689c3081d13d6226866089e711349cc4413906e31ba14ed39923b620dc41c866910321de467193a319490836209864281ab198c06a93350cc60354333866b24260a6459c40d58cd2035467880d50cd2212c6be40d78576579206ac0d50cd2199c65c884b1a6d035606a86690cca198c236832501ae06f6669884b1ab9035e3cc95ef247613d49c9829f0582035c0de87c9141e14ac99e8589020601fc04c85a5258a1dd439541bda72648ec160829f09ea1e64af789470c2a19fc0b28185140628dc2c440d782ce035a06ac6670cd619a43328663147603543cc95ef037a) (q (ReplayFast.packedGroup 6 0xa6418b83e884cf16cc2d885b705ca1e5c99a926b04f214644a3869f13ca280c04f82dd1205024600c809126260182048cadf14a2018432e80190122113c1df81e303a2240c99a82e50b6616c43e88267129a20ac06c869e812329443cb87d1028a0f244a380910db25a12048c7cd0f920244b1a43f380fe0dbe4258d8e80c301842e988ee80c3368c0ee8da3089e19744818da3003223bc32e8357028a0e942e283f315be1fb431792d11b6e36b43e783bb15ae294496c86530cb6177c0f181d10d3e03641b780d315921ebc4f88061009e54ec2bc8d2286df16942b4856500da348a030c06106d60dbc24f8d8680c31ebc67c80611b720fe489c8f4b05e2361a6dcd0011fd607c47af4ba38b2e164c5d140d381a604426dbc80d1b552b7e1c980190cba051456f43f38cba0fca6d6ca572a7222543924adf94ae1ca48f3883a87e725346d5406186ae018456f83f907e536968bf8f4b05e6361e80f8f4b1f8236b48434d19893243fa67cc84116551e6e3cd95ee97b3211467c48ef8ffe197447787d12702113c68c8a50928f0b9413c882a920721045bb48ef828a00649b0940107260f1a1fcc1772b160fe2464cf591fde07c47f0483fa08e061c78e436188564174823817516710d261a48b8d0b1e2e3a1a4c35d128e163c5ec413b8e520b9403f401986ae05142e280190692232455383610f560e946ce8d9101e6045c09d888b10e6543c41f82f11b6e0efc3d7919086c3076c1b048c9838e0d861a4801906ae05141d2912506c22a9c4648db903c923261a48361003205143d58d9103c644941ab8aa7074a503c44388ad298603dc4778d8703ce07bc3d780f7074a3b9c6d288c923590d861a481450b8a073c3d583a51b3a07446c8912502ea04f4446890311de1ebc1b091909b7f3e3c6dec1f1208d36ee78e90691492411a6dcc3bf0f5636746c8940f111621cc5248db78f5e45026d2c17521ba464484f8117092e3692636c22f18d936d617880ac9b1f210453843498692114422793991dc63466420898f16ed2ace0238f7493870bc4559486581da03cc7794007800e568a0a9c11502a520b6a1380e08693196c8ad8348888729ac1b5835d17c10d2632d859d0cba00640a283a50b8a53140f288650bbe16940738103069220b44e184431b69270e6de8db686930e942b495711b720d24221c7ab02ea04f444388ad111a240c4778255088607c47e583611dfd110e8498f2106c32104179844286931eac4778fed204a3d84788902b205201240b781f1006e0bcc1a4850106c24942432d4c50cb605141d285c51a3236ec2d280e70206270c2e88db710ca363a4e1cdbd0f5605d409e8887115a03dc47789c304a936f63d586af206936ee68c865b0b3a197400c882d905a36ae9cc8ee29a330514a62865b0b3a00641d285c50ade34646d58db99b6e36d63d59063221e3eac79d80ed1b6936de3d590049b57171407b8dab02ea04f444387ab115a23bc12a8db703e21ad47ee4db78d6a428a6d5c7ab1b5534660a281e50cb64d3c2ce865d07aa552468c955119f5219615b88651f4e3d94289842a90cb0adc02388650a263ce4885905f1b6b0bcc6d6c0831921363e895912920c63eac2f882090e0d270e6c789c31fb9363e0fc81f12149270e3548fde905b1e741ea882c90cb363c09e888b10ca270c0768ef29b1f05e40b6905e9b1729843858a6c84a7563c1294d71804601fa477c4990946443a1f9c0ed01e63be2119c1030b4900663d583571b32368c119910501ee00642e28145204205d41d2813d110e22b412a83f3211607a40e890ce87e7079c7528ea303a2433c0f791872b0a1ad48c24233893e08cc0b882b51b4636640a283a50b8a0fcc6c5900487e70ad407b80cb1ae207447fb4233893e0ad41d285c51b1e36646d18145074a37dc6fc8fed200a03dc0bd83f3201a07447fb88ef204e08cc45b945702d206146d5c6b5206523be0bd88ef2a850fce0a28d99200a05ec07b8fed1b460ad41d281d11fee0f7c1f9902711df23bc0f695669b4f04242d2423381ee079c1198f61065254b26d2c1e92411368e1c993809b3b1ebc7a94d99872607749c04d8b9b160e3a6c8c7af206113860c080ff09c1363e0bb813d1b172234479884507f135ce2428d7182ee512409e4d5f8c6e18e42f485c5130e49d41c74d55901a202c771880b2731354629985c52b7135063a087510aa134be1de87d2907720dc41d4c93830a27da200c2b108012dae2a3934e96bf17cca8b943109d52d462548b50968f0e6c5064b3f8b561f0a550c0312af12a263d5904a93df1eac7c949b9a08242b40f88f8883ff26e410181ed03fe3d924dcc57f03d607a47b8400d865200322fec5f50bfa07a40f78f7a8b97172c7854345868a4d023bdc2d50419183659f8b468beb18342fe85f48c1b3dfc81b8209216d172e0bd8f011e0e12842e5458b9e5a3c0c78a8f311e5605b415583ad24a90f3e04280831efd0bde7fe8ffb1ff2127c05dc1710b95004e32f80bb0ffe355407f81dd10321dec05d87ff23b61fec16681db1aa2004c5af864105ed02ee6a081c701762dac0c78013101649a46af807b00da041407f865d03ba56c440c91db0e7e1d043a287470ef6209404f860123fe12dc1cc8b5f05ef0a2c4f78fb31dee0bdc7d6424b87b251320b9cd031a0e5804686401383ba) (ReplayFast.packedGroup 6 0x2eb460c8b7f087e30ca5c5cb7b1cbe323c5c5854f18e52eb67318c5108762eb2731c43d08822e3272fcb7b085e10d45cf4e5da262453c1d690109c67165c6194dcfa18e373c7dc4b6986d60d945b44e1d923e307a1f8d017218e3ee41f8907c95ef164c60d47618ec21d7c6734205a1a6466c1028fce95d72bac21b8af69be3174c2ef81db0fa612dc6b9c09f14550afe18d8c57149a0afc5bd917f231235cc8ae4dd5806620ac25b488b911643da6e1d58922f9315e6e18c5720460eb489d4c5b98b6400209fd0a91ff643b4870813f21d100d67fd803521d9370e62b83ab0752402a636d01722a20eb489a4c5ba2020eb48724c518b2e32a2626ce1d20010afe61d8c5b18a20afc6264c57a272407c1d7917e95674f441618307265e1f4a524c039007a00dc7864595ab96500c6ea43a18b2a397a04ac0e70022370c3e99409009e08bc04a949f18da0e84a9d8c5691630134559482d9c66397445688b110de221c4168e631be23c3c524900a9c3f140c2849094938b2dcc72e8255116239b44e282b5055e419a4e2cb731cba27142cb90451fd2387c78d4e6d96e60954456888700920e3cb328e63856a0abc80444cd899a3f8c0b88ffc9cc339840f681e920ed398686181f3207930be2c98c2e8e1b1c34a838ce49b8f46bc31b4dad8d361a340df488ba2ba44d46d6915090e70e3c97290688b2b03dc6e340058b2a3ffc7f18f031ffa14240024595899a04dc44588731cc214242ca80ad1e69398621594390096413a72fcdc701f603cc79b4e5d807200ec01b8f049cb700acade434986ca0d2257ccaf906ba2bb2729ce5303d207bc8524e53a09607d486f4e51a166448c100905c9c8b4e7cb578a6a9b37000c18c8d9b1cfe3a5455a8e529c833f0c8464e398b26165c64c49b9aa2a1a7477441ff937207fa691cd231f4922f645e90f721ca0bbc8844e3382de05ec84349fd825a27f2386c70d29e92e16615836b170920b6049838f208d03f607e808d105a4f526d1cda303d207bc84e4e2ba946529c9054e239f1607c48214e1da1d64404859813f21c9125e0fc8f628927124c8bf849722a1124687b9101092244226d1d0db03ea411a2bfc0491b45081e456825483ff15fc0ff8f7f040e40da709cb7b182e30aa19bc33706fd384681e81ef2101383e0f481f303ea4352705d03d20e63f94832813f20d52dce0ba8b729bfb0abc15a90e2917b4174800910921ca22f48754dfb810607c490396c7115a0d74a654df59bea45bc28091749beb1434283916a9be7039c2d28dc6957f2afc1448dd58d961f4a598c59716610fe615883ad07f1124e249849d22b937461d583f89b6f11e41f34dad89260ea45bd8c2a9b470134025906e9b3322e413a42bd80a60af403f48a991523caa5b2cfc91ed92b8e7fd8ff103d23f9256fd0f7218e07a483e4ad79e5e07a478b4ab7a0f214d483e4a659dee3c5c0fe8f2494a3543c05280831f09253e00c865d0c820182489c6b522ed23263578ab6911b37ec46447cb812a08b40df474383e241f2384c84116c913360bb817502da414a00cc65d003201843fc8a6e8807299479740198cb6006432e85d315ae36ac2d2929d28e1006632e80190e12374200ccd990031100628484c8876f375480b400582e2001200cc0190cba113c0a2814b00c10e5e6fb87a91be504f60278ae28033197409e8709027a100c2ef85d30cb600640a283a5080237241cb8e891d1a45ec8b6958d0fa61b8489a83b7156a4572200c9e5128e078c0e793c1154e294408b839722ba3ee424d81eb2d0d0e5e35b89e4827b100c00c81450e86100c00c85df15be19743e585d3028a0e942e2839702ea04f444688f31b4605d435b8e891d1a454403084a10fda1004b169134872f371c1d285c521ee43cc8768e371e5e142429a8177000a04f46d682b111160e5c8708913210a1b3426647cb83c6368a3a1d0170d6e3fea05cd58f0171100e32e87cb08061c263fc806088071f2c2019679028a1d0c0f2838700da19746db85df0ba6196c3298145129e0dfc6fa83c90e121f4a6fac7cf07721b843bf8df48f97100cb3c81450e8607941bf86530cba4c549c083cb0f961f3c1cb828515ae1b646facdab129a1e7c8b04743a35e177c32e8df5076e0efc6e8941d0ff2505431b86e30e86524a6e8c65d1ba137d62e98ad72b0e37d26fdcdfb03d607a47ab4dfb9fc607f47ad4df5a8e236aa4dcc1ff137207dc0f98f628807197416584029be33fd44e28ff29bdf4bdc81b4dd5a5ee41f25b2c84516c9374e3d490829ba329bc0304dcf83fa41f26e5cfb90f523ef26e4cf490f523d126e3cdc701e203e47a24dc79e5e03d487b45b18b623e640748f2e9b87370c6e48dc6965f165c2c98b2e9b9303d40778ef29b8f3cdc0748fa49b8703c407c80eb1df9363e8a8848722cd100e03084030ff933e64258cf89a474174104912297b307c40fa8fba96e705ec0b78fe695bf197456bc7fd00c129469dc93b51f71279687b87a921f9251e80e87a9202d23be80d8f5d0ab64052369cf9920a2082487d45b181e203ac77b43178a66055a13cc84b18e5099e4c78daa80c321044258bd8803301841fe801884a74c941b5836516e50246084825280332b7c3e687d10f92018432e8019028a2944048818d03ba076c0e383c9131e099c39186d30db209ec8f1923708f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x531431786530bbe174c00c865d0b8a25344dc847b016102f6251849e81630dbc0f2894d1b225174406861f24d602f411d882709fa1cfc3a7874d0e9212dc3e98a2b073a0f4405880af2b1e55e455f82a5057e30bc3d78b8a887f17842e9915b03b618bc3f686530bbe0064002865d0b8a203469495af0d3e58ecad9926919f201ec073835116e61f4c6e487f9087e373c6808da509320ad46e88f5f1fd607f47fa443f8f5e29946e985351bde10fc175831910ee1b34a014def9f6643040fe90749ba73ed486281fd20f134a632e836f101a088c69485190e9e1d343a48df09b93566c3fe4dbf8cba01826cec49b092a43b26c8c1072442361e03882169ae72b241f34d01a11a3f1c0fe90d099230cfc8fd44ff96e60f5427f43b987722252626c107042d14ae4f28aa703d214ac5d1c7af1ba514ae4f28adf0f5614aa370c0e119f10ee6a5386e107720b149974b5586fe11cc22a4b399b921eac6ce4b0d8f56427a57dc98f07c52b8e23d926a800b0014318865d15c52be693591e707b21bfa4a3c9470f563642571c061000b07840024ad7983232846319643171927164258348937f0c0c99749a1831618ca43ac2b524a121ce22889f28f6b1cfcb0847039f42388c0f581e91ee50a0e08389bf042d03860ec828301c1127e4f290f70ff2127c88040e18e0621cc6df4005800a2a148ec967d000a47642d280e10f6a58642a98a8509ae19840ee881708a6078c22183a1138a21d44c78a4106a626841f843539f72405c863907d02ea0d4a520d0f7061e0fc24e2c79d101a263c04c4875800a03843da855323b2169454281dd08861adc0f182831d120e844f287f9099a263c57d83651ae63e623dac00523b22a14b3e800501c2077434f859d23b2195c43a87b5138914ae2958aa6938b2a1426b880d2b0a0a8e15189a119f121d60708b2f000a07742ce8a8509ae47645b982830f6b263c071457f8afe0e840f48ad71c3e41ac8398ab705561ed226bc6c70d8a1c943b74443aa820614ac84349960a2c8c576801b16250a8e56f8cf885071ebc0ec42359f721eac7ec40e1800a253454291d9070a271400291d9150a51742ce8695129a198c57189b9047208d40708827005600a439f84d50546198427a845108a6560414184d707d657244f28aa7069221d4129914b08862c34193848b17b64a545eb48759b92459c83e848f14810d265f58aad185e34041a4887517452b8e4e2800508f608ec528c1850c65271600295b0905b263c1bf43f9899a0e8441687af13e227147fa90cd07f242f24e2c1e9167120b612a89c51059268638188730f5e36fa439c1eb03d21ebc7bb47038f5e0c3a2bcc7031bdd07665aa81d903d607a47b541d99f3207f48284005803200140ec40cd819a1f4a2bbc101042d15ce7488f368a4f212c57643f190962be2187d05d1f4a07f485940cd88321152002c0cd101a15ccb0c879d2c760014187925d0ba6177c29383512d9e013c0808a1e800b15cc00c81e307e215bc18a80048a5707a484f4403894242fa18ac7410ea61dbca71831c800b033422585732c3258ec1f885770bbe174c2bc84b703c607742b783a1009e115c22982eb0c5e17142168663101a2dcc3e983152b360e241ec8a2b01020344ac782a5000a313467c8adf0946210413c8cd108123372002c7af19f22b8c705800519223c92002c57f099a045c002943903d2387a1f8c57300320fc41a889a10b490fc606685732c3258ec0f185df0ba607743ce845305d618bc2e287ed101a2dcc3e9959b07b21ff4201852b099a0e8408883f11b0e27c41b78cf9093e01fc44683f7058e511c4394403899a4ed467c8403111915ce06686530d3d032e0088e071c96032c713452b8b4a15942b4807b06064d2ca26452786020c1c3ad934b0a4e14ac2b987d32b360f6451587fd00e25132201c7af08062d54528933b27e53a262cb8b189ae741441a990a8942f07fc67c43b798da0eda066c0cd0032076632e82fd08a90336066847b104e1d3c39f862f03b24d8c03f821707fe1ff416396ac84af210462841d988a618bc0ec836f142d0336a2e8257016a174c2ef847b00da2034413926b0e9e1d343a484fd096e1f4c6b980cd145535ce9b18d728edf530c3b787ab1d11285e03f8217142e0c7416387fc93cb44944f24afb8b2e2bea74fc5d30bbe35043e943bb87764cba74ec09d0b0526064c08c2a9d2b529404e85849d233134747c2f121c909ee86b81f5208900360b8800c845308a4aab41b7970a4a7c1c9827b036d2e1694f83932c9115362ac854c911711544458c5710822e12731c1df1a81363e8898e631b1d3a36292809e97172e2c72e4dd595920d1c0884a77a5ba193a381c70321550f2e1e583c4899f28042678dd4879729dc1e549fd8f9e1f344fe4201a0c644ac10090b89d0b39741d783ab225d3a0e03786329d03192434a95af03c939de10f92689163012445841b7a5b206da2c5c25f054504fe09f80f30b1539ce7798f2306a63c52708ce1103ea07a48644e71861e4aba5b9c18516e504f6165813c965321145944351a99e0d42249c32706563e5a248c49309210a1e014828686431d043a983209cdf1d043a9831e96e72034ad04169ac0e05a2266cb73099939b66dd905c86070c0c9a64e63893a122c8c04c8f84c20a22619d5912b1e06fa5d6c597087f) (ReplayFast.packedGroup 6 0x10840d58b6b0eb5025600286490cba03340d28005008a06240e28823012a2034117865b0b4a1dfc94e9160845f00140c480cd038a20341ff41a5800a192402280950312001406681c50686263c390957d101a1b1441187f90b8a1fb41ff916100321b6422a884b120605c41918b7b1cbe30aa0c4c095008a06241f9865b0ffa5af440685a500f6006432e85d30bbe263c1e68dc9112a16544818d9a83130b7c066c045000a203434e82310b3a168c935882700da4fc43a49409019a0e740d284ce819b1d242e987d2812b02543fc8045019a062492e810f059613fc1c24189800a19240028045012a0334406869f2c761e741f983191cde0b1c238940922c206fc00c8777050d033634e865b0b3902563fe862f008a0014ab88095019a043ca0c82c9070a563cac8869108e606fa066c005019a074473740cd800a0114ab88095038a20342e98dc8812b1ff434e82310b3a5064a10882709a61df43a7831d0b1652f41f44045808a073c0024045800a19240228005101a025431994b128122a1406687f90fda065434f963b0f3a115c11781d10cbe11c421391610f9606fc3a3875d0efa26f401491af07960624142834f109608d4481817107722e2c4c0423596da2e7c5c3803f16f908be066963b08ae1a7c0228005101a025431994b1281256c48ec8a850ff21c04ab881d10cc2552c40c93a51a8a52bc3ae83cb0dca0a2c23887cb137a0624117841d092222f44f08aa5069207c47dc422f883a315c63b40958cb620340028045045e0f8c1ff80191046115c2e280cd0ff21c04ab8864903a2174c2ef8095084e08d438887cb2812000ca5a831509ae538c6f28ad7083629341528c231d5213042154235901a001402280cd045e208c1ff8649084e174c34f865d03a200643fc8351046a1f4c38f94031096095c62b88411855109e362871d28121f2c11a441d9096106e2cb8ad687ff107c2e987d3298e06aa1f1c1c700090ee65c58e13064740448a78e5d22620ac49728177290908d634f8e5b22c213ec4de422f808a1fe4002957124d65a9457d40cd808a001411888270ff255c4935894d019a513c2ef8234819b0014118926b0d2a01140668a852a961c92066c045000a08c4935894d0ff255c40668005008a08c4317822f04321fe4ab881111ae508d654283e2819b0b2c1f1409d9082277a022c005039e011406680052ae2203419181c510460ee47418a8523b2192434f809d0cbe11cc0d5922b087e4c6c4f283ff046a33e4481874287ff279467c87af1b961ea40f89082877300140228323038a203474f87cf0fa219241dc432387fe476420d8e8108360ffc8ec8a850646208c0228005101a1a7c33088190ffa02743a2819108e627dc98d8582883700143248323000a10741ff91d9150a208c022880d0d3e02763fe809d032227dc2c187110f961dbca0443ff800a19241918045000a1a7c2e983b906a21c443b743b9901a50243e9841f07710fce0e8800487731ff4411869f0f96027472d858307a604aa191c04505bf07140024045800a073c02280052ae208c49358827289e177c3198a8513b9011600281cf000a08c4413873f0d2a0114330827f83a22062022c005045e033411888270e922534406862f0ffa174c2ef83b90fa652f40e8865d008a0dfc08883ff07e503360028219038a0334ad841c58c9258ea066c005043207140c782df0ede208c40687fd2b6637242da864d22b20f4c0958e9d0d3d00d601a87af18b5001600280cd0a920c8c31891d9019a168ca2e96192c7618cc0c595b103ca2034741856f2ada21dc002851f0f3a151c3ad841b059e197c0c88a850cc659f44c781e508ae5864a2e8cf91096109c2278b8514de0e4c38e827f07c9109e21681d902e21e9c2138199236e23fc8f08859270e3312213cc21084e33724dcc03515e1148e5888ae908722c0a066c98f019913fe40696cf070e5154291869e819b2bbc19191d92b5e2a140028385019a572427f852b01bb197c67c40cd86464764542838515de56bc002865f019a26e462640cd800a195400283230c62197c54291d9070a135c57795af101a1a7cb1d879d15e6037404c802b004e1df43ba85c32b2626840f28b8501992bce28f91d9150a0e14ad7858319261b82577c32308f62bba578d05125ee3fea577ca8524d618cc0c289dd83222bea103c65110de212c10343a99d0a403c1d4900690ef1f3c3e68a0a90cb5b34b55444381ee219221fc79d08e648ac1bf43b78efa0c7a191c65b000905c64208c72829f096c19140b182e20fdc47588912a3a053c08c8ff4800b02c40028630861f0c3c1db81eb1b790ede7c781e91eed00160588a8523b259f400242bf9f5642e40fe9062800b02c48ec85a5087e56bc54280050cc634048ed865710324e94221869f0e7e1d1c43b87010ff218cc0c581e5079602849e0828b057e26f45778189069e0fc41db8e891662153c5848b0713ba2c2a43bc819274a2a148ec85a509ae56bc40687fd032227dc4de93c110ee0792577ca6b15e62bbc94a8af09a0302c44d08005016210fc330869123b21694ad78a851d024f54626c4430dc1299693c863290ef29bc4f9443f81621a5400286610f6a2062058cdbf0bc2001421f81e5298a18bc329865d01621a7c1b78cf9189a0afc4c79514857f0d445b980e081631784002843f03ca)) (q (ReplayFast.packedGroup 6 0x384222fc0952b2a3df2103c1e1031253142f4820701ce03c407b827f0b4616943268f250aa615ac2a181191e862d447a0420783c20624a6285e90b0a081c299823c840f117c103816f0c96146645588ad112221bc9f78150847b16942ce81030d3208f20c4c9470312078c1d04189831217a428c8987112222ac0b7864a8b0b17a42c2845e840f0334384820688bf19340b7845f0da63c9222fc45f0f563ca222fc16f0232117c44888ab2585193678b87ab1e4116162f4872302de16143728ff10c9a261a2c2c16f0bd21d0c2518dfb0e8a16144f747458e8605bc6fd89ef0206169432f83068e8705bc08c845f1126224443788ab2a220dac12a4723819a1c2410385330b3a553438fc84b106e2cb2384c1751fca1eac7f64189974606221b0c9e50bd21464553836103121b960b786d382320544326c8911156192e425825486c32e8c0b7811902a2165c1b0462f9e6e18a64c392772b4d17f645588ad112221bc2da8651208e261c7fa45b59e4e3c742d8c11908bd162e83e8707202d14be0d8852e87c7181430584b707c51616aa6942c8af33cdc74790f68a6308c43d78da28a5738240f48e288a332794553852b03de182418644ffa85a50ac746859c89af2034a3041ed83da466a1f0c7d107c1134e7b78f9c89a3060473b44cf81e636d2260c1950bf9125640395ce89231a04b29445f82de1d62221c2a727c90d4634088a286330d4418c415382da054a21fc2a72795109e29084d085770aec2c541af888e06ba211c66b0c5110862178c08883f20dc236441d908220dc5e4441b9c6e37040fc8e9288330f44b3d43ff8d1a36aa1f9c47f01b228ca1f8cd8f160a2c645768b23159e2c7208fc609104a36aa08ec11f023a119422f8c7487c701443028a32879b55346d543cb8e961d542c443b9847a1a6c6d543a98c5622d21cec6990b02182c11e43798a3236aa1b0d2770ca10d4e41b8e7a84834cdcadc861c847708ec3048240869f58546d543498c5601821a1c71d2ba613e2191c581255a0c663a887490b090c5607a8e02862320dc4e0430da42e2a8c8d64307908220dc5b342df9bfa438415890ec859715e47f742a39ff6045c854428b86ca0dac5b8428786f60de403f428581d603c477d4257807223da11ac75f0eca29aa117c2690a6108b6081931a836f2dec9e24019803232da07ed4a10e45001600285e1134101164259250803331fc2178c3a800b00640c28005101a20a4412945f0e92515a00cc0052426006407e81cf045a08bc0029335036e50ac11a82572436011212bc235003208bc07e8dc70e120c441868818846b001400c92d901fa1eec6c840fd80320014909942b000a484c00c80fd045a08d40e780e0846b001400c88250e7e08bc0f1881919f108b61178019020a56ba114cd190469085ea2a8454840344ac7d5855b223d06de64892bb23f5069653e8098812b394c10040198032025431840cd951240f204ac65d00c2006604a814b000a20a44128749019a0062092c5ab0845033640681850199006604a83fd012a00642278005266a2a140db40cda8ae517a04ac095000a08a204ac00524260064ad892d91052049404a81e5045a4c0204ac005104a025400c921304ae150c00288250e9e1cfc092831f012a197c909801904ae56c496c80cd0c66064442581a515aa1ff20d2c88b15ee240c0d240cd812a0014412874f0e7e049418f865f105200649098257019a56c496c847519f2240c10b4125800a484c4128019012a095c09291d924264b6414c80e284af1d3439f82570aa1049600292130032095c0924217842e1b4a092c0051052006406695b1024a0744070427f888616c212bd1d90b4504960028829003203340e88256819b20340c2945f005e049c09280cc84af001404a80192b6208f406e4095800a0254114d2d9003208a203bc51700ed08a63dd8632842f2f649189080812b001410b88250e7e09fc0028217012a484c00c82290ff22034412873f0e9e1d240e8831f150a167433081b30c961f4c997888b175a2a4211acd9d21fd08a600c8a64842f006400292d91d06476411487bb042d08a604a80052426167400c91d9266a13f496c8633030a0a6407180e1165e03841d081e50546114c52083f122f245c41a9855b1f71025600c95b0808b17d418787a91ca500fe3d78ffa80530444ada80e5005255e200cc65b0032095c0028825046a20a4114822f0cba4b6490993010e9220342ce933508ae07442e985df0ca61f4c20f83cd0ffa1c0467c8f9b007e348c6dc8e41012a0eac60c8c2518363874610403f9f3616745568c2f17d61e9401f8c51008a12545b28f3284af071c11ac019101a001441287490ba61f4c2ef92130b8a4cd427e822f16e6197414281e510521064412873f24264cd422a83cd07b21ff412b859d074233e411a8da30462400488a89f106c10a1600288250e9208bc3a7873f266a20a440681dd0ba61f4c2ef862f2b5e49a403d831f1b924cbc371872484af0c1c371926e846b2cbc3d782319c224cfa117c00505310716239837e808b34146858d0f12e6345a002c005039601120d2c3a91cb90626586907c808b0114318865d008a0182066c89509b10256250849b1f7d011602294c5131e011404a91d90b461e74348945d0b4a147c3198e83000a2034066948116d64582066c827101a) (ReplayFast.packedGroup 6 0x25e2b3809707c502660008009284255342a982a50a8653140f08a490cbe07442a385330ff218b4266809904fe0c1c38181c30176181c0638fa320b607f485840c7818e3e340f89044818f07ac0f48f74817713042fa8a8703ea125a04cd42100f601c4aca85710ad618743e487d10ace026452b8a0d042d02ce01580e480bb1fb401a80b320a20a8c02e90ec81671fb43d780bd20ba440405d90ea80130254000862d03c6197c0048725018e0144304807f02224dc46aa860b0c0a4e543e98bfb23661154a0180b301c9031e04a800100121c9432f81d1018e02a430086071b5602b60568724818f0c1c99a87970c02181c57c40ad8f2e2be2004c65f013a197c0e886e100020b04163865f03a2078c0f085330ff233e40568035018e1ebc01f90511e5e42a418a8008818f15cc56f40ad8cbe33e40e880c703a2000432f807b19f202a430381e1058e0b0432a81e3012a1fe431587ed085a47fc1c48dab2a9a037c071802b012e11cc3cf834d09b2115c35b80a90cc62b7c25183f902e221040ab40a98a6207ea04ac65f012a02760228daa812b195432f81d103c607843ba80010e4218b404e853d0a8628dc3718a4904fe03740ec81ff0e06033404a80a90be9025630086a31046203404a91e48153128c44687f9099a1b3429987ed0bd213047cd82b5019e36ac40680a905d60fdc47588ed112221bc0a980ad1e25033e458827b0a0212a46b340cdaa9a166c188807e813b197c0e881e300021c8431680cd0222038404e807e819b078c1d081e100021fe426686550cbe0744299862b0bd2013c67c80cd019e07ec33186010c0e1a8c8f28427034a0a8c82890a91e5e569cab78870834b0e8436685330ff21ebc79b849f21664404ad381a5056a21c401a90e50af222ec13b41fb84621ebc72840cf819a00043fc877503c2078c32f862d0e42013c03f8cf9099a19540e8862b0a62198c30086070d464794213880d019e398456f834510461d6c292854101ca1b8c6ea81a50afe100a067c6550d46198c027865f03c61dd425181a50dc615040fd80cf0166240a0fdc80d009e03941cc84730f3e58820d2c3890eea10b4a05944f0aa2209c1d1845702e22104662815799ba04960cc8124819b197c1e640c78d6e14aa054c6032c5a0d0a04ad62d137d011630480a880030114063859d2a9a0254000865d1075031e32d80948153135c4144095808a00049a485a52b32553432f883a808b07740228609061a1abc4f2404583c62ce40e881dd07420d82000c1dd0c5a17a404a86050c12182c00089e5008a07844f294c50a66151c29e85430dba47dc06680a91e5e43f487d90f521e63e642ad8bef10e2055a054c45f0f56447c88c8fab0402275c48d890910de21f4054835d018d03364f2942d146e15c42a980cd1c6e43f487a90f30ace12a44eb891b121657cc870962d0606323a066c2a50ba2117c07987ab200a447c88c89d70386246c0bb886f220a133c16290e68003025430586090c0a081c00080458b4a167408183cb27f21ff2000c207298a025430481e10a66151c2a18045019a000420d84190ff900063058df50c5a28dc152942d0aa6182430581a50bd20924126804d1492000442f81c310de029c7a041a583ce3a1c8b981f903f63edc3269164819b292436e860b0c12181431685e901ee1eac0668265034a0afc1b383710ac60aa4157867522864534777962d2415158e1b38501009a03dc431887102ae19d47ef437181ee158a1b3cf5503f23bfa15fd1a503f23f4a0d2d42d146e15c42a982a503860692132c17502f637e420c9020834b040c0f38ed3234a06940fd9194819b079c76e91a903f207ec7ea864d233101162998207298a0254305860903c203341b380451e9203c41b88dc327ae3ef2022c1e1012a18243058207298a14cc06683670a8637d42a3853d0bd2011413f826502ea3c2480988ef1eba2fbc64542658d32192c45588ad123221bc4858157057e3ed2022c60b1bea2924304862d285a28dc1528699008a05d46f182648d331abc7a34045809a03c402243678d5e45ca066c5430a66531430586090c5a17a407b87ab0d320dc4066806702ea3c448148f61206a12a42ad88832b4503363d58a49019a1abc7aa40cd809a1eac25186d30dca14040668f610ab640d2066d3db019a0d9c45646e5a34a156c7e946d38f5603dc369856393ae070c48d836786ce158a1b8c5430a7a151c29994c50c1218b4a168a370aa60a9437281751bf209962b3967b012e515c13283708dcb292436981c3809a070a369c6af23491a6635791a88c9b50b408185710349033607b80cc8b0b22b49ed42bf8952507c2744207812a1824357830c819b0334928418982de192c45585191122261c78440cd86d6472204ac1d103c217a406689e50312081c04a87ab03b256541184095812a565415f420793ca53141038f2f21523fec4c38893112e21bc43f891d0b0a039c13f8df30b46150c2a9856b21e6275c87a4585ab4e14cc2d2859d0206154cab08f98840f081c3d590b8840f117c079820688bf1eac79d42078f563cec80289871126225c437887f2b4e543c299835d0b4a274c0818faa8313418c3d59050819b07840c4820703ce161406681e903ea07c44f7942d020656542b885a51c1e38b42a381a4819b161406681eb0f56117a2c2c1d92b2a))) (q (q (ReplayFast.packedGroup 6 0x2b401f800108a60dfc4c783a8807f00040568453018e202c1bf91af08a2113401f865f050602c405e80990f42553406580cd0c021824303868b156626f42c19161095e1b8c05981ff0e3d03363d080bd0b020c8c74a805509de036451540cb83a20e7205ec04f0aed026600080ad08a6031c04c80b1a35e042c6c391d081330004056845306fe02c405d80988167114c1bf880b016649bc6e440bb8cae263c3514099800202b432f845306fe202c01f92d901521c7c0e880bb28c20814306809904063e92058c001015a114c1bf81d108ee08ea056c3cd069202c41ff80b1015a1d34b098daa816319840f181e103a202f405840c7a35e18e205ec00100c20dbc6d5862d101a4b643cf82870c021824303882716aa0cfc19a8e8d14160e64290854d096d02c60f181d10002077405891fb1b5602f44148609142d02f6058800123f636ac1bf83011d1a2034058800106de33e405e8601104639c42908a32817b518c05d40b181620d3a059c34106721bfa058c47b1b5502b62dc962a812b11949ab403f80024974a0c851f007e202c3bc80950ae239c419b40958002506492e851f007e027440580ad0ada39c4abe8071012902b6000941924ba147c01f809d021e02b404ac659012a18e2056c07100aa47541c2409f866a0d043ad409da39a46ba04ac62d03a9017632c87fd0c7100fe00083cd283100a6b4b86608003000401f876f298a078402e802903a21f343e7812d0cbe025204bc7530b4613fcafe40958ea21d4c2d2823300fb027cafe405d800200fc3b781e100fa07443a9836f1b5627f4aa684fe807f0744000803f29ae1d0436380fd0c5652c494e8ac90d8a1d24850941d00520044a58929d298e01fc1528003007a1b140f081dd0cbe1144a6985a529e6032c70b94b70f5e1664aa28dfe807f074400094d70e821b1c07e862b007e1984b148daa807f0004a6b94c70e821b1c07e862b00fa00fca6b87510e82078402e403f8f9a1f3cafc803f0cc101f60008749023d0176b4b94c70f8e5314aca8876807f1d443e687c70e8218740f081e32d2e052443b402980021d243048825083d00060ee80008013472c4e94001801236fc00080090c7201f43948061116a202c99a879724d647fc30383d9287500260048167005100d6254850109d100a60e8800903ce00043fc862b0bd207840f184cd007e08f4014805d012a43dc8288f2f1ff614d438390f3278e00d204ac1e70ff21fb43d780bd20ba440415a80b080bb17a43fc84cd00520e84315864b115622b4448888700ba025c81e8fe520e60254a8f93c720c9025e4c3815102323fc204acab71e2d01761d087f9099a192c456886f115622442f487af0b6a02547048dbb107e0b1c17583bb23fe017204ac9870e863fd202ec7af0d5e427201fc7f903c213340f181e70c5a1fb42f485330cbe00a42a183b9099a00a4a168103146e15ac2a98ac9054a0b1c01f82cb137201741b6813e80bb2924266805d05ee261c3838893060a22a202ed05b0386416201fc03f01e203dc2e58f251e823d0c78b811716a100fe524864b115a21bc02e803f20f2070c83d405d915622444c385190b9500fe01f8f1903863c6a01fc651099e40e2014c3a10052192c456886f0bfa1ebc0c4903d0ca23c5a014c3a100524174859862f200100a63d7803f20a242a43148f2e801307440008029008a182c304860500a200243fc862b00ba198427a880b08a6515ca3093f713c602542d281030696025c38f40958e3e025c04a809d0153212c71c409d9b1e183404c8673224502660f781ec812f04741a99169218607bc87840959406571202ec0510a5e4bea014c00900021fe431587ed03c2078c26680290b4a167403d806d01ce040c2a9954d238e198427a880b08a21c7c0ff81d9111a02ec23f86070aca15b48ff832501b20f6451588b1137e129c02e82df1ce60f3c04a884b11b502561788adc80bb128c02e8097012a3c4a04bc1f11f063e1c0ad8f80812b00e481f903b207234c4906825b22ad017601c81eb03d2045c7788f691ece02140a7402983c60024000862d0c56017401480e10152013c300860700fe025440588170cae113422991ff0776025c35180ad0dc613544c780b2812f15f406980d123e9025601480a9001218ac04b402980ba078c1d080010ff2078426680090c5a18ac2f480951016205c22984510a4e1c7caa68b2f005247fc1dd85790c9622ac456889110de16d404c8c6d0b15026673682f1130e402a014d54d266a090496c87252af200a46b8405d83c6002400087f90c5601c403d82a50e420b1c16084db00ba038405486010c0e54ec25b80971016195c226809901c636dc351409981521804aa683f307cd025e1ff866080bb078431585e900ba0254226845308a208d44e28457091e3a241f840958cc258a418340098cbe0274004862d012e28dc04a80010e4a195432f81d1019a031c0ff80bb0c02181c351809923cd031e3928307101a4cd493587970c0e092c8ff40998f2e092a04bc0090a860004a6281e11492197c0e8853d0a8e14cc3fc862d054a0b1ca1085532a9a0264304860b012e1d5c18e8cf9018e38dc6ed8e471b2a390c71d80f302ee070a063ca49018e05d40bd8de6818f031c0f78e151c42389407b81c2818f36bc7498e6505e2107204bc60b0c120f8c04b9309013d) (ReplayFast.packedGroup 6 0x322219cc2b5055e44da19bc00100090cd687c86b121ed0c8e00d87fe862b360c18543118a8a56e2185c6f72d310c1e30b87d114250c1630d805514210c06081857a85ef0bc413942df86b62ef2165c71d0db90afe16c8a0e85672da4af442a3985e30e2150cd0d0b1a34aa14dc5eb0bdd0a1e4248d6c8507212c63040ed8fa2169c27187eb128a489c076427f8b3a463a13dc51b24da301c4ac86b128e909de1298cd884cb20c441b8c5e84c716b42d58cba84b70d745ed424d86b62ee2125cbfd108e2ffa120c25317f908f635f878f145908ee1ae8bdc846b1af4b4942318f76287206dc79b01b5085e196937e841b0a84a0b40ed8bfe4892006c0ed001901e63a480790b11081e56487fc8053018401442059c72355a101c7cd1d36000a100c003097235020ffd34f28cd07ee3868ce32d3a1bea0f7c06d13e907ae0f586270c42312a0f5cc3d0c4a31120e1ccd118ce10dc60f413f838604fc219843d16050176597805c836b07ac0da41ed9542098a0ecc6b503b107ae46481ea836b232489386ab224104ae4fc812a811b06d42914033811a545414d803283d71ac4353912283b31ac485941c58d6e45da0e1cb05165610dc58941b595d610d42208b16800f020c00341a582de09520cbc6bd10120e2cad491be831320dc6664163972229ac2618b8c82b7202439d4149829232ec3138cce82af30849768c1882a735640a7c39307fa59244d140cb916a032a0a4c6250c42330a09fcb17085e2c42096c2b70e3504761598a8082230b6401940fd8a36255418540d3906a336a066c3ad05e22dfa065d6670df502ee0c585e30c7102ce001850d0a023b6a014d4bf008233d200dc0290cae006a022ccc119c6130c652403f8ea206d4347401b805207840ee81d10cbe078c01f80450f9a00a48e686c50f8e114455f844d000600f431585590e921f3c36386c90fda000430f801b08da55344128099016613e430483a11c0a02ec3fc8e4529b2536c1598a810da209245ab40bb8d8a1ff4a5a87011111006e06580cd19822ed46218d3f174a006a01fc029008a1d24b02865f089a00fa059d54d104a168ca16860900da282a014c04500521d24b0989e6812f093c5a040298c5601142ac8dab0166182434b87510f9a1f3c3a081e103a200a40968096816736ac0228749104902b602780550b010116056844d015a112c0568045038a36aa056c0b3015a5534022845306fe034c05d92d881a750941bf40cd819a20e4634866901a5033641c8c64816315d46a44045808a113402280cd0c560004b178111008a0334000954d08e611bc0588cf3023a03f44218d35181658044ac88d50896083c5e2411d885a33d466c8cb308d6112c9c540fd908635a2058c0b10cd619d469540b196a6199c59d4045808a0334056862b0002330432b862b2a9a3484640842d1a76199cb208b41049e066447c898f17e901160568657019a02b4315880d10e65534000861f2c820114058866323fe0e2407e811d19b234ac5a9813f131e2ff209fc45b085a598c47e88d51266114c32f820f25ae2e9a08ec42d023a04fc3cf882708ae049459d960108a2114c4ae8b0f15ea498ca36413f827e116c22c8afc827f049459d8afd2c022404b31411d964e049422b8465104e1e7c5f140fd98de321c58a8c7d2566093c4a989610d72197c55840b18026553421685e9266a4b6441481d108ae03f40588cd916a62ff4118835b08a62ef2058c11d01622cec335897c8163146c3339601016225741fe9263027e2bf45cb8bcc827f4eacaa78b0e823b2c9c6598be303321dea07ecc6f148a321c58a8c7d11b22f44335824f046257ac85b900320c20d7c1b184df032e05b40e640b1a5a6454c25090fa815b18ac00080b1015a0442058c0b1019902b607e80cd000210b408e88430159047e23c9200815b10b4000880d0c562d8464a8d690cd6116c09283892a9a47fc96c80ac823b31bc5938cf519b2066433587db0b5618fc8f08859275626b45f188150f3e1ccc41384570e6104466a38843198103f6b2080cc81c7553c480960081b351b45ca40d398c64c74635401b88ba006a068c5ab24ce5802067c71d294d0336059844d1b5502ce0678dab0cae00fe228862b000200fc0598575019720e46378cd9164e3294234872a816733dc6a48c971ad62d8c68e95db18c100fe22984510c560004216861f016615d430f842d000218ac2288453016600fc41c8a6918de33645cd8c27194a16ac3b882d307161f8c39585170fce032c0b191c2807f0004216883918de3364b3095731736309c6598ca50b5613c43b882d307161f8c01f8ce30fce032c35691c2816733dc6a48c971ad634746308bc707161dc416980b301a2474c0668a8f23861e646bb40d195b60342066c6bf11fa28b4066878f181902ce3f185170b5602cc31e84f125fa35dc25c84210ee651ba068d54f04863032067c65f1b55033656d82428197032c22e846717c5032e637846117a102ce33486671a6d02c60e89628815b351c6058b61192a34d46b482d508ca0664106409d8ed6006a02ecb330b1a2cea01fc7910ee20b4ca3687bd24c61ee44d340018002017401f8099a39a20b201fc41f007d0176030803f00ba1d443a0800309725a5c6d5862b0e92584c330405d80025064aa6800124ba00fc1ba8dab239a0274b5e805c807f)) (q (ReplayFast.packedGroup 6 0x5acc0f181d103ba02d432f859d01965534a5f814903f63baa05ac203002a000c1388cfb1dd637dc6d88e2f1c9e0e842e38bd4811b00541b9405d85921f343e787c707aa4a345054017802a000c3628b351686130c5ac4015811a542400b874110320234036805d0029023605a801503ae005c36587cf078a1b140ed94ab0512379405c808d021a1d0440c87fd0b460c74aa6826508d902e63ff80b5802a023408680170e82063440c874906f20962046c017146a005410a808d001e1ff44c18014811b00540eb81db016a1b2c3a98741063e1b143e783c50512023440c81b6816b1d4c3a0831f0f9e1b143fc83711032366c1e481b7074502363e783c52956080400184b91cfe37ac72c8da12d62033474c407d8f8e088c10f887680bb1d241bc91e2802f077400ac017002a5b3a01fc84315a5005600a8215002e06442f0803f03aa0ff44d2403f802a000c25c8e63002a072ca7c8251002e0b243a8875303be0c8401f81412af601f41c3403f84a20054a7c82150bc21d0440c81df064219843a987cf039610a40c880172422269405e95c70632219401f808d00ba3ad200ac3fd002901e61a98ac4802b005403c80170592000c25c87510e8252741c34079802e00549e88251016e0c8200ac015002e0b2410a819100f202f405a925d002e4f4410a87f904a20d3418c820503463ad205ac107017101e600b825127a20c8400b82510e8201e200ac01704a200543a0881904ce0dfa00ac215002e1fe412887ed002901e640c82c904ce488200ad3d10e8220641648191000612e43e786c5064246c405a89f71af200546ec8e3f273e01e47184015800600f400a849b1bd6396475f81751096047203ccc13075e315200bc251002e1d4c3a0807902c6152418f82150f9e1b1436588190ffa4a7484283c30356062c2f089a500fe18cc1e6942083571f3c1e187411032227c3a9831f1bca28846158b7d146a196c32a81e52d5e264460e8c21032a1abc212401787fa08540b180790a921fe412887530e820c7c1b886c51b360e8c40c87cf002e072c21481b6802f01e40b18549042a1fe412887530e820c7c1b8834d0d8a366c25183a30322005c40c853303561eac5348a3506cd06ae6d88df71cce39e426782f327ea539a0b1c2510f9e058c0d583c30d8a1b1c3b387fc8357058c03c8201042a1fe40d580b706e106ae128800309721f3c73183c882c709440b1889f00f2000c25c87fd29c6398c3a088191bca30ac4208c2682c7058ca5d82150ff21dbc362836d19c5058e3a9874104a252ec18d881900f208043e781cf085206dc1b140af80061b140b140798ea61d041288079015e1ff4a7c831b1032085436285e10396077c330834d1b360e8c35b81a30b3a471cae341a380061b146d494d9156a536a057c21504a21d0440c80790ff252d400187530f9e1b143a086cb0bc2072c21481df063e42141e181b71cb239fc6d082f102c501e61a182150ffa064405780171cd21d041288819000600f425c87510ea61f3c36286c70d921674119834b1b4e53dc1ce831f06e20f241a68d9b074612640d685c52a6613ec03c80b306b619240d181ab0d420234002824924c20bbc1798d96835b1b2c3648661035a0792057c3430ffa1d04128800309721d4c36280af063e0dc47228d9b0d6e0e8c4f6836d14d502be10a83430ffa06443b787490e82094440c87cd0f9e1b1c36586c9077218ac1cc8661035a471cafc961309f218248e189fd06a602bc4fc43b986861ff4a9183b90d8e08541a1876f0e8209443a986c506364f0418c865306da34b46a98d6f1a22247c6b043b9842a0d0c3fe82511d0628d4a91876f0e8220643a987cf0d761b14363831b07924f0418c836d1a7e34b46a98d6f1aea34446468c5314d64dec2d4878d0fd6200c1c588b286871d041288819042a000c25c87cf0d8a1fe4a6983c506863794a798c272a6600146d543a9950a0e1a1ccc0030d8a2a3453c84c3157509460f08250863b1b143638725253a169432d8a8484a309443fe831d06871b143638766863b0944b6782510f9e0f1c10a87530e8252d4a58801b0c66078c32e831d00361d246d58455104a00144138475068509460e8825086db000c25c939f29b21b44a6d4251842a1fe41d481910d8e1b2412880170036571c27d85c51af202cc0f1865b24ba0d6e94d800309721d4c3628741073a0c74722834b0466281c089966f1b1a37746eb8de11bbe36cc04284a305e22072128c2150ff20ea436386c9003613ec0f1825105920d841a9835b239a19748ec838684a335e410a87f90e821fb4001803d09721d4c362836d063a1dbc72294d929b60474368825119c508561cc87fe808f011c10a88e0869b0c8400186c506990ea600184b90f9a1f1c36282c5077e16521d1c0030d8a368472c89c31d7d0e863e687cf0cc2167434895f8873b005471a80f31b250e6636286c7262e1fea1b8c00309721d0436582c527c50db600a8e4b01f638d20dbc1b716f64f0c60b4367893606da1b1d2b11c7d011e02680471b990d863e38053042a0f5c43b435f8f8e0f54a7d887686b736ac0028ceb108635ea1a9ced50d6e5b021a7c2c707850d367188e3f1b262ad4727434b80da16921a4c349107a20c4570434990662b921a2c0710e4d0d0e0458b26868352fc5948b2683b30764580433f9092) (q (ReplayFast.packedGroup 6 0x58fc011802523b6114c32f9580819f0e6c94140bf80de01b4038813b0cda199c067813f017e2a743378aae827f2a5c3378aaa817f164c38580be819f0b94549866f155102fe02a804f234e156c7ec40b9999a09345fc408d8a3e1df405c407d8efa02e416e82be80e706e43328c8680571f8cafa40198caa36ac039934f003214a411f825105ce0d846548c2b071629c440481b7101e194c348879d198a553400281c30b52188403e802b0c9e170499b816902222fcc67384c30e6e468c2fc909880fb08fc1b082510032194c66282e700e655340e18621000a1a449a781a9017e04fc0ff808d25b208b2039c0191b56553411f8251003236ac32985290d224924adc8361198a1e74173835f195229c40db880f000a070c1b286210ce2467c09f84c303521a4c673802b0b8204445f940198b3a36ac11f825105ce00643c3835f06c232a40db880f0ca633141b1813f0cea00a4067836500fa075425c807325b25a820eaccc5185646842618ce7294e07543fc831e80fb4bfc8d589d52b72484403e4365800a4c8c0e140cf847e0944173836106be16746d58653198a0064014878719521d8c404868d0c9200140e1862126523b7c86c8ce70816033c25c91d686c714fc6d540cf836e36ac11f801906c232a4a5380cf0e0233bc4b7962903850d8611f825110960b9a1afcc51085e38ca173cc5f085e33d2128c23f04f2325211fc843047e10dc637823f086e05c211fcc2b1082317c11f8c26842f0b5410b41219096313a06bc5ab0a2e4c9a057d311168e557422383fb105e204412883fd262a111c0a5881103d604844d183fb07364c44517874705ce02bc5e983e509620b2c06b435b92024dd2106c479041901de3b68076844b1b6c1de81f90282290a0f7c22503dd0d4e1e094a2869b18140f543499202553a1a2c16f27750d0e2b4932a8663557c0cbc3d1032d0c8616689f6863f40bc1d59182863b528c37e42779452284c22b8276863734f46638c47087a184a18cc1eb07262b1a182c1450c610c0e0cc86810a3647a217fd2c9015d0bce537876713450bbe06b929e842f1fac10b42dfa3a6066422d841118010b268ed93a514d50a86a5f8845194d0a2e41c883719490a2622691da84ef065459f4211993a212c68441cd8d02146c3ca80c127560b54232819913d20d4447e88ff238203dc46a8933114e16bc199849126b20844154850302de0732138c3930c824afc319426785a60e2c21a8aca842f138c35f88090b5a146c4c986f128fe24bc10b872c84cb0a842cb859319fd094e24089d282230b7408840438926010a128c0af029d09260579200848b4cdc44a401189c60042120c0c11fad08fe219843d182908ee06088d512664d643d78330847309dc12982df048108de405877303d908ce3b187711735087e1b28b6e842b263c5734207acaa476a101c2d5249a1f04516420181162cca0fdc10325dd000600083da83f3000469741eb8002501204fc001013d078e000830283c300045d941dd800225b20eac00113e5073e00088b6835b000417f41ab80024fe2051c0010145068e000823e832f0004b3d418d800245820b1c00128a9050600085dc82730004a04411d80025632066c0010721031e0009470818b00048ff40b980021d6a05ac0010fa502ce0b2830480e71454039858f124a24b42af402b805600c4296899e815f0004ad0408f99d62f8c3568ce2811b023482a81f903ea3de2046cfdb224d01f681785c7234101e6145823b1725017696a82068067013c01940478fc2065a003c0e9000d011600d92cc802f1f7c52e40158a0a2d7a008c679180d000e158813880030054000800326a6197405c4003800600043a096ba8003000400a8071002201bc3a0963f080a5422008c001002a01bc001950d0c6e18e432d801500da00442cf954d069100462e28015068a015405980510022014c3628017072e253c960929b085609c47064017802a0d1402a80530d8e01e2001c001018a00541a2805500a2000c138884111ba2a7a001c0c5002a0d1402a80510d8a1b1c54b8abb158a5b4446e400180021d2441280150195000600080c7002e075c0ee81c703b601f49e6824506421f3c1e38a350e8220649e6808f008e043c1ba8015000600f4268825928d206dc030801102d61fd472c811d1d7d005e0228741019a01740638001002a1f343e787c7085a078c0e880b9239a197c32e844d002e45140464017848a1f3c1e3837506ae005400187490d8a1fd400b882708da5b4c41c94f3015e31c46618ca71c2e37b42068b4e802f0dd43fa8245011e000c25c86c70d96261405a8e75002e058c1928141296e38c49cf96c12819058e1ba87f5002e1b2c3638985002a09143e783c7011e11fc2ce954d02823934a5b81ea8283005436386b5049e3b5c67640b58f9a1f3c3e38239046e282a02ec0b5000207840f181d100ba11440a0405d802a1d240a0844f00ba1eb20a0c361059200543e795fb06be0fa2063c0c703ba076c0eb8001038e01f49e682450642042c8d78258819b206405c40c78002005405c91cd0cba031ca6640bd821e287a046d68114150006000804583c202d2000c74101725aec05c8741103202e4046801500061b1432f865d0c624c6400094b5008902e600a8028811b023405ac0150e822064014408d802a080c36286c7011a) (ReplayFast.packedGroup 6 0x19e03380651b121b0c36086bf291a514c2f486051d5e07ac274892111960a4c09540db80ce01946c486c10d7e03fc06f948d28a617a43028eaf03d613a449088cb01b604ae73583d707ba3a5c05181771bd1037e033806502d61b0c36086bf005e009c0b281610236037c1928de90aa605dc74b83d71cd60a44466892309ce3abc190812a81b71b0c35f8292814f0e540ea40a597f646cc11880db096613da050c4650a361a040cc94d50f7e1ecc3dc87c12d1d01de6d5865f000d015e4038800800f001c8e6863b0cc1001e02b830d0fc21b3435e8807000e12942d5807714fe29ec5d78c7b0ed609bc1c5843505a6029409892db2d2a0bec15b812f0142029c0998871076a273446388e711c6066c94991d310d61b5ca3684bd10a2219c193819e826310d41c5826f0b561c043f088d111ca056c1d883eb0fde1ff468f412f85a610d41c5826f0ed616ac3f0886310ae21c4461812f026204d417d88d1119e245c472815b23a60ec420a87ef033a095c42e819f0dae097425e884c833f1bac14a41358142029a097c2d3086a0e2c137876b0fc2273451e819d014d02963878d1c814310d4042851d05cd01de3668007094a0c343f0808700ed001e0038020810f09bc00bc769002d01de5db82590d564e8a010ccab10963472003c30d0fc21b3431d8007176e02c46638d4d04de4d9c4d588d32ab22fdc17087351b02065413b831a800f1da41868007063e2e82003c76900ae0c341a58021000e005c26187690a2e0ebc2e7893d1252297c29b402193fe27ec26187690a2e1f8436695ab13b62b044ac895704da144c494893b0a7614dc18780f510be21bc0528087026a386a003c34b061a015c3b4801713f627fc03b8bc9089a130c2d587690a2e1f8436680070a76249c492893b12a617248dc84db1e9a076c3549106800f06544fd89ff00ee2f2422684c30ed2145c3f086cd0d7a201c050819f004214dc30f8927124a24ec4a985cf237204bc1d3866303ca0a6c5dd81b909b6214c33584e1000e3f120cfc08504da09ac0ca84c30b561da428b84070fc21af4403851101ea0294438886d1212218c44e83ed02660c3c49c894112a623a48dc83b307120e342148851033e0b3c255867d0d02256c37384ea80ef130c3b485170fc210f440a8077135626a4949892912764d1c29d8f3f061e09b4042851101ea4a221a5c769061a0c7e137801680af015c18f884b1955015e18f830d0fc2145c1a5859700ad0d2e18f863b0d9a0d2c4208d4c863f0c7c6a4434b81624734252431f9a3a16ac18687e10a2e25ec18486a500ad0c3e2d584c30b9e05e42e4430d988e0c3461a86cd15724c743558020861b1a9c62393a318690c1e169838b098608845a7896912ca1214b1242e78b560b4c1c5944108290b9632e80b185ca58f405842e5a39a098e131884b051232fa12dc4570f85087e10f825b1721098e41b81ff10962e4466382630ebe1af42398bdb0f120b44516865f047d098e5c8875f0d7a201c1318b1d08e62f6c3c482d1276232b42c9851b12fe4d62131c95928ba32b4333851b08de098c31e407380e632120b8c17110964e9a0b8c17118dd0b6e4258c80857f2f444258bce851716a435f87eb169109fe16c908884ef19ac5a28b3713b62d6a120c675048109669d186a7004109462a9866704fd014602881ea81a7034c66f424d851632aa121c28b1a3908fe64d884b1a0d08c60b395d683ff34ec4258cbc83df09a43d140cd8086033203ec49d10e9007e00f807c815f007c05741d5803e09da088c01f022102f600f80bc8387007c3ea41b9803e0c1a0d7c01f046105a600f8ad8827f007c4f5400f803e003a09dc01f115d038600f824281af007c4e540cf803e06ba05fc01f144d02b600f86de80ff007c5114071803e5732037c01f143901b600f93c880ab007c5094053803e0b6a028c01f141d013e00f8a028087007c500403f803e20aa012c01f23f9008e00f807e80431da406b401f803e0d2c32f836f007e29a200fc01f0042212c41b8a74804326ec56d401f8046007c0108a8300862762010c0211096296434e89c88043015402785811096296200fc06f00da079c12c805300de01b40f38259004a008400f8a47150629a405686910d2e06fc555819910860764569865d1d05008e01282e500aa008400f804f00a2008c05f8053158a29a433a824f10862654569865f14f21634187911b1b5a138c54b405383ce0094037806d009e0144038836f131e0e1407086571865008e011836f017e0094172806d00a6013c0388593109628e453089c91012197c4a68a55070a282459e82d50d5e26bcb208a5a804702fc011806d00a6013c03889d914d2210c569865f129a29e450a83850b1a2cf4251847b22cd02fe01182e500de01b4038825902760dbc067801303de11f43948385017e0c3209dca69108652fc0098ad2819f0b9402a804f00e20dbc0098729019e04eca5f8d8a82773f442ab919c819f465c3d49198804b11c406740238046115c0674023931e00944208022804b009452340438d3a02b2011c98f0046293c5238845140a014c0278a4b027e004c021848f1471008e4c7813b004a008c50d845914e1008e22b82e500e205a4413873f0cba20640118337260905a650c845914d904fe0368071070904ee4c78845004b285422c8a688047))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c35f8e9705560a4c462890b012637a40058eab007f142c038400b9d2e000c73582ab0d861afc14988c51172024c6f480c31cae4d540328eb7119a257c01f8ebd110e21bc02c8ad50db61314175803109b255ac2e28533016e04dc6cf800b0155030e36186bd075a09d2049c0651d6e3a5c36186bf000639ac1558293119a257c01f8ebd1b1200cc755804d0bca4842026c22506a900ce36186bf000639ac14988c30096019475b8059007a142c42b81d703be38f40788d9e800736241ee80330006176c05a400380660f7c75383d71d2e0f740328eb700b237a49aa809311da25dc0018eab007e3af4160965b1cae0eb4064899b090e39f471e81810216008a01fc6bf0d7a1fdc15c85130e2d000e03283d707ba00cc9aa8093123637a401c85c51d2e3adc6c486c30d821afc35e84b90a16132448a890d120a22fc44780031cae097c71580b5259616cc01f89c701023abc02684e909ce21342f68553022e3ae470c822b0d3d024e2e28eb71b121b0435e890b016a17645298eaa80670f7c75383d71d2e019475b80590d7e1af40198ebd0fee0ae4289871712be23d41fb8487090a38f473e818102160af2038c6c10d7a171c264403387ba362405a83dd1b12024c09180331cfa01c416083df1d4e0f5c74b80651d6e0164026850501863acc07d80d71d5612c4a0583551cae484401d8de9075a52a2061c0651d6e14140268059144a38f407b80d71d564cdc258940b0a66151472b96c51b3d024e0198e7d00e20b041ef8ea707ae3a5c0328eb700b21b0435f85e90c223abc026850509d2248448c88f313360e949088de90072030ca038e3d144a3aca019c0eb02ca059c0af806f1d66024c30885bb1d5e036c07780f51b8a00cc6cf409387ba024a075c3dd1b1202d41ee8d89024e03ac06d8123938e3aba075cd8901d63acc07c80ef1c7a371410d81e081d7039c1608a25159238f40ae80f101d6367c6e2833b2a29036e0328eb70a0a013403883d71d2e01646c486c30d7a035c75581dd06aa395c908803b1bd2217c1d68d9881af019475b8505009a016436086bf0d7a00f4a98806b11e2248c48284e90992188c2e383f51bd20e94908407185820f5c74b83dd00ca3adc6c4812305620ad40938e571cfa097c19e80db01ae1cbc0bf807081b7019475b860f02be3ae403786a51d65035e0d680d7096901c6037802300cf3acc08586b31c7901966c4818500ca01c403380db1cd60f5c74b935502460ae415882b5024e181475e8e571cfa2b2490594a304be077431a837b0db20b2c91b40db80ce01c46c482ab01b6065c74b40db85560ab474b95c91d79019e033807114a1019e06d86c30d7e019c7358293119a248c03286c10bd218240b3860b1d723abc0ac84ed1d66154c2ad8dc527aa07ec0f240db8d861afc0338e6b0526233449186c101b617a4304860b1d723abc0ac84ed1d66154c2ad942d1b89036e36186bf00ce39ac14988c5009601946f480390d820c4c70c8117109e02140ed8d9e8127362405a406787ba01c46c480b5030a019a038c5df00e238f42e280651bd2061436186bf0d7a3aac09783d7012639ac06d8293118a221c48594e10e7a044ca298eae825f3a5c75585d3024601c471e85c51b121b0c35f80011d4e121c0ad818500b21af446288c3121623ac39e83f71d5e1fb44a841239b120aac09a409383ce01c471e85c500ca37a40c286c30d821afc35e83d507ae3a9c73580db052623144638887121621f404994e1099238640058063044e55a46e240db854a0aa473e813f01471adc759407180ca3624038814b014501c62e280651bd201646c486c30d7a04bc75e800f1cfa048c48280db1d56175403881ab0002395c19c8e971d4e0eb413a968d1335048e0978ebd0b8a01946f48d890d7a223c460816b1c320c4c30281231d5601c40d58e5700063a5a091c1230426514c75783130bd21b0435f80db0a02554a097c1330b8a01946f481611d56036c4868905111e05ac48c8e19025e0c4a0b5c05927e505866c486c30d7e17540d58e970572056e14981359cd60f7405a41338b8a01946f480591b121af446288cd110e22e4485892301b63aac2ea81ab1d2e000c72b80711d7a04bc1898131a7e63862097c6c10d7e17a43058eaf0a0e13a2038c00f098a2b54163803104c201c41db956a82570aa41568e7d001e3af206dc6c10d7a132c200853322b63aca032c06501b6075c71e40a3839e4d12032c0651d2e06146c482a505560ac47358e57014607e401185d70c0a476206dc0651d2e046c02c8d890d861b0435f86bd01b648442e285d70bc600047558ea7090e028c7358293118a230c48588ab09921cf40318eaf04aa079ca2940a387ba028a06dc1851b1207ac0a280678c0a18ca032cd8906620f541e883d702ce028ca0b830480b3362436186bf00ca016471e817502fa05ec0b78de91d6e3a5c70083d107ae028c73593eb00b71b0c35e805a80b3016475b817900cd016e1d283c100b5016602c8e0102da019e0eb8de880bf074c6cf405b84ea395a02cc05f00ca1b0c35f805903ce084c10e821b1c323a9c6e2808900b639ac14984812ad1016e02c81671b120f5c1ee8e9702ee37a405193812b61016602d805900ca1b0c36086bf01b6371403381130246046c70c8de9011205dc4278e97118a0f5c06fc2931cd5) (ReplayFast.packedGroup 6 0x43c427884d1cfa21ec42f886d030e0d644e94033801600c475b803f1bd21b0435e850b098e14cc0eb8e3d001a000c70081cb1c32046435f8553002a3abc0d085691b8a3ae42f895248063002c36086bd00663acc0358e3d0062131c299915a806300cc759806b1c7a063c0868023054a00c46f4850d0a0201c475e8eaf118a070c0dd88b91d2e030c72b406b80663acc035800d80060034700406b806237a40198eb3007a000c700804900b21af40358e97032202f46af8e7d0fda1fe407b8ebd0f561434096406b80663acc0058d890d821af40368d9f00d614cc2a3853d098e143475e806f093a121c73e8ea7013e06ba037c6c10d7a002c0368d9f00d614cc26385011d5e00cc75980311bd2000c700811527b622b425f83011b8901ae07880331d66000c70080311bd2045401e806b0a023abc92e81a11cfa371424e84bf0b0901b601994c51d6501ae0018e010092016403e925d1cf900ce00586c10d7a142426385351b3e076c35b8e3c8063002c01e86c10d7a00c475e850d098e075c71e80331d2e012c0018e010092016435f86bd017a39f415b80f700d6257c02fc7ab0e2900ce0eb8e3d0d821af400580311d7a1434263818b007a1afc15c80811cfa00cc759810f027e0af41618e6b1cae1fcc221871712be2332018c18b001600f436086bd0062131c299805f1d6601bc73e806d1d2e02048ad8e3c81030ad40018e0101ee1274aa2806480db1fe4a86405f8d7a1b0400580310066131a025ceb3006714d40ef8d9e8063062c36186bd00d214242808eb31d5e01bc73e80091c7a01c408688c5037622e472b827305e2017a004c0031c020024006c1e903e207d470c8dc526ca3ae2004c0091b8a040c8f680328013062c0378e7d00063804004813b15923a5c0068e6a80131b0c35f81091b3e0024735832904a60a42004c1091b3e000c7008059001215a401940098dee4edc27e80310bd20c2c192800902a9002e01e80031c02245448688cb10f2002c71e804b00d2142c284850d0a023adc7598ebd1d5e01b473e80811bd2024408181091b8a367c0f889d32b460c941948553062a39aa040c8910006380402486c30d820454064884d03ce07c404086ed1b89024636186bf03162b2406f406d8096140475785091d66002c48688790006043ca0c94c5060247b42a98d9f1b8a134cad1404b801638f44868891120a00f40018e010126035c6f4804b00da02aa025c0d71bd200f4482804b1d6e000c700804900b201ac15280911cfa0ad415b82af1d2e3af472b87f907825392048c0031c02012402c8905007a01ac152804b1d6e035c6f4818b001638f4049890d1122246436086bf027e3acc0488dc5020227dc757839f09ce3ae42a9935d01570d1470c409180963adc06b8de903162444438890d123200f40558eaf0122041c2f38d9e81571b0435f80aa81af00f4482800b1c7a024c48688910193000ca8e8e008157155c273409380063804024805903d207c40f98e191b8a3a9c3888e7d01ee01ac15a82a91d2e0f4c735404b801638f4482888f000638040258de9022a171ca7040358be600d2036c0f10392367a025c90d001638f4025806583963862025c8910006380402c81e92775002e486803d00ca002c75b85c7009637a2005c915119601c44888871120a243401e80031c02012402c86c30d8201b4759800b01ce042c07f810500d639f46e28d9f02560ad41579501010639ac74b8e5705d621341a981151bd1002e0368eb3031e24544658071121a246401e80031c020244757839f1d72002cad74091920a24540018e010092016435f89f7054a01ac07d8e7d057a0b0c73585871cad01b60c78915119601c403285c5121a246448786bf0d7a043401186392b620a943f685e90e2e00d475e806d1d5d01c635f850b0a1214342808eb71d663af4757818f021a01b656481bb00cf39ac2218e5680cb241444780031c0201941c78de880cb243401e804b8006380402486c30d82074c0e08d9f1c32021408c884c8017000c70080490d861b0410c82231c32371408c800a80671abc75c400b81122132001c0651d6e000c735800b030600cc755804b054a0ab41548ebd1cfa01b40378066809701c46f480390016060c0018e6b0096019475b80590d861b0435f8293119a230c465892301220b140498e7d01563acc28786f310c2367c07380f901de27dc71e8dc51d5e086c9ea855309cd02ae087814c8127002c04882c50d861afc0018e6b0526230c45580711bd200e41ea8ea70096019475b8059280e3acc512814d1c7a0424081848b1b3e37140fb93da81231b0c35f80031cd60a4c46288b900663aac005818300ca3adc35e8e57087e0bac049850f0a263acc75e806f059a39f404882f11b3d024e36186bf000639ac14986bd001601c4466895f119637a401c80331d56060c02580651d6e016443080e702d23af43f8871680e300cc755800b07a2000c7358d890d861afc35e811b02824844a1a83a51cae0a9c9f6403380160f547538183000639ac0328eb70d861b0435f86bd0a1601c46f4811b00660a9c15682a91cae3af473e94350b8a132448a88cb052e0cb409e8dc480e3019475b850b00160f5475380031cd6016436186bf0b8e01c448a89051196223c149829705520c941968e7d1b8a040414781308017000c73580651d6e)) (q (ReplayFast.packedGroup 6 0x1b44258cb52c32336a036c66b109601b465a8c7100de484c065406f833201848e68b9d0eca032c34b8ccf29be25644ae9263131e2f943c48203002901b6030884b239a01ae31d865f089a197465391db04c64a54672406980d223f44ac830280d30b5411d406781fe155453b4065931e0afa031c2b31795017e6408c43176a2d043678c81188610d45da40478d7a130c28b876905a616ac404822104de011c4b29429103e256a01cc51700710176a0b805d04e1008e011813b069d016e5938cf90cba016602f834100ce2cb402d877300b22c648e68aed0ee22c748ed963f164e195c2268337160a2c8458987fb0fc60e2c40385ab0a2e0b4c38e8b250d7e1e0ca3f80570fd6018a02dc06500b5019e41b8b2680cb2c8c8e68aed00b22c6458e806512d60884582963f0cae2c9c39f8ac31641019602c8b19163a24ac49f966d25ea018e58d954d163d017e5958841164d016e38f8b2680b30374593404d8f0e015a025c5a9132e138c310920e80934cd4ada403f848a136a01ec03d1a561994692403d8cda199c6a74007800e344a016cce919be331c98e8caa804f009c01680b2807726243d84039a4be24049c7403785a610e4335819923c2108c20a88590f6e26b41f7403592b225749318202806713dc37f403190521a74b1d402f88ae0272012c51510120b5496b879512fd007e03c80b8802b197c150400f87260292006c7c9003d002e333827a801335a464a83511a69000e01a800b1d5600540068e3d0a8604342cf8553001e3adc01b80031c0200246f48115004a012436186c10d7e076c6cf802f1d5e13b448d884f010a071c70c402f806a15a40188eb8802b000c70080091bd204540078eb7006e0da4449800b1d5600d435f802f0aa6005475785691d7200c4a648d9e805f1b0436180031c0200246f48115004a0124427800b1d5600d48c68d9f010637142a190ee801f003c0178dc5285a00d2007c035005e371408180391d5e003c6cf80031c0200246f48115004a012436186c10d7e154c2b78eb90bee13b448d89211246213c465889b010a261c5e18e1903ce082c71e822d1d4e063c1928347004659a4735402f80723abc0078d9f000638040048de9022a009401a80490d861b0435f80e90106215442788cb123600ec2a98033005e139c0068ebd00d238f4149818f021a2b24735403b8d821b0c0018e01001237a408a80250092003c6cf8083109e224ca8e80350006380401280091bd204540078d9f00921b04361808310a221c40068e3d062e560a01cc00b1d56457c01a4031800638040048de9022a009401a80490aa615ac6e280e901060824019402f8d821afc28384e6801f00d400594c91d5500260058eab006a1b0c35e80310316178c01c80091b3e1514084803f1476136c0118e57005e558cacb82eb26d209cc9f480908013002c75580310bc6062c01a80031c02016435e80091cfa043c09f82bd058600ec7358e57118a232c45c88992a6e18cc1d285e90252051a004c00f00163aac018803500123af4283915f1d5d002601c803103161b0c35e803d110200240118091058e231472b88b905ed00f600780630072002c75580310bc6009401a80031c02012436186c1119622fc048810d020638f46e2800d010600f4455800910fa2144089959700b63a5c24e81a4801300c401c8035021a38f40048eaf001a040c6e2800b1d563624ad189d30ab60cac1948eb91d4e39ac171860107b202d201ec03500163aac01c8031119602440818dc5010622fc2f18025000638040248d890d861b0442681132b2e016c026400f807200c4012800b1d5600d40018e010092016436086bf001e2464461803b1cfa03cc430890f00963af4048810d1c7a0024757803d09d1012e01c86bf0d7a017a01dc031031600d435f810f027e0af41618066801f00e4018802500163aac0018e010092016435f86bd12ea215c07880f31c7a39f400780bb1d7a1fb438b403980163aac01885e3031600d4152813f1cfa0ad415b82af1d2e3af472b86db0e3100c601a800b1d56000c7008eb7006e12b475785050062075c4918e3d113616c403240378bd200d40058eab000600dc700402580163aac01c8de90bca009201bc5f10be63ae41a18eae804b002c7558035007237a401d8e57006e367c01f8eb70212151435f871300063804188827d266e136c9e38eaf004a186475e85f31d2e51dc3fb8a98807f04240c585e304fa008a01ec5e905c500d601a80a31c7900d60058eab007a3adc75980031c02012402c86c30d82063c0e38e190232076c6cf803701ea0214427884d110a21b401a8dc501fe008c152803f10be37a428195a727e6354475740358006380408c81fd006900fe36086c3000638040e38e190232076c6cf80370092021442788c51d6603d401e8eb700b201ec152885f0122144475e403d8d623aca01ac0ef00163aac0018e010092016436186c1109e00cc44985530aae054475785e9265500ce36186c11a6500c636086bf0be613a2005c6c10d7a002c0188eb70a1600fc2638de9009600c475b800b007e37a40018e010d7e072c70c811903ae38f4006803500663aba01ad517286200d2019c033001600c475b803f1bd21b0435e850b098e14cc0eb8e3d001a000c70081cb1c32046401e804900b21b0c0d0942b1b8a167c6cf82850112) (ReplayFast.packedGroup 6 0x2d46908bf51a86575447e954e807b0e2c1d287e3007a2d5c05a8b5d0d7e01ac59d954d259e2d2a035c6bf0f1a015a01ec02f28ba253401e8d2d01c6300a01ec94d28ba18ec01783a523b602d401e91b912b22574931954f17e21254602403d8cc6011401e4047807618ec017865d1a0e099c599945d129a05cc1a48bec8077195c686877105a60e2c40482eb005e0e9432e86571ac207fc05a8d6500760e04aa78b53129a2ff201dc8fd11f600ac6a7954d2bfe34aa017c65d0166011c8e6803b00d6023c03d80932a9a5864018802f1729024e01d808f00f6197c8e68657172a327c0ff8a3f195d023e035803b008e197c8e6808f14d632fc65082d304ce1dc402d945d129a32c45f08667256625644ae823d24c602ec670408f80d60e2c40480b3008e197c8e686bd011e55cc04882d3086a1dac137809d23ba115ca45895a81232e345c88853171d023e31d806b0166011c32f91cd2a9a484c018866308ae02745c684f1172101ae01d80b3008e197c8e6808f00d629ac5c68b9110a613c4b0b8b8e811f02cc0238657074a473401d80790cbe136c03d80992dae023c8e68c6908e608e2047d1330cae327c26181fe80f7195c66a406b808e197c035963d18c501ae01d80472c7a31ac0438c64807702cc023865f239a0e9405a91db0cae11340358c6f18d22e1c63188d90eca165c19b88070a2e01943c187fb05a20d7438086f5007501ae059804723b610b432b83a5239a197c05a838b00f62e445cc8b9500d65534909945d00622e4c331805b08ae1022035d1cd01662e6c3c186bf008e476c19b865f171a08cc32b8b9503a211340098b8f0b3a247c02b81d9036a2e4c03581990d36085203dc0b3008e195c1d291cd0cbe02d4169807b047e327c6528ca304ce1d9435f878300b6015ca2e8c9880f70b4c1c580b3008e476c21683a5239a197c05a8013011e00e402d945d129a16741bf807b1982027c19b80ab0d6a0cd203dc0470cbe10b41c582d30072016ca2e859d040a253428b87710fc601ec6758be319661afc3c7805680f710b4059804700260cdc55e87ff0ff60fac380807b1c921ad476f408f87162024059804723b611342168657074a473432f80b519ae07fc66c86bf0f061f8c2cb83370ffe1fec1f5870100f61454657954d0062332422b802b11f6028a03dc77105a60e2c4049659237621a4473898b12560ec43d882f10a71011e32b865f011e3364049809100f6011c02d868319c63294137942906ed024e06c807a812301ec8e680d70122024c03d40b58ee602d2048c65d012102d606495b905950246023805b00f6023c660826701b5023e41b807b808e016c8e683a51742195c66f865d198e01ec13380d2808f011c0618093008f197405a80910fc602d406f838b0166036441b865f194a011c0478ce2816b197467b80b9074a4734059807b01be034465c879919e21afc05a8cc70b561f8c5d0876505a60e2c40485170b2e28b437a947f11fa24943f5946d0a6e334c22b84b913a1037e06f924518e9037e07380db01bd039e0498669082603a4137863b01ce0b92074c63b239a2e1c32f82e5171a4a545cd40e7a85220dc53340dfa48a31aa06ec83719c5036e1448412811f16ac16986cd106e145c395877108ce1f9c04740d9a39a035a064c71d0191035e41b8b9a812720dc04940d3851231d2068d1cd174210d466380b30a3658044ac88d301a233c435f878d2cb233da068cba10e3a1ab467b9229045e2fa2064c31d2451030e32b8cde817b195c17240b98cbe32aa05ac7810f062a2c67840b3803a01f2052c6bf0f1628b204fc21f1981024641b8cc0803b024400e88490fda49140308c6e803b1fb403080b31092599c04880a505d6517421a838b10120e943ec8cb3199a1f9405a869519b216b405c8ceb0f2e02f40618943003a027a061c6bd19c632cc31285fb09ba1bfca519603097203441bb40bd8b5a1f941c588090fb21f1493180bb803a51b205cc5ad0fca1afc4a486d4816b2124b338091014a517465980b3199a19b4312843507161f6499a8ceb016a4b645f140b58f2a202410b828b19b2194c66040b3acce590404840ab840a16748ae833722ed029642491cd108a2e6a051c0d918d1027e1c5873881231fb4030865d10920244049c65719b102468e688490122599c6608b9b04ce31bc04595e08123212402d408980c23302038c071010a0cfc0428839010a58f4143408580c23362038c08505d601c466a80d3131e022411c82468113534466c4071810a01c442e808917fe263c41c8d6c8113021403884830e02217442387050496152c6b24085810a47345df4085a39a21245ca4083986231e4688809d175502066218bb51a7e0274640407d80c21bea03dc07719d101e6a4b94790ff900061ea82ff257a0002038c8491ac501be4258d6080db1fac0054061908a0182035c2d105aa2e1a030c061109601ac8e68b9c80d7212c038806100f2336c32f8ca700d630a44a784511986476c9be8ce480d7212c030807100f2336c036868105d601bc0358c7080df212c030807100f2336c32f8ca703320b4c21a838b2b8601ba03cc65700c101c6065806110960d045718ced00e2195c66d40718d7e212c03091cd173a1d9403687870cce01ac63882d300ae01be32e8cc280db032c036884b0682517465a406d8196))) (q (q (ReplayFast.packedGroup 6 0x564258c78802300dc00a80a3002200c497980150146011c00891cd006e2a5401d880725da16b44ac88d30062473421d9559109600fc2d08c0c808f0054008865f00d500fe5e38c971aee0e2c42e82d309061af43f08c0d0e02152c6be87eb2b8221ac46888fb11c64b6ca368485114100c6018801d007e1b348e6865f23b62ebc226802a807f197c68f4031807647343b983a50cca17a432b880b005a171431087e325fa12e40f6402d909619746a44011806e0054051803b239a004401680310d9a00f432e809c80630054051803b006e004401680bd007e00c402392ed12b2255c4ae929311a6239493191cd00de1c043fe83eb00ca01745c440658fc209bcaac89cf00c901be1d2939109e60176aa7805c808f212c00a40318cbe02ca016d4bf00290046a5f86650c42197c016803f263a0e948e6808f0022345499a926b08ae020c23a820080230e942f491cd0cae1fac0088d030f3a00c49d78457010500fe8e6803d14d500b63f186210b8a0e942d68665100e17a48e6865710161b343b9802d03da00f425c803f25fa20141c48ba92bbe24e201bc0150146197c01b807300de30a401d86210b8a16b433285e9239a195c4058283109630c45c192ed263a255c4ae8c5312762514931877323b600b40f6844d18b212e402387eb05d202e41be4073802a01bc01b807900e6212c32086fa80e711442e285e90c6201cc00983fd045101e622880370c42197c00a80a30076199442591db1aee4c7468e40378cba0054051865f0076473411f92ed12ba498c01b8071109602e45da40718cae02c416d4037802a028c01d806f0cbe08fc03880370c3e17a403c864111bd02764258bb480f30054051803b0cbe08fc038884b013a3522038d2ed12ba498c4ac89330cae02c48e68c471702304421882d324b62c24038847b132e49ac6204037807617a48e6865700f2079c32e823f01624bb44ae9263006e2e0460880b9886202e201bc45123b600dca5f40b985a6496a03cc03b01664bb44a9896100f102ce32e823e80f3197401d91cd0cae08fc05892ed12b2234c03c8c471a96320c5db845108620b4c6a481ef134501e6332884b01661ae42c68079168102ce4258097188602763da963e80f3517469040719612517461b406f9092005201dc65f297e00ec32b806f0cae02ac038865d03fe01e44258d0c80f317a432b86210b520c2438087fb000a29bc6274071874a195c01d8071239a02ac03c80b90cae00f404780b3190e217404e8bfd0177115c62e40b3a39a195c226847306fe08e42a740ab8cae212c6b5403ba39a195c36680ab080e2124059803b178200ac6b6403b8cae02ac05986cd239a52fc01d80b990962ef2059c7730cae58fc09040ab8cae212c8ed844d190d028e41c8014805b473405a40158cbe195c01780151842199432e8c1d0c4217a460c8157263a25646118929005e47345be8c190ee2195c6108517184e165c29b84b9046d005632e80a30cbe11442f491db005a052404480ab002a3292055c665263a33944228ce2805b11448ed865d0146201c32f91cd0cae00b466080b1172232fc11f8c6525da145c16989592c6e1e143c48cc717b611e417a402d88a2476c32e80a30cca197c32b862101560934016931d01b902ae22891db0cba028c332865f0bd202cc0558ce2816717a42788ca50157001432040a38cbe11442f4865703fe327c31085a919b220dc66f800523b63354a3583092666336a039d1cd00e502363ce808c813f00bc613409588b61392049c4ef022101ce8ec83a880d7212c121405d931e2dd2024c02f185900e641a8c28806f47342288152804719b45a640019082210c4098dab0002309c3ee838b086e008c66c809519e6517423d82992c225904659926b0cc61e04666821719d5008e42188410002309c4098dab0a7e586402d8cb308ca4dac47e893325ae195465240019aaa204c6d58041018e0e4c1fe8641004614fc0d180390b66000431983e503160f1c15d86471049008e42188410082204c6d58d55009229bc3808a6319b2008c9099335053232cc675805b12e60732011c84310823364020864114de0ff41c988131b56031c3008023173600dc679847b2c224a04138926b00ba1cfc15d85d50dc656d2011c041102636ac537839300d6113c0a58143004501ae32080c70c020ff48ec85d7089e4d52024ca6f0c820e4c21684391346052c5cd8281028605140118633018a012201cc80f03460bfc900402b8cbe00f403980930cba195c169838b005e10ec175884b107212ec68e8d490a2e00e43b887e316c600ac04c84590912303495b86ad04d2470cb01806b097256e42578d37285e0384331968b1ab902662d587e30ee20b4c21d840f11fa23ec47f91d311a624ec42c890705f246e435386af252e1732015cd49071620242468b79081e1ab447e88fb238657540158d3701c23572049c03d005e212c41c8d7680e700f4017884b129600ba01ec03b0cbe00f40478c8d011e31e403282d10ee20bac01783a50cba195c64080b5190e2364035804718fa5534039408f909600ba023c77100ca0b444258c81190e201c28b964d237100f6017844d23b60bd440c84750e7e212c5ab808b104900ee32f802f10960b4c1c5802f08760bac01d80470ee200e432e85171012101c01783a5007a017c69f945d129a) (ReplayFast.packedGroup 6 0x3042b080a5126224bc49b8019244e471442d899d131a4d7c3d5805c80db00b4425802e80d3138c036400980b6212c0154007a6de021c414869b18ba01a400380090129001e034936f2c36209c3ce8c5d013a000401b824f000d01a662e8829104e1e7434d961b00f601a4420884b00c5029e9b7808680d3119403440a38146018a034c84b1082018c02a8069005902860508062814b4804320834d05fd01f603e80308147212c04e409f807200dc230803c813b4ddc01e4099908600045f14097999a210c023409580f6014a048c28d0065010e2de80430019023e1ad8998811301ec044408b97fa0004017400980022bf2003c007001102260038cf2810f001c0b84019800e0062042c00706c100a600380288107001c0db4081800e1d8203ec00704f101ee0038cf880f3001cb4f4077800e597a03ac00715fd01ce003939880e3001c5bb406f800e2b32035c007173d01960038ca880c7001c5f3405f800e349a02ec00718bd016e0038cee80b3001c6394055800e32da029c00716c101260038cd0808f001c6ad4045800e35d201fc0071a6900f60038c0a8077001c67e4039800e361201bc00719e900c60038c94805f001c6b4402d800e3372015c0071af500860038ad0803f001c22a401d800e30aa00dc0071a35005e0038bc48027001c6a34011800e3312007cdab000f197c32e91cd0026001c32b8bbd001e004400b954d1762199c5d58b9b176a13c453582c9008a1144226869b17062e24aed8af4802f473400980071afd005633580948027023c0098007239a212c5be4013801e0044aa680070cbe11444a782c91096473432b8091172900460088007239a2e4c4258bb8801f003c00391cd01ae20e4007c007239a2a545d04007800e003c00a802d0cba005400380110026212c69c4013800e0054aa68071187e52fc32b81ff0a3610c400b801d0036195c0ff865f002602c48e6859d036a074434d81d900be06640478b08803b195c05891cd05ea476c42584570101005e32f823f0b1a004c32b81ff08a209442ce884b0d36025c8844015800e004400a865d005e307400f8cba802b001c044801100c2202c04f81cf1999003e32180078cbe003c00394bf0cae0212007c015000e004432b800f1a9e321c00b954d0975005e32b8cd908623434132859d002e473432b84bb002600741bf915d21ee006c489401d8cae263c25d40178cae336421884bb0946004c8848451189e0c1c01e400f800e00540088657002e0dac0178cc9193e31a4610880905a61144007801d195e25e48ed8cd4801f195c1b5800e802f001c0088657002e212c664800faa9a003a00bc007002a195c00e80171096327a00ec6570f0e007200bc59d0cae473400b837f0056212c0178c6918420b4c228802123b601ea015c657003b212c6574017931e212c32b800e802b001c0088017003a0052010c7710b1e3a2c11a401da39a11cc32b837f0472004c4258d4f2a9a11bc132859d16a6093c87b4015a39a171400b847306fe001c32b8239002200bc6648c9f19b22f7c610954d0b2e0b443c480150b3a32bc03d8e8b12f1005e0038657002e001c41c80aa802f3364007c83719bd001e2e28657000e003c23884f505e9003e0038017001e007400891cd089a49142d08e7b00420a0c21d884b1aba2d8c127803a8043052c0e580ae803b00bc2248c2c802f001c9b780ca801f001c2d5801110720e6c226803f0311001e003800f003a008441c87ed0b56595c4ac87710b8a47340178c0f002e0b4c61180a5016a3092010c839005e00e200ec01d019600740078007004200ac630400f803a003c41c80370061003e00e800f082631d2007c01d000e1dc42d5801110160b4c01b8cd308a21cacb2b83fb106a115c2338959199e09245ee80a5001e332a01bc01d0196007e8e6880b008d00760038011239a202c00e8013131e007caa69641005600dc023c1eb07fa58fc19192bd0ee6053a015c087005500de2ce91cd06fe0a8c03190f70d5e1ad472a81c5263a006c8ed915d0862308a00fc98f0b8a473400f8037199a32145fc95bf08b22d2c04c847b04e2312201bc08f109600143208c1e803b001c2d5807d108a00744ac927d2c0252fc335805b28ba32ca00ec007006e01f442292930fae007201bc00700fa0354313931d00c2007600e94bf040e338a018c0110379005e2d5965712ae24ec4ac89290cd21f7c94a84c3002e578c1768a31088900864258048802b1dcc0674007800e008441c824d000f00c400380110422553400a8c1918c63264ab984510cce4acc8ed8ca510b232843c3964a802b00dc01880070b560054169843100260044108954d0b3a212c6188d0308a2582454d869b166500de03094bf194900c62e280110422001c22680311832329405f80a7032a069c65580592a9a11cc71c8c9900ea2f5a018c44d002208440038031109600da01fc05500a6065412d40379862029c68e4031889a0e0c40c873f104a212c1004007806200bc0088211297e17141d2802f089a00dc003403b889a47342d0839b06fe064c02a4007a3b6001a01bc44d005e10ec04783832a9a004c599859d01162a6a018c011042200dc01840079072001a01bc02f297e00bc04788391a3a553401e802f10ba1dac13382d3074a212c35e85c51666340c5f6942500ee1e4402b4031805e)) (q (ReplayFast.packedGroup 6 0x12004c061002e000c0028019003a4dbc02c806b002a004c0308011005a20340cc866b069a4e1c900895907fa047c18c845711aa0cbc031400380c2000c320801c800f004c9b7800f101a02dc3be844f00fe09fc04080070f3e258c0668043023a5192003c02b0052001a001d36f001e000c004801b0f3a1a5c28f8007001a009c049861480370024001936f00b20e2c00a80110fc6004c01680550f0e146c33396010b262564499855d09ba002c34d94868017004c01680550cce1e1c2c9851b002a0044b0089591266157426e895d24c6259c9b7800f016e16ac02c80890016066403182d7017604944cc8417085a1ccc1db83570f621c0437486f900b50026001936f00b20e2c00a8011002600b4007880d00360024a2e81630112018c0cc960b2499002602a804926de01641c5801500221f8c009880900c2008c004805b266a11ec34f4003802a00441d28013005a4dbc02c806b003e020c3b282d30006099c044945d009a015200cc3a526de020c00f800300b201ac1698765002a0044009802d04ce0224a12945d00c601543c48056802b4dbc32d800e80274dbc32a800f801e01f401a8033005e004c01080190112001400a876308f2018cb0c859d00aa009476f8653006100d60198019011200bc00a8763007211e4031802d006e01643c48034807300bc019963a806f0124976802c806711ec009403180921884008401b8cca199c335801b00bd00be01796332a9a1674017868d0b7206c401096410112212c07280550482018a017d54d002a1d8c42596410112263c015c05900aa02840164015802a00640324017802e0022014c75705ba0b6402840218caa586405480008037517404440199096000200bc00f08f6022200ac8410001004e0048060801700b402a95bb0021001e406808c8003003c00380410012000423880868003003c0038001131e0272003c0070cb6002a003c021002a00bc01580310066014c0cc800708ae0064009938712ba00dc93180b928e6212400b805d0df6113c14089a28017001c22b803300a60054017802b0062006c9ba80370a2e2e5c02e800b10b20a7401c880d039d0086022803300a600ac0188015005e002c037802100e600e401f803d0b2200a201fc479000d00ce003847b001d001e0058007001d006600a802f0032014c03b86670072517401f4019802a00bc00586810d0600a401c4015806600e400c801500a6002c33a80288067006400a867700a50066007800b003200a6aa6803e803301b42a98037002a014c127800b0d1a16e4299858d0b3a448c0338fd701824b6401e4015801606a4b14800e8017005400c802f001606a4029400b803200bc014800b008e1a24b0c8038803300a400580470cf619f400c8038805300ac018800b006e011c019802f00e600e4a2e805308b600a402e838b085e1022014c02900e600e4063802b002a00cc005945d1cb6203409c85c3028a1e740c6875d037e014c0178031006e052c94f842d089e09a416f8017119e0b4c17c835700e211e404d4033801e5864005402ba6de003a005c015032a00dc023803f0056002c01c87e90d0a00cc01785ad01fa118c04f960d00a500ce01581b30029002e015803708e2002a015c03f002a065401b8047006200ac019802f0cf2146ca4d895712ba216493189b7009600e4027805d2a9e253401e404f88f6011c06380ed00f1012e3f4879108ba2082019c1a9002900ae015803d131e003a015c0370062014c22d803f008e1a1c00a819500d203043ca82d5007229cc017824f23be23e4452808511aa031c03a83330b7e1e5c0484015802a00bc019802b009e00fc02586530025012e023866d0fd6012c0364075808e031c2d980130c42169c015803f0cda1bbc3808a6f005100ce0148073007200540179619006600fc02e803700e600e400a802f0f2e5874029898f05fa00f4018954f11fa24cc03d4033806e01cc01c8015005e1e5cb0e8053018e083492185bf007a01d401882d5009e00fc01980c10f2a0a3419988d7126a01ee96b806d8caa006a027c07300720054b0c802e802b01cc01c8037008e19940148009131e0bf423d803d0062014c0cc801500264e1c4ae92632756553c216805d07f618cc320401580e600e4014800908ae11ec17e803100da011c2d68053006e263c01e8645007e1e7440682ff002a01741c980c70c820ff41f285b70bae19fc14f814b253e013c0f191f8802b00a40398039001211ec17e8031008e16b40298037071610bc00a406d80a6263c01e82d5101a01b417f807b00ba0e2c047865b003501ee4c78393018e19041fe83e50bae0bba036c199008e19942d6803700264e1c4d8895d1272498c9d5954f01724934216805d002e1edc1c4938305e501a60188791008e1a143f4803708c620844d991c5246626d44b888d503ce206c192954f0182083c181847f00ba1e4c9cd8017005e0e4c1468357015a203c1f09417008a2fec37d968300550066a2e80528017212437d800998ba029c00488410131002600388270f3a002c00480491096025a005c03f10960152004d26b00121fac62e80a3014e101c00388270f3a1e0441484e300321adc2c9800b011600dc34a8075012a030427e9111270a3f3200cd26b0012138c0538c5d01460b5420388270f0220a4331880d00d201b434a809508ca) (q (ReplayFast.packedGroup 1 0x20dc01d4003901a4dbc02c800f002600b400a801100060014004800d011206643358007270e00744ae87e30716498c005924d02c6018a006c0032c82) (ReplayFast.packedGroup 0 0x442588410006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32770 : (runProg 6 (evenMask 217) (s32770,get4 s32770 0) p32770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h91 h96 h100 h110 h112 h120 h122 h123
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32770 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3102 u122 122) u123 123),Z7076,(R u1 Z4 1)⟩,⟨Z718,Z4190,Z718,Z718⟩,⟨(R u91 Z1430 91),Z5298,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2216,Z6193,Z2216,Z2216⟩⟩,⟨⟨Z175,Z3388,Z7235,Z175⟩,⟨Z908,Z4530,Z908,Z908⟩,⟨Z1607,(R Z5547 u120 120),Z1607,Z1607⟩,⟨Z2416,Z6456,Z2416,Z2416⟩⟩,⟨⟨(R u68 Z366 68),Z3596,Z7438,(R u68 Z366 68)⟩,⟨Z1104,Z4936,Z1104,Z1104⟩,⟨(R u4 Z1822 4),Z5657,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,Z6731,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z577 68),Z3806,Z7699,(R u68 Z577 68)⟩,⟨(R Z1231 u120 120),Z5078,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2025,(R Z5869 u120 120),Z2025,Z2025⟩,⟨Z2806,Z6918,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3237,Z7126,(R u65 Z25 65)⟩,⟨Z739,(R Z4264 u96 96),Z739,Z739⟩,⟨Z1487,(R Z5344 u96 96),Z1487,Z1487⟩,⟨(R u48 Z2243 48),Z6264,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨Z228,Z3446,Z7284,Z228⟩,⟨(R u91 Z961 91),Z4618,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u64 Z1625 64),(R Z5592 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R Z2450 u112 112),Z6514,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u65 Z422 65),Z3649,Z7474,(R u65 Z422 65)⟩,⟨Z1127,(R Z4983 u96 96),Z1127,Z1127⟩,⟨(R u117 Z1903 117),(R Z5713 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2707,Z6762,Z2707,Z2707⟩⟩,⟨⟨(R Z621 u14 14),Z3866,Z7805,(R Z621 u14 14)⟩,⟨(R u121 Z1279 121),(R Z5126 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5990,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u117 Z2848 117),Z6938,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 (R u48 Z3278 48) 64),Z7179,(R u68 (R u65 Z63 65) 68)⟩,⟨Z755,Z4390,Z755,Z755⟩,⟨Z1518,Z5377,Z1518,Z1518⟩,⟨(R Z2319 u46 46),Z6318,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨Z301,Z3496,Z7333,Z301⟩,⟨(R u68 Z1006 68),Z4692,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1724,(R (R Z5613 u96 96) u120 120),Z1724,Z1724⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6570,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z472 78),Z3715,Z7555,(R u78 Z472 78)⟩,⟨Z1164,(R Z5017 u120 120),Z1164,Z1164⟩,⟨(R u110 Z1955 110),Z5778,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2738 117),Z6821,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z679 78),Z4054,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1328,Z5171,Z1328,Z1328⟩,⟨(R u121 Z2128 121),Z6056,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z6986,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3352,Z7199,(R u4 Z153 4)⟩,⟨(R u65 Z843 65),(R Z4452 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1562,(R Z5414 u120 120),Z1562,Z1562⟩,⟨(R (R u110 Z2395 110) u112 112),Z6378,(R (R u110 Z2395 110) u112 112),(R (R u110 Z2395 110) u112 112)⟩⟩,⟨⟨Z330,Z3550,Z7399,Z330⟩,⟨(R u117 Z1064 117),Z4728,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1773,(R Z5638 u96 96),Z1773,Z1773⟩,⟨(R Z2610 u122 122),Z6654,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u91 Z531 91),Z3758,Z7649,(R u91 Z531 91)⟩,⟨Z1189,(R Z5052 u120 120),Z1189,Z1189⟩,⟨Z2002,(R Z5824 u120 120),Z2002,Z2002⟩,⟨(R u53 Z2755 53),Z6899,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4118,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5241 u96 96),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u110 Z2175 110),Z6122,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u57 Z2955 57),Z7037,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 (R u53 Z3123 53) 57),Z7084,(R u1 Z11 1)⟩,⟨Z723,(R Z4204 u96 96),Z723,Z723⟩,⟨Z1450,(R Z5307 u120 120),Z1450,Z1450⟩,⟨Z2222,Z6212,Z2222,Z2222⟩⟩,⟨⟨(R u1 Z186 1),Z3415,Z7245,(R u1 Z186 1)⟩,⟨Z915,Z4552,Z915,Z915⟩,⟨(R u64 Z1613 64),Z5563,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2420,Z6470,Z2420,Z2420⟩⟩,⟨⟨(R u68 Z373 68),Z3620,Z7447,(R u68 Z373 68)⟩,⟨Z1114,Z4942,Z1114,Z1114⟩,⟨(R u4 Z1831 4),(R Z5676 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2670,Z6736,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z586 68),Z3826,Z7735,(R u68 Z586 68)⟩,⟨Z1235,(R Z5111 u120 120),Z1235,Z1235⟩,⟨Z2029,Z5914,Z2029,Z2029⟩,⟨(R u53 Z2810 53),Z6923,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3260 u123 123) u128 128),Z7150,(R u65 Z29 65)⟩,⟨Z743,Z4282,Z743,Z743⟩,⟨Z1498,(R Z5349 u96 96),Z1498,Z1498⟩,⟨Z2266,Z6272,Z2266,Z2266⟩⟩,⟨⟨Z251,Z3467,Z7295,Z251⟩,⟨(R u4 Z976 4),Z4632,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u1 Z1663 1),(R Z5596 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2461 48),Z6534,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u65 Z430 65),Z3675,Z7481,(R u65 Z430 65)⟩,⟨Z1135,(R Z4988 u96 96),Z1135,Z1135⟩,⟨(R u117 Z1911 117),Z5724,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2717 u100 100) u120 120),Z6777,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨(R u78 Z629 78),Z3876,Z7830,(R u78 Z629 78)⟩,⟨Z1299,Z5133,Z1299,Z1299⟩,⟨(R u57 Z2086 57),Z6006,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2876 64),Z6943,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 (R u48 Z3283 48) 64),Z7185,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u48 Z765 48),Z4410,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1533,(R Z5386 u120 120),Z1533,Z1533⟩,⟨(R u110 Z2325 110),Z6325,(R u110 Z2325 110),(R u110 Z2325 110)⟩⟩,⟨⟨Z306,Z3503,Z7340,Z306⟩,⟨(R u68 Z1013 68),Z4706,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1736,(R Z5617 u96 96),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6602,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z493,Z3722,Z7591,Z493⟩,⟨Z1174,Z5023,Z1174,Z1174⟩,⟨(R u110 Z1965 110),(R Z5785 u120 120),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2742 117),Z6827,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4072 u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1339 u122 122),Z5192,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2157 u46 46),Z6066,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2940 121),Z6998,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3359,Z7209,(R u4 Z157 4)⟩,⟨Z864,(R (R Z4456 u96 96) u120 120),Z864,Z864⟩,⟨Z1569,(R Z5513 u96 96),Z1569,Z1569⟩,⟨(R u48 Z2404 48),Z6402,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3570,Z7411,(R u4 Z335 4)⟩,⟨Z1070,Z4905,Z1070,Z1070⟩,⟨Z1789,(R Z5642 u96 96),Z1789,Z1789⟩,⟨Z2621,Z6678,Z2621,Z2621⟩⟩,⟨⟨Z541,Z3780,Z7657,Z541⟩,⟨Z1196,Z5057,Z1196,Z1196⟩,⟨Z2008,(R Z5833 u120 120),Z2008,Z2008⟩,⟨(R u53 Z2759 53),Z6904,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z706,(R Z4138 u96 96),Z706,Z706⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5246 u96 96),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2189,Z6129,Z2189,Z2189⟩,⟨(R u57 Z3011 57),Z7046,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 (R u117 Z3149 117) 121),Z7108,(R u1 Z15 1)⟩,⟨Z731,Z4230,Z731,Z731⟩,⟨Z1470,Z5330,Z1470,Z1470⟩,⟨Z2230,Z6238,Z2230,Z2230⟩⟩,⟨⟨(R u65 Z207 65),Z3422,Z7254,(R u65 Z207 65)⟩,⟨Z940,Z4600,Z940,Z940⟩,⟨Z1617,(R Z5577 u120 120),Z1617,Z1617⟩,⟨Z2441,Z6482,Z2441,Z2441⟩⟩,⟨⟨Z384,Z3635,Z7454,Z384⟩,⟨Z1118,Z4950,Z1118,Z1118⟩,⟨(R u4 Z1837 4),(R Z5694 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2680,Z6746,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z592 68),Z3833,Z7757,(R u68 Z592 68)⟩,⟨(R u57 Z1254 57),(R Z5117 u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2035 48),Z5966,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u53 Z2820 53),Z6929,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 (R u48 Z3267 48) 64),Z7161,(R u65 Z33 65)⟩,⟨Z747,(R Z4299 u120 120),Z747,Z747⟩,⟨Z1502,(R Z5359 u120 120),Z1502,Z1502⟩,⟨(R (R Z2289 u100 100) u112 112),Z6294,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩⟩,⟨⟨(R u78 Z262 78),Z3472,Z7300,(R u78 Z262 78)⟩,⟨(R u4 Z984 4),Z4646,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1694 65),(R Z5602 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6542,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨Z450,Z3683,Z7502,Z450⟩,⟨Z1153,Z4996,Z1153,Z1153⟩,⟨Z1919,Z5746,Z1919,Z1919⟩,⟨(R u53 Z2724 53),Z6782,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3881,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1310,(R Z5144 u120 120),Z1310,Z1310⟩,⟨(R u121 Z2112 121),Z6022,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2882,Z6953,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3321,Z7190,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u48 Z777 48),Z4418,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u78 Z1545 78),Z5395,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u110 Z2380 110),Z6350,(R u110 Z2380 110),(R u110 Z2380 110)⟩⟩,⟨⟨Z311,Z3530,Z7356,Z311⟩,⟨(R u53 Z1027 53),(R Z4715 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1744,(R Z5623 u96 96),Z1744,Z1744⟩,⟨Z2576,Z6622,Z2576,Z2576⟩⟩,⟨⟨Z515,Z3732,Z7637,Z515⟩,⟨Z1179,Z5030,Z1179,Z1179⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨(R u117 Z2747 117),Z6843,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4086,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u91 Z1370 91),(R Z5231 u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2162 u46 46),Z6082,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2944 121),Z7007,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3375,Z7221,(R u68 Z162 68)⟩,⟨Z885,(R Z4464 u96 96),Z885,Z885⟩,⟨(R u91 Z1592 91),(R Z5518 u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u48 Z2408 48),Z6422,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u4 Z345 4),Z3585,Z7425,(R u4 Z345 4)⟩,⟨Z1088,Z4911,Z1088,Z1088⟩,⟨Z1803,(R Z5646 u96 96),Z1803,Z1803⟩,⟨Z2639,Z6714,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z554 4),Z3789,Z7667,(R u4 Z554 4)⟩,⟨Z1203,Z5064,Z1203,Z1203⟩,⟨Z2013,Z5854,Z2013,Z2013⟩,⟨(R u53 Z2763 53),Z6908,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z710,Z4166,Z710,Z710⟩,⟨Z1409,(R Z5264 u120 120),Z1409,Z1409⟩,⟨Z2196,Z6142,Z2196,Z2196⟩,⟨(R u64 Z3069 64),Z7056,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3206 u122 122) u128 128),Z7113,(R u65 Z21 65)⟩,⟨Z735,Z4244,Z735,Z735⟩,⟨Z1474,(R Z5340 u96 96),Z1474,Z1474⟩,⟨(R Z2239 u123 123),Z6253,(R Z2239 u123 123),(R Z2239 u123 123)⟩⟩,⟨⟨(R u65 Z214 65),Z3428,Z7267,(R u65 Z214 65)⟩,⟨(R u91 Z948 91),Z4609,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u64 Z1621 64),(R Z5587 u96 96),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2445,Z6494,Z2445,Z2445⟩⟩,⟨⟨(R u1 Z398 1),Z3642,Z7466,(R u1 Z398 1)⟩,⟨Z1123,(R Z4979 u96 96),Z1123,Z1123⟩,⟨(R u53 Z1881 53),(R Z5702 u120 120),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2691,Z6756,Z2691,Z2691⟩⟩,⟨⟨Z615,Z3840,Z7780,Z615⟩,⟨(R u121 Z1271 121),(R Z5122 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2047 48),Z5978,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u117 Z2844 117),Z6934,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 (R u48 Z3274 48) 64),Z7174,(R u4 (R u1 Z37 1) 4)⟩,⟨Z751,(R Z4372 u96 96),Z751,Z751⟩,⟨Z1509,(R Z5369 u120 120),Z1509,Z1509⟩,⟨(R (R Z2294 u100 100) u112 112),Z6306,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩⟩,⟨⟨Z277,Z3489,Z7305,Z277⟩,⟨(R u4 Z990 4),(R Z4678 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1712,(R Z5607 u96 96),Z1712,Z1712⟩,⟨(R u48 (R Z2476 u46 46) 48),Z6557,(R u48 (R Z2476 u46 46) 48),(R u48 (R Z2476 u46 46) 48)⟩⟩,⟨⟨Z464,Z3707,Z7516,Z464⟩,⟨Z1160,Z5007,Z1160,Z1160⟩,⟨(R Z1948 u46 46),(R Z5757 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2732 53),Z6788,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z641,Z3886,Z641,Z641⟩,⟨Z1316,(R Z5161 u120 120),Z1316,Z1316⟩,⟨(R u121 Z2121 121),Z6042,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),Z6976,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3337,Z7194,(R u4 Z145 4)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4428 u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1555,(R Z5408 u120 120),Z1555,Z1555⟩,⟨(R u110 Z2391 110),Z6362,(R u110 Z2391 110),(R u110 Z2391 110)⟩⟩,⟨⟨Z323,Z3543,Z7383,Z323⟩,⟨(R u117 Z1056 117),(R Z4719 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1762 u100 100),(R (R Z5628 u96 96) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2599,Z6642,Z2599,Z2599⟩⟩,⟨⟨Z520,Z3738,Z7644,Z520⟩,⟨Z1183,Z5044,Z1183,Z1183⟩,⟨Z1986,(R Z5811 u120 120),Z1986,Z1986⟩,⟨(R u117 Z2751 117),Z6885,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4108 u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 Z1378 91),(R Z5236 u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 Z2167 110),Z6110,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u57 Z2950 57),Z7025,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3382,Z7230,(R u68 Z168 68)⟩,⟨Z895,(R Z4500 u120 120),Z895,Z895⟩,⟨(R u91 Z1597 91),(R Z5528 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2412,Z6442,Z2412,Z2412⟩⟩,⟨⟨(R u4 Z352 4),Z3591,Z7429,(R u4 Z352 4)⟩,⟨Z1098,(R Z4924 u96 96),Z1098,Z1098⟩,⟨(R Z1814 u100 100),(R Z5650 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2660 u123 123),Z6720,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z561 4),Z3799,Z7675,(R u4 Z561 4)⟩,⟨Z1209,Z5072,Z1209,Z1209⟩,⟨Z2021,Z5860,Z2021,Z2021⟩,⟨(R u117 Z2787 117),Z6912,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z714,Z4182,Z714,Z714⟩,⟨Z1420,(R Z5281 u120 120),Z1420,Z1420⟩,⟨Z2208,Z6164,Z2208,Z2208⟩,⟨Z3098,Z7069,Z3098,Z3098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 (R u53 Z3110 53) 57),Z7079,(R u1 Z6 1)⟩,⟨Z719,Z4198,Z719,Z719⟩,⟨Z1435,(R Z5299 u120 120),Z1435,Z1435⟩,⟨Z2217,Z6202,Z2217,Z2217⟩⟩,⟨⟨(R u1 Z176 1),Z3390,Z7236,(R u1 Z176 1)⟩,⟨Z911,(R Z4540 u120 120),Z911,Z911⟩,⟨Z1609,Z5550,Z1609,Z1609⟩,⟨Z2417,Z6462,Z2417,Z2417⟩⟩,⟨⟨(R u68 Z367 68),Z3603,Z7441,(R u68 Z367 68)⟩,⟨Z1107,Z4938,Z1107,Z1107⟩,⟨(R u4 Z1825 4),(R Z5659 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,Z6733,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z580 68),Z3808,Z7720,(R u68 Z580 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5084 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2026,(R Z5870 u120 120),Z2026,Z2026⟩,⟨(R u53 Z2807 53),Z6919,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3257,Z7131,(R u65 Z26 65)⟩,⟨Z740,Z4266,Z740,Z740⟩,⟨Z1495,(R Z5346 u96 96),Z1495,Z1495⟩,⟨Z2245,Z6266,Z2245,Z2245⟩⟩,⟨⟨Z244,Z3462,Z7285,Z244⟩,⟨Z966,Z4626,Z966,Z966⟩,⟨(R u64 Z1626 64),(R Z5593 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2451 u112 112),Z6526,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u65 Z424 65),Z3651,Z7476,(R u65 Z424 65)⟩,⟨Z1128,(R Z4985 u96 96),Z1128,Z1128⟩,⟨(R u117 Z1905 117),Z5719,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6764,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u78 Z626 78),Z3868,Z7809,(R u78 Z626 78)⟩,⟨(R u121 Z1280 121),Z5127,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z5994,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z2865,Z6939,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 (R u48 Z3280 48) 64),Z7180,(R u68 (R u65 Z64 65) 68)⟩,⟨Z756,Z4398,Z756,Z756⟩,⟨(R Z1526 u14 14),(R Z5378 u120 120),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R Z2320 u46 46),Z6320,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z302,Z3498,Z7334,Z302⟩,⟨(R u68 Z1008 68),(R Z4693 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1729,(R Z5614 u96 96),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6578,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z478 78),Z3718,Z7564,(R u78 Z478 78)⟩,⟨Z1165,Z5018,Z1165,Z1165⟩,⟨(R u110 Z1961 110),(R Z5779 u120 120),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2739 117),Z6822,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4058,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1336 u122 122),(R Z5179 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2131,Z6058,Z2131,Z2131⟩,⟨(R u57 Z2928 57),Z6989,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3353,Z7200,(R u4 Z154 4)⟩,⟨(R u65 Z845 65),(R (R Z4453 u96 96) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1563,(R Z5509 u96 96),Z1563,Z1563⟩,⟨Z2401,Z6390,Z2401,Z2401⟩⟩,⟨⟨Z332,Z3563,Z7400,Z332⟩,⟨(R u117 Z1065 117),Z4730,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1782,(R (R Z5639 u96 96) u120 120),Z1782,Z1782⟩,⟨(R Z2611 u122 122),Z6662,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z532,Z3763,Z7650,Z532⟩,⟨Z1190,(R Z5053 u120 120),Z1190,Z1190⟩,⟨Z2003,Z5825,Z2003,Z2003⟩,⟨(R u53 Z2756 53),Z6901,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4122,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5243 u96 96) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2177,Z6124,Z2177,Z2177⟩,⟨(R u57 Z2956 57),Z7038,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 (R u117 Z3136 117) 121),Z7089,(R u1 Z12 1)⟩,⟨Z724,Z4206,Z724,Z724⟩,⟨Z1455,(R Z5308 u120 120),Z1455,Z1455⟩,⟨Z2224,Z6222,Z2224,Z2224⟩⟩,⟨⟨Z199,Z3417,Z7246,Z199⟩,⟨Z916,Z4569,Z916,Z916⟩,⟨Z1614,Z5572,Z1614,Z1614⟩,⟨Z2438,Z6471,Z2438,Z2438⟩⟩,⟨⟨(R u68 Z377 68),Z3621,Z7448,(R u68 Z377 68)⟩,⟨Z1115,Z4944,Z1115,Z1115⟩,⟨(R u4 Z1833 4),Z5678,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2671,Z6737,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z587 68),Z3827,Z7743,(R u68 Z587 68)⟩,⟨(R u57 Z1242 57),Z5113,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨(R u53 Z2817 53),Z6924,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3261 u128 128),Z7156,(R u65 Z30 65)⟩,⟨Z744,Z4290,Z744,Z744⟩,⟨Z1499,(R Z5350 u96 96),Z1499,Z1499⟩,⟨Z2271,Z6282,Z2271,Z2271⟩⟩,⟨⟨(R Z253 u14 14),Z3469,Z7296,(R Z253 u14 14)⟩,⟨(R u4 Z978 4),(R Z4636 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1680,(R Z5597 u96 96),Z1680,Z1680⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6537,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u65 Z431 65),Z3677,Z7486,(R u65 Z431 65)⟩,⟨Z1137,(R Z4989 u96 96),Z1137,Z1137⟩,⟨(R u117 Z1913 117),(R Z5728 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R Z2718 u100 100) u120 120),Z6779,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩⟩,⟨⟨(R u78 Z631 78),Z3877,Z7834,(R u78 Z631 78)⟩,⟨Z1300,(R Z5134 u120 120),Z1300,Z1300⟩,⟨(R u57 Z2089 57),Z6010,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2877 64),Z6944,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 (R u48 Z3284 48) 64),Z7186,(R u4 (R u1 Z91 1) 4)⟩,⟨Z766,Z4412,Z766,Z766⟩,⟨(R u78 Z1534 78),Z5387,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u110 Z2328 110),Z6326,(R u110 Z2328 110),(R u110 Z2328 110)⟩⟩,⟨⟨Z307,Z3505,Z7341,Z307⟩,⟨(R u68 Z1015 68),Z4708,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1737,(R Z5620 u96 96),Z1737,Z1737⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6606,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z500,Z3725,Z7621,Z500⟩,⟨Z1176,(R Z5025 u120 120),Z1176,Z1176⟩,⟨Z1966,Z5787,Z1966,Z1966⟩,⟨(R u117 Z2743 117),Z6833,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4074,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R Z1340 u122 122),(R Z5195 u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2158 u46 46),Z6070,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2941 121),Z6999,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3366,Z7215,(R u4 Z158 4)⟩,⟨Z873,(R Z4458 u96 96),Z873,Z873⟩,⟨Z1573,(R Z5515 u96 96),Z1573,Z1573⟩,⟨(R u48 Z2405 48),Z6409,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u4 Z339 4),Z3581,Z7417,(R u4 Z339 4)⟩,⟨Z1076,Z4907,Z1076,Z1076⟩,⟨Z1790,(R (R Z5643 u96 96) u120 120),Z1790,Z1790⟩,⟨Z2622,Z6682,Z2622,Z2622⟩⟩,⟨⟨Z546,Z3782,Z7660,Z546⟩,⟨Z1197,Z5059,Z1197,Z1197⟩,⟨Z2010,(R Z5834 u120 120),Z2010,Z2010⟩,⟨(R u53 Z2760 53),Z6905,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z707,Z4142,Z707,Z707⟩,⟨Z1394,Z5247,Z1394,Z1394⟩,⟨Z2190,Z6130,Z2190,Z2190⟩,⟨(R u57 Z3013 57),Z7047,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3158,Z7110,(R u1 Z17 1)⟩,⟨Z732,(R Z4238 u120 120),Z732,Z732⟩,⟨Z1471,Z5334,Z1471,Z1471⟩,⟨Z2233,Z6242,Z2233,Z2233⟩⟩,⟨⟨(R u65 Z208 65),Z3424,Z7255,(R u65 Z208 65)⟩,⟨(R Z941 u27 27),Z4604,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1618,(R Z5581 u120 120),Z1618,Z1618⟩,⟨Z2442,Z6484,Z2442,Z2442⟩⟩,⟨⟨Z387,Z3637,Z7455,Z387⟩,⟨Z1119,(R Z4966 u96 96),Z1119,Z1119⟩,⟨(R u4 Z1838 4),Z5697,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2681,Z6748,Z2681,Z2681⟩⟩,⟨⟨Z595,Z3835,Z7770,Z595⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5118 u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u48 Z2038 48),Z5970,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2821 53),Z6930,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3269 64),Z7165,(R u65 Z34 65)⟩,⟨Z748,Z4302,Z748,Z748⟩,⟨Z1504,Z5361,Z1504,Z1504⟩,⟨(R (R Z2290 u100 100) u112 112),Z6298,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩⟩,⟨⟨Z264,Z3477,Z7301,Z264⟩,⟨(R u4 Z986 4),Z4673,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1700 65),(R (R Z5604 u96 96) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2472 48),Z6545,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z456,Z3684,Z7504,Z456⟩,⟨Z1155,(R Z4998 u120 120),Z1155,Z1155⟩,⟨Z1924,(R Z5747 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2725 53),Z6783,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3882,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1311,Z5148,Z1311,Z1311⟩,⟨(R u121 Z2115 121),Z6030,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2916 57),Z6972,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3323,Z7191,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u48 Z778 48),(R Z4422 u96 96),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u78 Z1546 78),(R Z5404 u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u110 (R u78 Z2381 78) 110),Z6354,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩⟩,⟨⟨Z317,Z3531,Z7364,Z317⟩,⟨(R u53 Z1032 53),(R Z4716 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1755,(R Z5624 u96 96),Z1755,Z1755⟩,⟨Z2581,Z6624,Z2581,Z2581⟩⟩,⟨⟨(R Z517 u27 27),Z3733,Z7640,(R Z517 u27 27)⟩,⟨Z1180,(R Z5032 u120 120),Z1180,Z1180⟩,⟨Z1977,(R Z5803 u120 120),Z1977,Z1977⟩,⟨(R u117 Z2748 117),Z6872,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z689 78),Z4090,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1372 91),Z5233,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u110 Z2163 110),Z6090,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7014,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3376,Z7227,(R u68 Z164 68)⟩,⟨Z887,(R Z4466 u96 96),Z887,Z887⟩,⟨Z1594,(R Z5519 u96 96),Z1594,Z1594⟩,⟨(R u48 Z2409 48),Z6426,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u4 Z346 4),Z3586,Z7426,(R u4 Z346 4)⟩,⟨Z1090,Z4913,Z1090,Z1090⟩,⟨Z1805,(R (R Z5647 u96 96) u120 120),Z1805,Z1805⟩,⟨Z2645,Z6716,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z555 4),Z3791,Z7670,(R u4 Z555 4)⟩,⟨Z1205,Z5065,Z1205,Z1205⟩,⟨Z2014,(R Z5857 u120 120),Z2014,Z2014⟩,⟨(R u117 Z2784 117),Z6909,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z711,Z4169,Z711,Z711⟩,⟨(R Z1415 u27 27),Z5267,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2198,Z6146,Z2198,Z2198⟩,⟨(R u64 Z3070 64),Z7061,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,Z7115,(R u65 Z22 65)⟩,⟨Z736,Z4248,Z736,Z736⟩,⟨Z1475,(R Z5341 u96 96),Z1475,Z1475⟩,⟨(R Z2240 u123 123),Z6254,(R Z2240 u123 123),(R Z2240 u123 123)⟩⟩,⟨⟨(R u65 Z218 65),Z3430,Z7272,(R u65 Z218 65)⟩,⟨(R u91 Z954 91),Z4610,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u64 Z1622 64),(R Z5588 u96 96),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2446,Z6498,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z415 65),Z3644,Z7468,(R u65 Z415 65)⟩,⟨Z1124,(R Z4980 u96 96),Z1124,Z1124⟩,⟨(R u53 Z1885 53),(R Z5703 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2692,Z6757,Z2692,Z2692⟩⟩,⟨⟨Z618,Z3841,Z7784,Z618⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5123 u96 96) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2060,Z5982,Z2060,Z2060⟩,⟨(R u117 Z2845 117),Z6935,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 Z3275 64),Z7175,(R u4 (R u1 Z38 1) 4)⟩,⟨Z752,Z4374,Z752,Z752⟩,⟨Z1511,Z5371,Z1511,Z1511⟩,⟨Z2295,Z6308,Z2295,Z2295⟩⟩,⟨⟨Z281,Z3491,Z7308,Z281⟩,⟨(R u68 Z999 68),(R Z4680 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1718,(R Z5608 u96 96),Z1718,Z1718⟩,⟨Z2507,Z6558,Z2507,Z2507⟩⟩,⟨⟨(R Z465 u14 14),Z3710,Z7525,(R Z465 u14 14)⟩,⟨Z1161,(R Z5008 u120 120),Z1161,Z1161⟩,⟨(R Z1949 u46 46),(R Z5764 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2735 53),Z6791,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z644,(R Z3923 u96 96),Z644,Z644⟩,⟨Z1319,Z5164,Z1319,Z1319⟩,⟨(R u121 Z2123 121),Z6046,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),Z6979,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3339,Z7195,(R u4 Z149 4)⟩,⟨(R u1 Z814 1),(R Z4436 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1556,Z5410,Z1556,Z1556⟩,⟨(R u110 (R u78 Z2392 78) 110),Z6366,(R u110 (R u78 Z2392 78) 110),(R u110 (R u78 Z2392 78) 110)⟩⟩,⟨⟨Z327,Z3546,Z7385,Z327⟩,⟨(R u117 Z1058 117),(R Z4720 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1764 u100 100),(R Z5629 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2602,Z6646,Z2602,Z2602⟩⟩,⟨⟨Z523,Z3739,Z7645,Z523⟩,⟨Z1184,Z5046,Z1184,Z1184⟩,⟨Z1995,(R Z5812 u120 120),Z1995,Z1995⟩,⟨(R u117 Z2752 117),Z6886,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4110,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u91 Z1379 91),(R Z5237 u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2169 110),Z6112,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u57 Z2952 57),Z7028,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3384,Z7231,(R u68 Z169 68)⟩,⟨Z899,Z4509,Z899,Z899⟩,⟨(R u91 Z1598 91),Z5531,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2413,Z6450,Z2413,Z2413⟩⟩,⟨⟨(R u4 Z353 4),Z3593,Z7431,(R u4 Z353 4)⟩,⟨Z1101,Z4925,Z1101,Z1101⟩,⟨(R Z1815 u100 100),(R Z5651 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2661 u123 123),Z6721,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z563 4),Z3800,Z7676,(R u4 Z563 4)⟩,⟨Z1211,Z5074,Z1211,Z1211⟩,⟨Z2022,(R Z5864 u120 120),Z2022,Z2022⟩,⟨(R u117 Z2788 117),Z6914,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z715,Z4185,Z715,Z715⟩,⟨(R u91 Z1423 91),Z5284,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2210,Z6170,Z2210,Z2210⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z7070,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 (R u53 Z3116 53) 57),Z7080,(R u1 Z8 1)⟩,⟨Z720,Z4200,Z720,Z720⟩,⟨(R Z1446 u96 96),(R Z5303 u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2219,Z6206,Z2219,Z2219⟩⟩,⟨⟨(R u1 Z180 1),Z3412,Z7238,(R u1 Z180 1)⟩,⟨Z913,Z4542,Z913,Z913⟩,⟨Z1611,(R Z5555 u120 120),Z1611,Z1611⟩,⟨Z2418,Z6466,Z2418,Z2418⟩⟩,⟨⟨(R u68 Z371 68),Z3613,Z7442,(R u68 Z371 68)⟩,⟨Z1108,(R Z4939 u96 96),Z1108,Z1108⟩,⟨(R u4 Z1827 4),Z5661,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2668,Z6734,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z581 68),Z3809,Z7725,(R u68 Z581 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5086,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2027,(R Z5871 u120 120),Z2027,Z2027⟩,⟨(R u53 Z2808 53),Z6920,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3258 u123 123) u128 128),Z7135,(R u65 Z27 65)⟩,⟨Z741,Z4270,Z741,Z741⟩,⟨Z1496,(R Z5347 u96 96),Z1496,Z1496⟩,⟨(R u48 Z2248 48),Z6268,(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨(R Z249 u14 14),Z3464,Z7290,(R Z249 u14 14)⟩,⟨Z970,Z4628,Z970,Z970⟩,⟨Z1627,(R (R Z5594 u96 96) u120 120),Z1627,Z1627⟩,⟨(R u48 Z2459 48),Z6528,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u65 Z427 65),Z3671,Z7477,(R u65 Z427 65)⟩,⟨Z1129,(R Z4986 u96 96),Z1129,Z1129⟩,⟨(R u117 Z1907 117),(R Z5721 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2715 u100 100) u120 120),Z6767,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u78 Z627 78),Z3873,Z7815,(R u78 Z627 78)⟩,⟨Z1288,Z5128,Z1288,Z1288⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z5998,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u64 Z2873 64),Z6940,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 (R u48 Z3281 48) 64),Z7181,(R u68 (R u65 Z65 65) 68)⟩,⟨Z757,(R Z4405 u120 120),Z757,Z757⟩,⟨Z1531,Z5379,Z1531,Z1531⟩,⟨Z2321,Z6322,Z2321,Z2321⟩⟩,⟨⟨Z303,Z3500,Z7335,Z303⟩,⟨(R u68 Z1010 68),(R Z4696 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1734,(R Z5615 u96 96),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6590,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z485 78),Z3719,Z7568,(R u78 Z485 78)⟩,⟨Z1169,Z5020,Z1169,Z1169⟩,⟨Z1963,(R Z5783 u120 120),Z1963,Z1963⟩,⟨(R u117 Z2740 117),Z6823,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z681 78),Z4066,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1337 u122 122),(R Z5188 u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2136,Z6061,Z2136,Z2136⟩,⟨(R u57 Z2929 57),Z6993,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3355,Z7203,(R u4 Z155 4)⟩,⟨(R u65 Z854 65),(R (R Z4454 u96 96) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1567,(R Z5511 u96 96),Z1567,Z1567⟩,⟨(R u48 Z2402 48),Z6392,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z333,Z3566,Z7405,Z333⟩,⟨(R u117 Z1067 117),Z4732,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1787,(R Z5640 u96 96),Z1787,Z1787⟩,⟨Z2613,Z6666,Z2613,Z2613⟩⟩,⟨⟨(R u91 Z535 91),Z3775,Z7653,(R u91 Z535 91)⟩,⟨Z1191,Z5054,Z1191,Z1191⟩,⟨Z2005,(R Z5828 u120 120),Z2005,Z2005⟩,⟨(R u53 Z2757 53),Z6902,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z699 78),Z4126,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5244 u96 96),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u110 Z2180 110),Z6126,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u57 Z3002 57),Z7041,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 (R u117 Z3142 117) 121),Z7105,(R u1 Z13 1)⟩,⟨Z728,Z4218,Z728,Z728⟩,⟨Z1461,(R Z5309 u120 120),Z1461,Z1461⟩,⟨Z2226,Z6226,Z2226,Z2226⟩⟩,⟨⟨(R u65 Z202 65),Z3418,Z7251,(R u65 Z202 65)⟩,⟨Z917,(R Z4576 u120 120),Z917,Z917⟩,⟨(R u64 Z1615 64),(R Z5573 u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2439,Z6472,Z2439,Z2439⟩⟩,⟨⟨(R u68 Z378 68),Z3632,Z7450,(R u68 Z378 68)⟩,⟨Z1116,Z4946,Z1116,Z1116⟩,⟨(R u4 Z1834 4),(R Z5683 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2677,Z6740,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z589 68),Z3829,Z7754,(R u68 Z589 68)⟩,⟨(R u57 Z1245 57),(R Z5115 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 Z2032 48),Z5958,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2818 53),Z6925,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3263 u123 123),Z7158,(R u65 Z31 65)⟩,⟨Z745,Z4293,Z745,Z745⟩,⟨Z1500,(R Z5351 u96 96),Z1500,Z1500⟩,⟨Z2278,Z6284,Z2278,Z2278⟩⟩,⟨⟨(R Z254 u14 14),Z3470,Z7298,(R Z254 u14 14)⟩,⟨(R u4 Z980 4),Z4638,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1689 65),(R Z5598 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2463 48),Z6538,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z436,Z3680,Z7495,Z436⟩,⟨Z1146,(R Z4990 u96 96),Z1146,Z1146⟩,⟨(R u117 Z1914 117),(R Z5739 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),Z6780,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3878,Z7840,(R u78 Z632 78)⟩,⟨Z1302,Z5136,Z1302,Z1302⟩,⟨(R u57 Z2095 57),Z6018,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,Z6947,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3317,Z7188,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u48 Z767 48),Z4414,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u78 Z1536 78),Z5388,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2334,Z6330,Z2334,Z2334⟩⟩,⟨⟨Z309,Z3506,Z7347,Z309⟩,⟨(R u68 Z1016 68),(R Z4713 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1738,(R (R Z5621 u96 96) u120 120),Z1738,Z1738⟩,⟨Z2560,Z6610,Z2560,Z2560⟩⟩,⟨⟨Z506,Z3726,Z7630,Z506⟩,⟨Z1177,Z5026,Z1177,Z1177⟩,⟨(R u110 Z1967 110),Z5788,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u117 Z2744 117),Z6840,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z686 78),Z4078,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1368 91),(R Z5204 u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2159 u46 46),Z6074,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2942 121),Z7002,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3372,Z7216,(R u68 Z160 68)⟩,⟨Z879,(R Z4460 u96 96),Z879,Z879⟩,⟨(R u91 Z1590 91),(R Z5516 u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u48 Z2406 48),Z6410,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u4 Z340 4),Z3582,Z7423,(R u4 Z340 4)⟩,⟨Z1082,(R Z4908 u96 96),Z1082,Z1082⟩,⟨Z1791,(R Z5644 u96 96),Z1791,Z1791⟩,⟨Z2623,Z6702,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z548 4),Z3786,Z7661,(R u4 Z548 4)⟩,⟨Z1198,(R Z5060 u96 96),Z1198,Z1198⟩,⟨Z2011,Z5836,Z2011,Z2011⟩,⟨(R u53 Z2761 53),Z6906,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z708,Z4150,Z708,Z708⟩,⟨Z1406,(R Z5254 u120 120),Z1406,Z1406⟩,⟨Z2194,Z6134,Z2194,Z2194⟩,⟨Z3052,Z7051,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3183 u46 46),Z7111,(R u1 Z18 1)⟩,⟨Z733,(R Z4240 u120 120),Z733,Z733⟩,⟨Z1472,(R Z5336 u120 120),Z1472,Z1472⟩,⟨(R Z2236 u123 123),Z6248,(R Z2236 u123 123),(R Z2236 u123 123)⟩⟩,⟨⟨(R u65 Z212 65),Z3425,Z7265,(R u65 Z212 65)⟩,⟨(R Z942 u27 27),(R Z4606 u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u64 Z1619 64),(R Z5582 u120 120),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2443,Z6486,Z2443,Z2443⟩⟩,⟨⟨(R u1 Z389 1),Z3639,Z7461,(R u1 Z389 1)⟩,⟨Z1120,(R Z4975 u120 120),Z1120,Z1120⟩,⟨(R u53 Z1874 53),(R Z5698 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2689,Z6749,Z2689,Z2689⟩⟩,⟨⟨Z599,Z3837,Z7774,Z599⟩,⟨(R u121 Z1268 121),(R Z5119 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2042,Z5972,Z2042,Z2042⟩,⟨(R u53 Z2822 53),Z6932,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R u48 Z3270 48) 64),Z7170,Z35⟩,⟨Z749,Z4310,Z749,Z749⟩,⟨Z1505,Z5362,Z1505,Z1505⟩,⟨(R Z2292 u100 100),Z6302,(R Z2292 u100 100),(R Z2292 u100 100)⟩⟩,⟨⟨(R u78 Z268 78),Z3481,Z7302,(R u78 Z268 78)⟩,⟨(R u4 Z987 4),Z4674,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1703 65),(R Z5605 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6546,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R Z461 u14 14),Z3686,Z7506,(R Z461 u14 14)⟩,⟨Z1157,Z4999,Z1157,Z1157⟩,⟨Z1937,(R Z5748 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2728 53),Z6785,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z638,Z3884,Z638,Z638⟩,⟨Z1313,(R Z5153 u120 120),Z1313,Z1313⟩,⟨(R u121 Z2117 121),Z6034,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2917 57),Z6974,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3325,Z7192,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z779 u14 14),(R Z4424 u96 96),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1548 u96 96),Z5406,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6358,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩⟩,⟨⟨Z321,Z3540,Z7367,Z321⟩,⟨(R u53 Z1038 53),(R Z4717 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1760 u100 100),(R Z5626 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2582,Z6630,Z2582,Z2582⟩⟩,⟨⟨(R Z518 u27 27),Z3735,Z7641,(R Z518 u27 27)⟩,⟨Z1181,Z5042,Z1181,Z1181⟩,⟨Z1982,Z5804,Z1982,Z1982⟩,⟨(R u117 Z2749 117),Z6881,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z690 78),Z4098,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u91 Z1373 91),Z5234,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2164,Z6094,Z2164,Z2164⟩,⟨(R u57 Z2948 57),Z7020,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3378,Z7228,(R u68 Z165 68)⟩,⟨Z888,(R Z4468 u96 96),Z888,Z888⟩,⟨Z1595,(R Z5520 u96 96),Z1595,Z1595⟩,⟨(R u48 Z2410 48),Z6430,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u4 Z347 4),Z3587,Z7427,(R u4 Z347 4)⟩,⟨Z1091,(R Z4917 u120 120),Z1091,Z1091⟩,⟨Z1808,(R (R Z5648 u96 96) u120 120),Z1808,Z1808⟩,⟨Z2646,Z6717,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z557 4),Z3793,Z7671,(R u4 Z557 4)⟩,⟨Z1207,(R Z5069 u120 120),Z1207,Z1207⟩,⟨Z2016,(R Z5858 u120 120),Z2016,Z2016⟩,⟨(R u117 Z2785 117),Z6910,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z712,(R Z4174 u120 120),Z712,Z712⟩,⟨(R Z1418 u27 27),(R Z5273 u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2204,Z6158,Z2204,Z2204⟩,⟨(R u64 Z3071 64),Z7062,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3221 64),Z7116,(R u65 Z23 65)⟩,⟨Z737,Z4258,Z737,Z737⟩,⟨Z1476,(R Z5342 u96 96),Z1476,Z1476⟩,⟨(R Z2241 u123 123),Z6258,(R Z2241 u123 123),(R Z2241 u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3441,Z7280,(R u65 Z219 65)⟩,⟨Z956,Z4612,Z956,Z956⟩,⟨Z1623,(R Z5589 u96 96),Z1623,Z1623⟩,⟨Z2447,Z6502,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z418 65),Z3645,Z7471,(R u65 Z418 65)⟩,⟨Z1125,(R Z4981 u96 96),Z1125,Z1125⟩,⟨(R u53 Z1891 53),(R Z5704 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2694,Z6758,Z2694,Z2694⟩⟩,⟨⟨Z619,Z3854,Z7785,Z619⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5124 u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z5986,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u117 Z2846 117),Z6936,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 (R u48 Z3276 48) 64),Z7176,(R u4 (R u1 Z39 1) 4)⟩,⟨Z753,Z4378,Z753,Z753⟩,⟨Z1513,Z5373,Z1513,Z1513⟩,⟨(R Z2316 u46 46),Z6309,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨Z289,Z3493,Z7314,Z289⟩,⟨(R u68 Z1002 68),Z4682,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1720,(R Z5609 u96 96),Z1720,Z1720⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6561,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z466 u14 14),Z3712,Z7533,(R Z466 u14 14)⟩,⟨Z1162,Z5011,Z1162,Z1162⟩,⟨(R u110 Z1952 110),Z5767,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2736 53),Z6800,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z645,Z3963,Z645,Z645⟩,⟨Z1322,(R Z5168 u120 120),Z1322,Z1322⟩,⟨(R u121 Z2125 121),Z6050,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z6980,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3341,Z7196,(R u4 Z150 4)⟩,⟨Z833,(R Z4438 u96 96),Z833,Z833⟩,⟨Z1557,(R Z5412 u120 120),Z1557,Z1557⟩,⟨(R u110 (R u78 Z2393 78) 110),Z6370,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩⟩,⟨⟨Z328,Z3547,Z7386,Z328⟩,⟨(R u117 Z1059 117),Z4724,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1765,(R Z5630 u96 96),Z1765,Z1765⟩,⟨(R Z2607 u122 122),Z6648,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u91 Z525 91),Z3741,Z7646,(R u91 Z525 91)⟩,⟨Z1186,(R Z5047 u120 120),Z1186,Z1186⟩,⟨Z1998,(R Z5813 u120 120),Z1998,Z1998⟩,⟨Z2753,Z6889,Z2753,Z2753⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4114,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u91 Z1381 91),(R Z5238 u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2171,Z6114,Z2171,Z2171⟩,⟨(R u57 Z2953 57),Z7029,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3385,Z7232,(R u68 Z171 68)⟩,⟨Z903,Z4510,Z903,Z903⟩,⟨Z1599,(R Z5538 u120 120),Z1599,Z1599⟩,⟨Z2414,Z6453,Z2414,Z2414⟩⟩,⟨⟨(R u68 Z361 68),Z3594,Z7432,(R u68 Z361 68)⟩,⟨Z1102,(R Z4933 u120 120),Z1102,Z1102⟩,⟨(R Z1816 u100 100),(R Z5652 u96 96),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2663 u123 123),Z6725,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u4 Z564 4),Z3801,Z7685,(R u4 Z564 4)⟩,⟨(R Z1229 u96 96),(R Z5075 u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2023,(R Z5865 u120 120),Z2023,Z2023⟩,⟨(R u117 Z2789 117),Z6915,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z716,Z4186,Z716,Z716⟩,⟨(R u91 Z1424 91),(R Z5288 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2212,Z6174,Z2212,Z2212⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z7071,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 (R u53 Z3122 53) 57),Z7083,(R u1 Z9 1)⟩,⟨Z722,(R Z4202 u96 96),Z722,Z722⟩,⟨Z1447,Z5306,Z1447,Z1447⟩,⟨Z2220,Z6210,Z2220,Z2220⟩⟩,⟨⟨(R u1 Z181 1),Z3413,Z7242,(R u1 Z181 1)⟩,⟨Z914,Z4550,Z914,Z914⟩,⟨Z1612,(R Z5562 u120 120),Z1612,Z1612⟩,⟨Z2419,Z6468,Z2419,Z2419⟩⟩,⟨⟨(R u68 Z372 68),Z3614,Z7445,(R u68 Z372 68)⟩,⟨Z1113,Z4940,Z1113,Z1113⟩,⟨(R u4 Z1828 4),(R Z5668 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2669,Z6735,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z583 68),Z3823,Z7730,(R u68 Z583 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5102 u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2028,Z5872,Z2028,Z2028⟩,⟨(R u53 Z2809 53),Z6921,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3259 u123 123) u128 128),Z7143,(R u65 Z28 65)⟩,⟨Z742,Z4274,Z742,Z742⟩,⟨Z1497,(R (R Z5348 u96 96) u120 120),Z1497,Z1497⟩,⟨(R u48 Z2254 48),Z6270,(R u48 Z2254 48),(R u48 Z2254 48)⟩⟩,⟨⟨(R Z250 u14 14),Z3465,Z7293,(R Z250 u14 14)⟩,⟨(R u4 Z973 4),Z4629,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1659,(R Z5595 u96 96),Z1659,Z1659⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6533,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u65 Z428 65),Z3674,Z7480,(R u65 Z428 65)⟩,⟨Z1134,(R (R Z4987 u96 96) u120 120),Z1134,Z1134⟩,⟨(R u117 Z1909 117),Z5723,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2716 u100 100),Z6773,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u78 Z628 78),Z3875,Z7821,(R u78 Z628 78)⟩,⟨Z1296,Z5130,Z1296,Z1296⟩,⟨Z2083,Z6002,Z2083,Z2083⟩,⟨(R u64 Z2874 64),Z6941,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 Z3282 64),Z7182,(R u4 (R u1 Z89 1) 4)⟩,⟨Z758,(R Z4408 u120 120),Z758,Z758⟩,⟨(R u78 Z1532 78),Z5381,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u110 Z2322 110),Z6324,(R u110 Z2322 110),(R u110 Z2322 110)⟩⟩,⟨⟨Z304,Z3501,Z7337,Z304⟩,⟨(R u68 Z1012 68),Z4701,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1735,(R Z5616 u96 96),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6594,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z490,Z3721,Z7582,Z490⟩,⟨Z1172,Z5021,Z1172,Z1172⟩,⟨(R u110 Z1964 110),(R Z5784 u120 120),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2741 117),Z6826,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4070 u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R Z1338 u122 122),(R Z5189 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2151,Z6062,Z2151,Z2151⟩,⟨(R u121 Z2939 121),Z6995,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3357,Z7204,(R u4 Z156 4)⟩,⟨Z859,(R (R Z4455 u96 96) u120 120),Z859,Z859⟩,⟨Z1568,(R Z5512 u96 96),Z1568,Z1568⟩,⟨(R u48 Z2403 48),Z6394,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z334,Z3568,Z7409,Z334⟩,⟨(R u117 Z1069 117),Z4904,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1788,(R Z5641 u96 96),Z1788,Z1788⟩,⟨Z2619,Z6668,Z2619,Z2619⟩⟩,⟨⟨(R u91 Z538 91),Z3778,Z7654,(R u91 Z538 91)⟩,⟨Z1195,Z5056,Z1195,Z1195⟩,⟨Z2007,(R Z5832 u120 120),Z2007,Z2007⟩,⟨(R u53 Z2758 53),Z6903,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z705,Z4127,Z705,Z705⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5245 u96 96),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2186 u122 122),Z6128,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3010 57),Z7042,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 (R u117 Z3148 117) 121),Z7107,(R u1 Z14 1)⟩,⟨Z729,Z4222,Z729,Z729⟩,⟨Z1469,(R Z5327 u96 96),Z1469,Z1469⟩,⟨Z2228,Z6234,Z2228,Z2228⟩⟩,⟨⟨(R u65 Z206 65),Z3420,Z7252,(R u65 Z206 65)⟩,⟨(R Z938 u27 27),Z4586,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u64 Z1616 64),Z5575,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2440,Z6474,Z2440,Z2440⟩⟩,⟨⟨(R u68 Z379 68),Z3633,Z7451,(R u68 Z379 68)⟩,⟨Z1117,(R Z4948 u120 120),Z1117,Z1117⟩,⟨(R u4 Z1836 4),Z5685,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2678,Z6742,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z590 68),Z3830,Z7756,(R u68 Z590 68)⟩,⟨(R u57 Z1253 57),(R Z5116 u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2033,Z5962,Z2033,Z2033⟩,⟨(R u53 Z2819 53),Z6926,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3265 64),Z7160,(R u65 Z32 65)⟩,⟨Z746,(R Z4298 u120 120),Z746,Z746⟩,⟨Z1501,Z5352,Z1501,Z1501⟩,⟨Z2284,Z6286,Z2284,Z2284⟩⟩,⟨⟨(R u78 Z256 78),Z3471,Z7299,(R u78 Z256 78)⟩,⟨(R u4 Z982 4),Z4640,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1692 65),(R Z5600 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6541,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z440,Z3682,Z7501,Z440⟩,⟨Z1151,Z4991,Z1151,Z1151⟩,⟨(R u117 Z1917 117),Z5740,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2723 53),Z6781,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3879,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1305,Z5137,Z1305,Z1305⟩,⟨(R u57 Z2102 57),Z6020,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z2879 64),Z6949,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3319,Z7189,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u48 Z768 48),Z4416,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u78 Z1543 78),(R Z5393 u120 120),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2347,Z6342,Z2347,Z2347⟩⟩,⟨⟨Z310,Z3527,Z7351,Z310⟩,⟨Z1023,(R Z4714 u120 120),Z1023,Z1023⟩,⟨Z1743,(R Z5622 u96 96),Z1743,Z1743⟩,⟨Z2572,Z6618,Z2572,Z2572⟩⟩,⟨⟨(R Z514 u27 27),Z3729,Z7633,(R Z514 u27 27)⟩,⟨Z1178,Z5028,Z1178,Z1178⟩,⟨(R u110 Z1968 110),(R Z5792 u120 120),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2745 117),Z6842,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4082,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u91 Z1369 91),(R Z5222 u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2161 u46 46),Z6078,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2943 121),Z7003,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3373,Z7220,(R u68 Z161 68)⟩,⟨Z882,(R Z4462 u96 96),Z882,Z882⟩,⟨(R u91 Z1591 91),(R (R Z5517 u96 96) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u48 Z2407 48),Z6418,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u4 Z341 4),Z3583,Z7424,(R u4 Z341 4)⟩,⟨Z1087,Z4909,Z1087,Z1087⟩,⟨Z1802,(R Z5645 u96 96),Z1802,Z1802⟩,⟨Z2634,Z6704,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z551 4),Z3787,Z7665,(R u4 Z551 4)⟩,⟨Z1202,Z5063,Z1202,Z1202⟩,⟨Z2012,(R Z5853 u120 120),Z2012,Z2012⟩,⟨(R u53 Z2762 53),Z6907,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z709,Z4158,Z709,Z709⟩,⟨Z1407,Z5263,Z1407,Z1407⟩,⟨Z2195,Z6138,Z2195,Z2195⟩,⟨Z3061,Z7053,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u110 Z3204 110),Z7112,(R u65 Z20 65)⟩,⟨Z734,Z4242,Z734,Z734⟩,⟨Z1473,Z5338,Z1473,Z1473⟩,⟨(R Z2238 u123 123),Z6250,(R Z2238 u123 123),(R Z2238 u123 123)⟩⟩,⟨⟨(R u65 Z213 65),Z3427,Z7266,(R u65 Z213 65)⟩,⟨(R Z943 u27 27),(R Z4608 u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1620,(R Z5583 u120 120),Z1620,Z1620⟩,⟨Z2444,Z6493,Z2444,Z2444⟩⟩,⟨⟨(R u1 Z392 1),Z3641,Z7462,(R u1 Z392 1)⟩,⟨Z1121,Z4977,Z1121,Z1121⟩,⟨(R u53 Z1879 53),Z5700,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2690,Z6752,Z2690,Z2690⟩⟩,⟨⟨Z612,Z3839,Z7776,Z612⟩,⟨(R u121 Z1270 121),(R Z5121 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2044 48),Z5974,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u117 Z2843 117),Z6933,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 (R u48 Z3272 48) 64),Z7173,(R u4 (R u1 Z36 1) 4)⟩,⟨Z750,(R Z4370 u96 96),Z750,Z750⟩,⟨Z1507,Z5363,Z1507,Z1507⟩,⟨(R (R Z2293 u100 100) u112 112),Z6304,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩⟩,⟨⟨(R u78 Z274 78),Z3488,Z7304,(R u78 Z274 78)⟩,⟨(R u4 Z989 4),Z4676,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1706,(R Z5606 u96 96),Z1706,Z1706⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6549,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R Z462 u14 14),Z3688,Z7512,(R Z462 u14 14)⟩,⟨Z1158,Z5001,Z1158,Z1158⟩,⟨(R Z1945 u46 46),(R Z5749 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2729 53),Z6787,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z640,Z3885,Z640,Z640⟩,⟨Z1315,Z5156,Z1315,Z1315⟩,⟨(R u121 Z2119 121),Z6038,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2918 57),Z6975,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3327,Z7193,(R u4 Z144 4)⟩,⟨(R u78 Z786 78),(R Z4426 u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1553,Z5407,Z1553,Z1553⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6361,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩⟩,⟨⟨Z322,Z3542,Z7380,Z322⟩,⟨(R u117 Z1053 117),(R Z4718 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1761 u100 100),(R Z5627 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2585,Z6634,Z2585,Z2585⟩⟩,⟨⟨(R Z519 u27 27),Z3737,Z7643,(R Z519 u27 27)⟩,⟨Z1182,(R Z5043 u120 120),Z1182,Z1182⟩,⟨Z1984,Z5810,Z1984,Z1984⟩,⟨(R u117 Z2750 117),Z6884,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4106 u120 120),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u91 Z1375 91),(R Z5235 u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2166,Z6106,Z2166,Z2166⟩,⟨(R u57 Z2949 57),Z7024,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3380,Z7229,(R u68 Z166 68)⟩,⟨Z890,Z4493,Z890,Z890⟩,⟨(R u91 Z1596 91),Z5521,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u48 Z2411 48),Z6438,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u4 Z351 4),Z3589,Z7428,(R u4 Z351 4)⟩,⟨Z1093,Z4919,Z1093,Z1093⟩,⟨(R Z1813 u100 100),(R (R Z5649 u96 96) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2649,Z6719,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z560 4),Z3794,Z7673,(R u4 Z560 4)⟩,⟨Z1208,Z5071,Z1208,Z1208⟩,⟨Z2018,(R Z5859 u120 120),Z2018,Z2018⟩,⟨(R u117 Z2786 117),Z6911,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z713,Z4178,Z713,Z713⟩,⟨(R Z1419 u27 27),Z5276,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2207,Z6162,Z2207,Z2207⟩,⟨Z3072,Z7066,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3228,Z7122,(R u65 Z24 65)⟩,⟨Z738,(R Z4262 u96 96),Z738,Z738⟩,⟨Z1485,(R Z5343 u96 96),Z1485,Z1485⟩,⟨Z2242,Z6262,Z2242,Z2242⟩⟩,⟨⟨Z225,Z3445,Z7281,Z225⟩,⟨(R u91 Z958 91),Z4616,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u64 Z1624 64),(R Z5590 u96 96),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2449 u112 112),Z6510,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u65 Z421 65),Z3647,Z7472,(R u65 Z421 65)⟩,⟨Z1126,(R Z4982 u96 96),Z1126,Z1126⟩,⟨(R u117 Z1900 117),Z5706,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2701,Z6759,Z2701,Z2701⟩⟩,⟨⟨(R Z620 u14 14),Z3861,Z7803,(R Z620 u14 14)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5125 u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2078 u100 100) u112 112),Z5989,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u117 Z2847 117),Z6937,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 Z3277 64),Z7177,(R u68 (R u65 Z62 65) 68)⟩,⟨Z754,Z4382,Z754,Z754⟩,⟨Z1515,Z5376,Z1515,Z1515⟩,⟨(R Z2318 u46 46),Z6310,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨Z295,Z3495,Z7332,Z295⟩,⟨(R u68 Z1004 68),Z4690,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1723,(R Z5611 u96 96),Z1723,Z1723⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6562,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z467 78),Z3713,Z7540,(R u78 Z467 78)⟩,⟨Z1163,Z5012,Z1163,Z1163⟩,⟨Z1954,(R Z5775 u120 120),Z1954,Z1954⟩,⟨(R u117 Z2737 117),Z6819,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z651,Z4050,Z651,Z651⟩,⟨Z1325,Z5169,Z1325,Z1325⟩,⟨(R u121 Z2126 121),Z6054,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),Z6982,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3351,Z7197,(R u4 Z152 4)⟩,⟨(R u65 Z840 65),(R Z4446 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1561,(R Z5413 u120 120),Z1561,Z1561⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6374,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩⟩,⟨⟨Z329,Z3548,Z7395,Z329⟩,⟨(R u117 Z1062 117),Z4726,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1771,(R Z5631 u96 96),Z1771,Z1771⟩,⟨(R Z2608 u122 122),Z6653,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u91 Z529 91),Z3756,Z7647,(R u91 Z529 91)⟩,⟨Z1187,Z5050,Z1187,Z1187⟩,⟨Z2001,Z5823,Z2001,Z2001⟩,⟨(R u53 Z2754 53),Z6895,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4116,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u91 Z1384 91),(R Z5239 u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2173 110),Z6118,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u57 Z2954 57),Z7034,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3386,Z7233,(R (R u68 Z174 68) u100 100)⟩,⟨Z905,Z4511,Z905,Z905⟩,⟨(R Z1603 u96 96),Z5540,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2415,Z6454,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z365 68),Z3595,Z7434,(R u68 Z365 68)⟩,⟨Z1103,Z4935,Z1103,Z1103⟩,⟨Z1817,Z5655,Z1817,Z1817⟩,⟨(R Z2665 u123 123),Z6729,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u68 Z574 68),Z3803,Z7691,(R u68 Z574 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5076,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2024,Z5866,Z2024,Z2024⟩,⟨(R Z2805 u120 120),Z6917,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z717,Z4187,Z717,Z717⟩,⟨(R u91 Z1429 91),Z5289,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2215,Z6186,Z2215,Z2215⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z7074,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32770 ok32770)
