import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s35429 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162371) (lf 8560226081394077073430) (lf 90117)) (node (lf 55528894341157) (lf 1080989263955099748) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543153) (lf 131954281152576) (lf 4362543153) (lf 4362543153)) (node (lf 6376054815) (lf 1044959921408114758) (lf 6376054815) (lf 6376054815))) (node (node (lf 10403029131) (lf 3522863) (lf 1044923081459990560) (lf 10403029131)) (node (lf 12550758539) (lf 1144034160575987742) (lf 12550758539) (lf 12550758539)) (node (lf 6107521091) (lf 139653412798566) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563847118798886) (lf 8191020979543525720078) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 3375461) (lf 7969876236634862157862) (lf 10403094675)) (node (lf 106114751766697) (lf 9371756733043346669614) (lf 106114751766697) (lf 106114751766697)) (node (lf 16174948559) (lf 1022418280549646358) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 7674701296663068655630) (lf 1957999) (lf 1957999))) (node (node (lf 14698111123) (lf 1144009971924451374) (lf 8117540284307098763344) (lf 14698111123)) (node (lf 864792845361676440) (lf 139650057355316) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 122610110881943) (lf 1022424878693253158) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 7969930269934786052116) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1204363) (lf 3178765) (lf 8560009910810986151962) (lf 1204363)) (node (lf 56628003266595) (lf 16912449541) (lf 56628003266595) (lf 56628003266595)) (node (lf 13356277955) (lf 9298185947122674466894) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579599) (lf 6493893502061884063756) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 11610988683) (lf 3277113) (lf 8191327234213792120864) (lf 11610988683)) (node (lf 792728653582860428) (lf 7084333445201925619756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15906513093) (lf 76972458213388) (lf 15906513093) (lf 15906513093)) (node (lf 13282160193960348811304) (lf 6789095451536813932558) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14295408787) (lf 3285391) (lf 999895880608219184) (lf 14295408787)) (node (lf 3691405331) (lf 8855392014166615818286) (lf 3691405331) (lf 3691405331)) (node (lf 14430134467) (lf 1022413882771505178) (lf 14430134467) (lf 14430134467)) (node (lf 16040911055) (lf 675621311992741908) (lf 16040911055) (lf 16040911055))) (node (node (lf 14832279693) (lf 126452763508790) (lf 14832279693) (lf 14832279693)) (node (lf 35738222026805) (lf 1135026961187029046) (lf 35738222026805) (lf 35738222026805)) (node (lf 1777753) (lf 1022439173015715888) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 6493974572352735019030) (lf 2023543) (lf 2023543)))) (node (node (node (lf 122887) (lf 3162391) (lf 8191210137324945391642) (lf 122887)) (node (lf 3825541159) (lf 864786790262095902) (lf 3825541159) (lf 3825541159)) (node (lf 1026937276495052932) (lf 9298194957620464107604) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6241853473) (lf 8191075021639542636556) (lf 6241853473) (lf 6241853473))) (node (node (lf 927820697673220230) (lf 3227973) (lf 8191183121224739258404) (lf 927820697673220230)) (node (lf 105015240155307) (lf 7084387488397454164012) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523106831) (lf 1022413881966198798) (lf 44535523106831) (lf 44535523106831)) (node (lf 811083) (lf 8117288046444081840142) (lf 811083) (lf 811083))) (node (node (lf 83573018345606) (lf 3473789) (lf 7969930289725995352120) (lf 83573018345606)) (node (lf 134702591025317) (lf 864790088797044788) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237843) (lf 1022413883174158368) (lf 121510599237843) (lf 121510599237843)) (node (lf 132507057660081) (lf 6493992585651732906004) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 52231030448159) (lf 12885991488) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738356211759) (lf 8855392020763685584954) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610379350227) (lf 138001460478012) (lf 122610379350227) (lf 122610379350227)) (node (lf 2056411) (lf 8117315072439892623382) (lf 2056411) (lf 2056411)))) (node (node (node (lf 79791760605869320014184452) (lf 3178789) (lf 7674638256163890004000) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 1144016568389681182) (lf 15637815465) (lf 15637815465)) (node (lf 1035945575865442438) (lf 9371981937213971415130) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1859747) (lf 828739301277106188) (lf 1859747) (lf 1859747))) (node (node (lf 10805715087) (lf 3424597) (lf 7010591501604692099110) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 9298122878036193493036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 1022418280415428628) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194661) (lf 8191147080333092323342) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805780631) (lf 138547525812254) (lf 990906273405468732) (lf 10805780631)) (node (lf 93696104730988573316399126) (lf 113261777895476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 1022418281489170468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 679987) (lf 8560081965106489327636) (lf 679987) (lf 679987))) (node (node (lf 2214846489) (lf 981902375571374166) (lf 2214846489) (lf 2214846489)) (node (lf 105565935583406) (lf 139650460008506) (lf 105565935583406) (lf 105565935583406)) (node (lf 8389369941) (lf 1022425979815510078) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 882787994900594710) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 286731) (lf 3293443) (lf 8191345243114743496726) (lf 286731)) (node (lf 99517413499043) (lf 1080990363466727526) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691389105) (lf 139650862661696) (lf 106115691389105) (lf 106115691389105)) (node (lf 52232909938767) (lf 1044959922079203408) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 11476787339) (lf 3260721) (lf 8191210140623480274976) (lf 11476787339)) (node (lf 26941055082509) (lf 1135032458745249822) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 9372081028500401651824) (lf 1663115) (lf 1663115)) (node (lf 9076870068535266394310) (lf 6124994650483552600078) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013723795) (lf 3408231) (lf 8117504232420335550502) (lf 12013723795)) (node (lf 132503030833297) (lf 7084387489496965791790) (lf 132503030833297) (lf 132503030833297)) (node (lf 131955422773392) (lf 1022424877619511318) (lf 131955422773392) (lf 131955422773392)) (node (lf 7584210991) (lf 8560145012202737745934) (lf 7584210991) (lf 7584210991))) (node (node (lf 120409073868947) (lf 963869285364187188) (lf 8191345279398627213400) (lf 120409073868947)) (node (lf 94905178124558541550665754) (lf 1144016568389681206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976631495) (lf 1022438072832983078) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 8560280123490093989908) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597587) (lf 3293453) (lf 7674638252865355120666) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 17046741118) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161633475) (lf 9298239990318203011150) (lf 14161633475) (lf 14161633475)) (node (lf 139652943757518) (lf 7674485122781442850828) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 1171471) (lf 3440955) (lf 747687702123823140) (lf 1171471)) (node (lf 1062944631225090188) (lf 9371729710346070769708) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906513037) (lf 1022425976460066828) (lf 15906513037) (lf 15906513037)) (node (lf 132506789388457) (lf 7969687072256372719630) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14295670933) (lf 3424627) (lf 855785088431390776) (lf 14295670933)) (node (lf 12550824099) (lf 119858445107246) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 1022421579353014298) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040714415) (lf 5903651739295679725588) (lf 16040714415) (lf 16040714415))) (node (node (lf 120957017735308) (lf 1105974) (lf 120957017735308) (lf 120957017735308)) (node (lf 68723570860085) (lf 15435874358) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311441764505) (lf 1022421581366280248) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986798679) (lf 7231844335302459260950) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1171591) (lf 3293463) (lf 8191327230915257237530) (lf 1171591)) (node (lf 7046766629) (lf 837768490630152222) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 8855419057754612645974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 729169) (lf 7969732107153134878732) (lf 729169) (lf 729169))) (node (node (lf 1187857) (lf 3162439) (lf 972867685371576356) (lf 1187857)) (node (lf 105015240155279) (lf 9371783753541599313964) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465414) (lf 1022424877082640398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958125) (lf 6789140487533087719438) (lf 1958125) (lf 1958125))) (node (node (lf 1253401) (lf 3408255) (lf 8117540271112959230008) (lf 1253401)) (node (lf 1098979476296319140) (lf 12080037940) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510599237829) (lf 1022421579755667488) (lf 121510599237829) (lf 121510599237829)) (node (lf 8892402629997261095088) (lf 8117306064141126238228) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 34636696870927) (lf 1135012668274344000) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705591) (lf 9371909862027747311674) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066955) (lf 124807857881148) (lf 122610245066955) (lf 122610245066955)) (node (lf 8389566525) (lf 7010555464011580047382) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1187973) (lf 3309861) (lf 828750296393383968) (lf 1187973)) (node (lf 3154485291) (lf 13825064990) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 138553095848026) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280612) (lf 855760899175579660) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11879456909) (lf 3490135) (lf 855775192826740774) (lf 11879456909)) (node (lf 62126769446957) (lf 126455380754476) (lf 62126769446957) (lf 62126769446957)) (node (lf 131406606491791) (lf 1022424877485293588) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315693613) (lf 7674674275065304383502) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393365) (lf 11543814188) (lf 999920069864292412) (lf 12416393365)) (node (lf 31339772813337) (lf 117659824472116) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232775720983) (lf 1022424878559035428) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 7674674278363839266836) (lf 2007267) (lf 2007267))) (node (node (lf 12953329817) (lf 14362386518) (lf 12953329817) (lf 12953329817)) (node (lf 1581121) (lf 9298086860234290741312) (lf 1581121) (lf 1581121)) (node (lf 1810651) (lf 1130525565012131902) (lf 1810651) (lf 1810651)) (node (lf 1148555360443678910) (lf 999881586957058070) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 6789122479731647971354) (lf 1138821)) (node (lf 125906229502117) (lf 1144040758115811430) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194036617376) (lf 9298113889528636407886) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69825364451359) (lf 1022439175700070488) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 8560172043696106668064) (lf 7453250302387237781643)) (node (lf 90673421238059478307651620) (lf 1144040757645852702) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 1022398488668962828) (lf 14698504387) (lf 14698504387)) (node (lf 1908841) (lf 7010438366023221690382) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3539303) (lf 8560262118987189125158) (lf 7748434236364146507923)) (node (lf 8855234388183685070992) (lf 9371783754641110941742) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107619411) (lf 1022435872735952918) (lf 6107619411) (lf 6107619411)) (node (lf 8523735119) (lf 8117540248023215046670) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805797005) (lf 1035926879402246196) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276715) (lf 13825065014) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804653068439) (lf 96763667513392) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852433461) (lf 693636810013884438) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 172037) (lf 3293455) (lf 8191183115727181119514) (lf 172037)) (node (lf 783718705347707014) (lf 783720896249823262) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 11953868501719538221060) (lf 8412679184486756958292) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6376071249) (lf 8559955859918876213260) (lf 6376071249) (lf 6376071249))) (node (node (lf 43433863667727) (lf 3244349) (lf 792723698397610020) (lf 43433863667727)) (node (lf 26941189316623) (lf 7822230229749414133804) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472298791108) (lf 1022439170599796748) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 131957033582760) (lf 6125039686479826386958) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 47830836387863) (lf 3252619) (lf 999900278654730296) (lf 47830836387863)) (node (lf 33538930286613) (lf 126455514972206) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076869) (lf 1022431474957811738) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584161841) (lf 8559982885914686996500) (lf 7584161841) (lf 7584161841))) (node (node (lf 18144022454287) (lf 927843786880041018) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311917) (lf 17046683702) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564376728) (lf 1022435875017654328) (lf 14564376728) (lf 14564376728)) (node (lf 17114783959) (lf 8191075027137100775446) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 204807) (lf 3440927) (lf 7010501426313609642016) (lf 204807)) (node (lf 11342766245) (lf 102258474139678) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768159698950) (lf 126458199326806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986931216839938277408) (lf 7969741114352389636108) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 5435957263) (lf 3293511) (lf 8117423166527531106340) (lf 5435957263)) (node (lf 105015105904783) (lf 9371810775139363586092) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300615) (lf 1022438071222370318) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958115) (lf 7010510423617259749390) (lf 1958115) (lf 1958115))) (node (node (lf 5972893719) (lf 3539327) (lf 891817184522125372) (lf 5972893719)) (node (lf 1098979476296204436) (lf 7822257255745224917044) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311307415701) (lf 1022431475360464928) (lf 119311307415701) (lf 119311307415701)) (node (lf 958563) (lf 7010510426915794632724) (lf 958563) (lf 958563))) (node (node (lf 52228882882575) (lf 1080977169327194190) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638307647519) (lf 9298185936127558189114) (lf 34638307647519) (lf 34638307647519)) (node (lf 9224371956933029675162) (lf 124809065988156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852565098911132447113276) (lf 828744798835245078) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1384593) (lf 3260711) (lf 8117396142730743578656) (lf 1384593)) (node (lf 11745468587) (lf 14227767326) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 9298194966416557129828) (lf 7047028805) (lf 7047028805)) (node (lf 128108474179749) (lf 8560145011103226118156) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14027202705) (lf 3391835) (lf 990883183661121574) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 138550008840236) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781650092566125297806) (lf 1022438071625023508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974509) (lf 8560117990604973473806) (lf 1974509) (lf 1974509))) (node (node (lf 14564139161) (lf 810743599498428462) (lf 7969930293024530235454) (lf 14564139161)) (node (lf 11511056563710483300376) (lf 125356405981236) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 103367511432038939215151126) (lf 1022438072698765348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 855765297222090772) (lf 2023651) (lf 2023651))) (node (node (lf 11208532131) (lf 1026940570868416602) (lf 11208532131) (lf 11208532131)) (node (lf 4362592305) (lf 117660629778496) (lf 4362592305) (lf 4362592305)) (node (lf 2072797) (lf 1022435875822960708) (lf 2072797) (lf 2072797)) (node (lf 8523849841) (lf 8117423158830949711894) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 7674566195271317061658) (lf 1138823)) (node (lf 8412526040113556504708) (lf 16107044871) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194036617376) (lf 8855419053356566134862) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69825364353055) (lf 1044959923018727518) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1206988890263601156) (lf 3522871) (lf 8117504229121800667168) (lf 1206988890263601156)) (node (lf 95119232770189) (lf 16912449566) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027415693) (lf 1022407284762116108) (lf 14027415693) (lf 14027415693)) (node (lf 62129454243913) (lf 8191029986742780477454) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10182981059645083369476) (lf 3309929) (lf 855780690384879664) (lf 10182981059645083369476)) (node (lf 3691421747) (lf 8412643134799017001006) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 1022405086678351898) (lf 14698586323) (lf 14698586323)) (node (lf 17114734831) (lf 5903633724897170210836) (lf 17114734831) (lf 17114734831))) (node (node (lf 14832328845) (lf 1144013270325116980) (lf 14832328845) (lf 14832328845)) (node (lf 1126004372998078618) (lf 14227767350) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798002144061571222) (lf 1022425978875985968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547861) (lf 8117261029244364079126) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1220741) (lf 3227925) (lf 999883785980313626) (lf 1220741)) (node (lf 1035923583015338118) (lf 11543085086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295802051) (lf 8486484175180238897236) (lf 14295802051) (lf 14295802051)) (node (lf 6376005665) (lf 8191029985643268849676) (lf 6376005665) (lf 6376005665))) (node (node (lf 81605370723245044522893318) (lf 3506497) (lf 828752495416639524) (lf 81605370723245044522893318)) (node (lf 91277957943850287122169870) (lf 9371756731943835041836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970471896088716) (lf 1022401787338113038) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 893003) (lf 7010483402019495477262) (lf 893003) (lf 893003))) (node (node (lf 84022336846697872777953286) (lf 3375485) (lf 8560145035292481929272) (lf 84022336846697872777953286)) (node (lf 93091568025196665124454420) (lf 9372026949020989390894) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51132995510293) (lf 1130525562596212762) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074417) (lf 7010483405318030360596) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 34636831121431) (lf 12483338298) (lf 34636831121431) (lf 34636831121431)) (node (lf 11658900736126696718380) (lf 9371810782835944980538) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 104576584825608357357961242) (lf 1130531062167699512) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007707) (lf 7010501420816051503126) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598033) (lf 3178785) (lf 7010510433512864399392) (lf 598033)) (node (lf 11879653541) (lf 139646432886814) (lf 11879653541) (lf 11879653541)) (node (lf 127008023109831) (lf 139652339056726) (lf 127008023109831) (lf 127008023109831)) (node (lf 811043) (lf 7674638245168773726220) (lf 811043) (lf 811043))) (node (node (lf 3288604689) (lf 3490127) (lf 792724797909237798) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 8043735273822407524396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967751) (lf 1022405086275698708) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859755) (lf 792711603769704462) (lf 1859755) (lf 1859755))) (node (node (lf 3825475609) (lf 126452897726494) (lf 999903577189630012) (lf 3825475609)) (node (lf 65424767508519) (lf 105565196386356) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 1130525562998865952) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974931) (lf 792714902304587796) (lf 974931) (lf 974931))) (node (node (lf 86441664369572614550798350) (lf 981901276059746388) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 106115691405487) (lf 131953878499386) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810525) (lf 124809468690492) (lf 1810525) (lf 1810525)) (node (lf 139105000063196) (lf 8117396137233185439766) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1006739467) (lf 3457325) (lf 936836688792485920) (lf 1006739467)) (node (lf 11745452195) (lf 1026940568519524382) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 139653278580836) (lf 1663051) (lf 1663051)) (node (lf 8707908163813707907236) (lf 6789068429939049660430) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1812111379) (lf 3539291) (lf 7674701309857208188966) (lf 1812111379)) (node (lf 132503030849709) (lf 7084360467899201519662) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436465225) (lf 1022405086409916438) (lf 5436465225) (lf 5436465225)) (node (lf 15906676909) (lf 972855590743670798) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738740763) (lf 11678031918) (lf 8560280146579838173246) (lf 50031738740763)) (node (lf 105565532881064) (lf 131953475846196) (lf 105565532881064) (lf 105565532881064)) (node (lf 119311441748167) (lf 1022418281623388198) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056403) (lf 990873288056471572) (lf 2056403) (lf 2056403))) (node (node (lf 12013854883) (lf 14630838362) (lf 12013854883) (lf 12013854883)) (node (lf 35738221944865) (lf 125357211287616) (lf 35738221944865) (lf 35738221944865)) (node (lf 8523604059) (lf 1022431477910601798) (lf 8523604059) (lf 8523604059)) (node (lf 1024113) (lf 7969885235038023893014) (lf 1024113) (lf 1024113)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 8117540252421261557782) (lf 286725)) (node (lf 88253503491431971867082756) (lf 15301910628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362543137) (lf 9298239982621621616704) (lf 4362543137) (lf 4362543137)) (node (lf 8523604047) (lf 1022435876628267088) (lf 8523604047) (lf 8523604047))) (node (node (lf 11476770955) (lf 3178801) (lf 7674701306558673305632) (lf 11476770955)) (node (lf 6862972516324592599178) (lf 1035953265466703902) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695947) (lf 9372081023002843512934) (lf 1695947) (lf 1695947)) (node (lf 108203214782563297027211302) (lf 8559955861018387841038) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013707411) (lf 3424613) (lf 7969885243834116915238) (lf 12013707411)) (node (lf 132503030833321) (lf 11677384750) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027448465) (lf 82470016352278) (lf 14027448465) (lf 14027448465)) (node (lf 7584211047) (lf 7969849201842958352398) (lf 7584211047) (lf 7584211047))) (node (node (lf 12550627467) (lf 98964972421172) (lf 8191327260602071187536) (lf 12550627467)) (node (lf 1531963) (lf 9372080995515052818484) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 1022425978204897318) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056518695862450) (lf 8117504222524730900500) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1335435) (lf 3195149) (lf 6789140494130157486106) (lf 1335435)) (node (lf 56628540203047) (lf 16912523388) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 126457662455886) (lf 13624713411) (lf 13624713411)) (node (lf 122610177982670) (lf 6789041407241773760524) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 11611021453) (lf 3309881) (lf 8560262115688654241824) (lf 11611021453)) (node (lf 1062946280693907620) (lf 8043564137036567134252) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027366541) (lf 124803965485068) (lf 14027366541) (lf 14027366541)) (node (lf 13282160193960214593576) (lf 693632411967373326) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 12147957909) (lf 3482023) (lf 7674701315354766327856) (lf 12147957909)) (node (lf 12550840499) (lf 116559910174766) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1022418280818081818) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 7010438369321756573716) (lf 16040911023) (lf 16040911023))) (node (node (lf 87971266199692) (lf 126452897726518) (lf 87971266199692) (lf 87971266199692)) (node (lf 35738222026797) (lf 1144034160575987766) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973401685) (lf 1044959919931719728) (lf 5973401685) (lf 5973401685)) (node (lf 8523800679) (lf 6789122477532624715798) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 188423) (lf 3211543) (lf 8560145018799807512602) (lf 188423)) (node (lf 7046766631) (lf 11677319198) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 6789140486433576091660) (lf 761937) (lf 761937))) (node (node (lf 7600842263877932630150) (lf 3260741) (lf 855774093315112996) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 7822257251347178405932) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784527) (lf 1022418280012775438) (lf 52232238784527) (lf 52232238784527)) (node (lf 811051) (lf 8191075022739054264334) (lf 811051) (lf 811051))) (node (node (lf 963853893275631750) (lf 3506557) (lf 8117504242315940200504) (lf 963853893275631750)) (node (lf 134702591025301) (lf 927840484519755828) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 1022418281220735008) (lf 119311307530437) (lf 119311307530437)) (node (lf 132506789224625) (lf 738671706776043540) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 17044242358287) (lf 12886007872) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738356211743) (lf 116560715481146) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610379350219) (lf 107758783856700) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056379) (lf 8191102048734865047574) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1187975) (lf 3195173) (lf 7969786161343779700768) (lf 1187975)) (node (lf 15637881001) (lf 12885426206) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489704943750) (lf 131956025983066) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 7969822179145682452492) (lf 1876069) (lf 1876069))) (node (node (lf 11879456911) (lf 3408215) (lf 7674674288259443916838) (lf 11879456911)) (node (lf 1450033) (lf 119858310889516) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 81370504724500) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389533805) (lf 8560081961807954444302) (lf 8389533805) (lf 8389533805))) (node (node (lf 12416393367) (lf 139646903238686) (lf 1044949469739221052) (lf 12416393367)) (node (lf 1515577) (lf 9298086853637220974644) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834291348) (lf 90166597746724) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 111830139851395718072385586) (lf 828743699323617300) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4362346527) (lf 1026938371845161046) (lf 4362346527) (lf 4362346527)) (node (lf 139650863194298) (lf 9372080998813587701818) (lf 139650863194298) (lf 139650863194298)) (node (lf 14832853205) (lf 1022431477373730878) (lf 14832853205) (lf 14832853205)) (node (lf 140204310257855) (lf 891795194289553430) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 8560289131788860375062) (lf 286739)) (node (lf 125905692565667) (lf 15436128358) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691389089) (lf 9372081002112122585152) (lf 106115691389089) (lf 106115691389089)) (node (lf 52232909938719) (lf 1130531063778312272) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 13624270987) (lf 3309873) (lf 8560145022098342395936) (lf 13624270987)) (node (lf 33538393350157) (lf 1144039658134208542) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198019) (lf 139654889193596) (lf 13893198019) (lf 13893198019)) (node (lf 9076870068535266394278) (lf 6493929531958414721038) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 3424615) (lf 8560226090190170095654) (lf 14161207443)) (node (lf 132504104607913) (lf 8855274920576303972398) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728595) (lf 1022425977131155478) (lf 1728595) (lf 1728595)) (node (lf 8523735143) (lf 7969930266636251168782) (lf 8523735143) (lf 8523735143))) (node (node (lf 120409073868939) (lf 1026919680013271092) (lf 8560280160873489334360) (lf 120409073868939)) (node (lf 94905178124558541550600218) (lf 12885426230) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976631447) (lf 1022439172344627238) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566517) (lf 5903651740395191353366) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597603) (lf 3162383) (lf 8560081968405024210970) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 17046757502) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8338874188302428700867) (lf 138552290541646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376104025) (lf 8190993956846249820172) (lf 6376104025) (lf 6376104025))) (node (node (lf 25840603766799) (lf 3473723) (lf 7010510435711887654948) (lf 25840603766799)) (node (lf 1062946280693858444) (lf 6862999537914772619308) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832672909) (lf 1022431474018287628) (lf 14832672909) (lf 14832672909)) (node (lf 131957033582820) (lf 8117261024846317568014) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7822230218758660702340) (lf 3473779) (lf 936849882932019256) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 9298185929530488422446) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 1130507970409906202) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 6125012668180596998164) (lf 1974385) (lf 1974385))) (node (node (lf 120956615032972) (lf 138546787041285) (lf 120956615032972) (lf 120956615032972)) (node (lf 68723570860077) (lf 16107044918) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564376788) (lf 1022424879901212728) (lf 14564376788) (lf 14564376788)) (node (lf 7986798647) (lf 7674566193072293806102) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1237127) (lf 3326231) (lf 8560289133987883630618) (lf 1237127)) (node (lf 3825606697) (lf 12080021534) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 119861129461846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 5973352481) (lf 8191093036038052151308) (lf 5973352481) (lf 5973352481))) (node (node (lf 1140973581) (lf 3211591) (lf 990882084149493796) (lf 1140973581)) (node (lf 131404458762415) (lf 8043645201829859950636) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644900102929465358) (lf 1022425976594284558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941731) (lf 738668408241160206) (lf 1941731) (lf 1941731))) (node (node (lf 1677910037) (lf 3441023) (lf 8191327247407931654200) (lf 1677910037)) (node (lf 1098979476296319124) (lf 1144013269854765108) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134705007239381) (lf 1130507970812559392) (lf 134705007239381) (lf 134705007239381)) (node (lf 1085498367919390896) (lf 8191093040436098662420) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 52228882915343) (lf 1144019867394883648) (lf 52228882915343) (lf 52228882915343)) (node (lf 34638576082975) (lf 119859250413626) (lf 34638576082975) (lf 34638576082975)) (node (lf 122610245066907) (lf 114355853721660) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389501021) (lf 7674638250666331865110) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1253509) (lf 3162407) (lf 7010591498306157215776) (lf 1253509)) (node (lf 3959791659) (lf 1144027563506122782) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 139652607492186) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076771388835266596) (lf 972854491232043020) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14026940557) (lf 3539287) (lf 882796790993616934) (lf 14026940557)) (node (lf 62125695672337) (lf 9371981911925203976236) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125297862) (lf 1022425976996937748) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389500973) (lf 7969822180245194080270) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877013) (lf 1135001673158066220) (lf 7674737351848366751806) (lf 14563877013)) (node (lf 94298575369917379513745432) (lf 119858847760436) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 48934106488855) (lf 1022425978070679588) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 7969822183543728963604) (lf 2007251) (lf 2007251))) (node (node (lf 12953329809) (lf 14362402902) (lf 12953329809) (lf 12953329809)) (node (lf 35738356260913) (lf 8043735284817523802176) (lf 35738356260913) (lf 35738356260913)) (node (lf 16980353243) (lf 1044959920871243838) (lf 16980353243) (lf 16980353243)) (node (lf 1148555360443547838) (lf 7305766419586253045782) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 720660606801412122) (lf 1204357)) (node (lf 6641602578041397330052) (lf 1144040758250029158) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115624272048) (lf 8043744299713359953998) (lf 106115624272048) (lf 106115624272048)) (node (lf 69825364418639) (lf 1044959922616074328) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1155085) (lf 3424567) (lf 7969885240535582031904) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 16107044894) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504331) (lf 1022399588180606988) (lf 14698504331) (lf 14698504331)) (node (lf 62129454243941) (lf 7674521152677973508110) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 3178857) (lf 828759092486406192) (lf 1220629)) (node (lf 8855301943827497287824) (lf 105564793733166) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 5839151123) (lf 1022438071759241238) (lf 5839151123) (lf 5839151123)) (node (lf 8523735087) (lf 8191327224318187470862) (lf 8523735087) (lf 8523735087))) (node (node (lf 14832378011) (lf 12080685108) (lf 14832378011) (lf 14832378011)) (node (lf 105015911276699) (lf 1135020364117164086) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804116066455) (lf 124806381404208) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 7010456384819777716246) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 303109) (lf 3326223) (lf 8560117997202043240474) (lf 303109)) (node (lf 8486285992611741450374) (lf 810742494416699422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 8855401042256591503444) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 778329) (lf 5903633720499123699724) (lf 778329) (lf 778329))) (node (node (lf 81604190059559036492267526) (lf 3277117) (lf 7010555471708161441828) (lf 81604190059559036492267526)) (node (lf 34637904994319) (lf 7896017206044386557996) (lf 34637904994319) (lf 34637904994319)) (node (lf 990906280788394124) (lf 1044959917515800588) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 131957033566376) (lf 6493974567954688507918) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 30238650327059) (lf 3449251) (lf 1044936275599523896) (lf 30238650327059)) (node (lf 31339638464533) (lf 9371981913024715604014) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076821) (lf 1022435873004388378) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129454063665) (lf 6051252713483388846100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 34636831121435) (lf 1080966172666970117) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810925) (lf 1144052852273938486) (lf 68723570810925) (lf 68723570810925)) (node (lf 14564360344) (lf 1022438074040942648) (lf 14564360344) (lf 14564360344)) (node (lf 16577781975) (lf 8560009908611962896406) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 204805) (lf 3473695) (lf 6494001599448057430048) (lf 204805)) (node (lf 11879653543) (lf 125351036895262) (lf 11879653543) (lf 11879653543)) (node (lf 118211393151171) (lf 131955757547606) (lf 118211393151171) (lf 118211393151171)) (node (lf 827491) (lf 6789194529629104635916) (lf 827491) (lf 827491))) (node (node (lf 2214731789) (lf 3342663) (lf 8560226089090658467876) (lf 2214731789)) (node (lf 105015105872015) (lf 8412643133699505373228) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609573945547) (lf 1022439170734014478) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958091) (lf 7969741115451901263886) (lf 1958091) (lf 1958091))) (node (node (lf 2214797333) (lf 98965106622469) (lf 936853181466918972) (lf 2214797333)) (node (lf 34638441930791) (lf 102266661453876) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771093) (lf 1022435873407041568) (lf 134704738771093) (lf 134704738771093)) (node (lf 958547) (lf 8117315071340380995604) (lf 958547) (lf 958547))) (node (node (lf 52231030431767) (lf 13825515598) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216672815) (lf 9371972912422530613306) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956933029609626) (lf 120952923586620) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548161054703836) (lf 7010591492808599076886) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1384601) (lf 3309863) (lf 8191183119025716002848) (lf 1384601)) (node (lf 11611234467) (lf 1135023662652096542) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 9371981942711529554020) (lf 5973352521) (lf 5973352521)) (node (lf 130307497435301) (lf 8560226075896518934540) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7674638256168252850316) (lf 3440987) (lf 999890383050080294) (lf 7674638256168252850316)) (node (lf 91882494649641645491159056) (lf 139649520484396) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8781650092566125265038) (lf 1022439171136667668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177901) (lf 855761998687207438) (lf 16175177901) (lf 16175177901))) (node (node (lf 7969822190145161576596) (lf 927837189810274350) (lf 8560226103384309628990) (lf 7969822190145161576596)) (node (lf 106115288703145) (lf 9371972909123995729972) (lf 106115288703145) (lf 106115288703145)) (node (lf 103367511432038939215052822) (lf 1022439172210409508) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023635) (lf 882786895388966932) (lf 2023635) (lf 2023635))) (node (node (lf 11476967587) (lf 1035947770123173978) (lf 11476967587) (lf 11476967587)) (node (lf 35738222010417) (lf 8855419045659984740416) (lf 35738222010417) (lf 35738222010417)) (node (lf 1826911) (lf 1022438074846249028) (lf 1826911) (lf 1826911)) (node (lf 1040509) (lf 8191210135125922136086) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 7969714100451206758426) (lf 1204359)) (node (lf 8412526040113757855876) (lf 16107233392) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115221553312) (lf 119860592590926) (lf 106115221553312) (lf 106115221553312)) (node (lf 122610245099727) (lf 5903597691702104670220) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1206988890464952324) (lf 3178809) (lf 8191291205416773091360) (lf 1206988890464952324)) (node (lf 97318390243469) (lf 17046683678) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832722117) (lf 1022408384273760268) (lf 14832722117) (lf 14832722117)) (node (lf 62129454227529) (lf 8559964868217642598414) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10182981059645284720644) (lf 3342697) (lf 936845484885508144) (lf 10182981059645284720644)) (node (lf 3959857203) (lf 8486430111093989425198) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 1130491477735243802) (lf 14295916739) (lf 14295916739)) (node (lf 16175194319) (lf 6051207677487115059220) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805747853) (lf 1144013270459334708) (lf 10805747853) (lf 10805747853)) (node (lf 1126004372998013082) (lf 1135023662652096566) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076770979996205891734) (lf 1022431476434206768) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 8191048005539336503318) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1351813) (lf 3277077) (lf 7674701303260138422298) (lf 1351813)) (node (lf 1384489) (lf 1135001672419213342) (lf 1384489) (lf 1384489)) (node (lf 15369543875) (lf 119860995244116) (lf 15369543875) (lf 15369543875)) (node (lf 778273) (lf 7674566187574735667212) (lf 778273) (lf 778273))) (node (node (lf 113811198713999) (lf 3547567) (lf 7010591500505180471332) (lf 113811198713999)) (node (lf 91277957943850287122137102) (lf 864785690750533676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472298741900) (lf 1022405085873045518) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 892971) (lf 7231844330904412749838) (lf 892971) (lf 892971))) (node (node (lf 84023517438318590189256710) (lf 3391869) (lf 7969876246530466807864) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 138550143057966) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1044959918455324698) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191877809) (lf 8191075026037589147668) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52229017165847) (lf 12483354682) (lf 52229017165847) (lf 52229017165847)) (node (lf 1564735) (lf 8412643141396086767674) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 104460248924220) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007675) (lf 747680005542428694) (lf 1007675) (lf 1007675)))) (node (node (node (lf 335897) (lf 3211553) (lf 7969741125347505913888) (lf 335897)) (node (lf 12416524453) (lf 1080966172666970142) (lf 12416524453) (lf 12416524453)) (node (lf 963883583311200390) (lf 125358956118106) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876195) (lf 7969786150348663422988) (lf 1876195) (lf 1876195))) (node (node (lf 5436088337) (lf 3178833) (lf 8117360117232259432486) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 116559775957036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 1022407285298987028) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056363) (lf 7010555459613533536270) (lf 2056363) (lf 2056363))) (node (node (lf 5972959257) (lf 131950455947294) (lf 972885277557686332) (lf 5972959257)) (node (lf 34638307581975) (lf 9298023803242437673012) (lf 34638307581975) (lf 34638307581975)) (node (lf 8117540287063797563540) (lf 1044959918857977888) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974899) (lf 7674638249566820237332) (lf 974899) (lf 974899))) (node (node (lf 86441664369572614550765582) (lf 14228168788) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 140200686117051) (lf 9298239979323086733370) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241869909) (lf 127550328954940) (lf 6241869909) (lf 6241869909)) (node (lf 1139548161054703836) (lf 8191183113528157863958) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1812045835) (lf 3408175) (lf 972865486348320800) (lf 1812045835)) (node (lf 12550791339) (lf 1080983764853276702) (lf 12550791339) (lf 12550791339)) (node (lf 5302214723) (lf 131956831289446) (lf 5302214723) (lf 5302214723)) (node (lf 9003074083391570215076) (lf 666610814203101198) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812127763) (lf 3318163) (lf 7969849215037097885734) (lf 1812127763)) (node (lf 106114751783081) (lf 8855247898978539700270) (lf 106114751783081) (lf 106114751783081)) (node (lf 7583965263) (lf 1022407285433204758) (lf 7583965263) (lf 7583965263)) (node (lf 2072813) (lf 990869989521588238) (lf 2072813) (lf 2072813))) (node (node (lf 50031738707979) (lf 11678048302) (lf 8117459212916736180292) (lf 50031738707979)) (node (lf 105565532881048) (lf 9298239976024551850036) (lf 105565532881048) (lf 105565532881048)) (node (lf 119311441748119) (lf 91266109374502) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056371) (lf 999880487445430292) (lf 2056371) (lf 2056371))) (node (node (lf 12013887651) (lf 1135026961925505114) (lf 12013887651) (lf 12013887651)) (node (lf 4362575921) (lf 9298185939426093072448) (lf 4362575921) (lf 4362575921)) (node (lf 6376087583) (lf 1022435875957178438) (lf 6376087583) (lf 6376087583)) (node (lf 8389533761) (lf 8117459187627968741398) (lf 8389533761) (lf 8389533761)))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 8191327228716233981974) (lf 155655)) (node (lf 88255274378863047984037892) (lf 15301927012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362477601) (lf 9372026958916594040896) (lf 4362477601) (lf 4362477601)) (node (lf 6375989279) (lf 1022438075651555408) (lf 6375989279) (lf 6375989279))) (node (node (lf 13624254603) (lf 3211569) (lf 7969849211738563002400) (lf 13624254603)) (node (lf 1417261) (lf 1080989262411497502) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 138554572243056) (lf 1663171) (lf 1663171)) (node (lf 135805324288167) (lf 5682272792713718054926) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14161191059) (lf 3457381) (lf 8560181054193896308774) (lf 14161191059)) (node (lf 106114751766673) (lf 1135002771930923054) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178595473) (lf 124804636573718) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523751535) (lf 8117423154432903200782) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698111115) (lf 927840488345157684) (lf 8560280156475442823248) (lf 14698111115)) (node (lf 34638710399003) (lf 12482723894) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311441649815) (lf 1022431475763118118) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 8560226080294565445652) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597579) (lf 3244301) (lf 6789194537325686030362) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 16912449543) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624729795) (lf 9298194954321929224270) (lf 13624729795) (lf 13624729795)) (node (lf 139652943790294) (lf 639588116927201292) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 1187981) (lf 3359035) (lf 8191345248612301635616) (lf 1187981)) (node (lf 8707655931444491223180) (lf 95669054717996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906611409) (lf 1022421578413490188) (lf 15906611409) (lf 15906611409)) (node (lf 132506789404901) (lf 7010456380421731205134) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14295441557) (lf 3359091) (lf 8117423173124600873008) (lf 14295441557)) (node (lf 12148170915) (lf 117659421818926) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 84669039607834) (lf 14698569923) (lf 14698569923)) (node (lf 17114718415) (lf 7969669061156398088212) (lf 17114718415) (lf 17114718415))) (node (node (lf 990879889287708812) (lf 131950455947318) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 68723839311931) (lf 1035953265466703926) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973401625) (lf 101161714024504) (lf 5973401625) (lf 5973401625)) (node (lf 8523800663) (lf 720658407778156566) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 319495) (lf 3227927) (lf 7969930273233320935450) (lf 319495)) (node (lf 3288670245) (lf 1144009971319816222) (lf 3288670245) (lf 3288670245)) (node (lf 56630151012419) (lf 138552693194836) (lf 56630151012419) (lf 56630151012419)) (node (lf 6241787937) (lf 738667308729532428) (lf 6241787937) (lf 6241787937))) (node (node (lf 927837190414786694) (lf 3293509) (lf 882795691481989156) (lf 927837190414786694)) (node (lf 105015240155303) (lf 102266124582956) (lf 105015240155303) (lf 105015240155303)) (node (lf 43435743043599) (lf 78071969841166) (lf 43435743043599) (lf 43435743043599)) (node (lf 614443) (lf 8560009904213916385294) (lf 614443) (lf 614443))) (node (node (lf 117657945956486) (lf 3539325) (lf 8191291218610912624696) (lf 117657945956486)) (node (lf 134702322458773) (lf 954862082686631988) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530389) (lf 87967574491168) (lf 119311307530389) (lf 119311307530389)) (node (lf 1085498367919587536) (lf 7010501419716539875348) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 34636696870935) (lf 1135012667535654917) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576148527) (lf 9298113878533520130106) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350171) (lf 124807723647036) (lf 122610379350171) (lf 122610379350171)) (node (lf 2072701) (lf 6789194535126662774806) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1253511) (lf 3227941) (lf 8191147090228696973344) (lf 1253511)) (node (lf 8560118009301034123428) (lf 1144019866924613662) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4899528773) (lf 9298239996915272777818) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 8117396131735627300876) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026940559) (lf 3424599) (lf 8117396146029278461990) (lf 14026940559)) (node (lf 35737416622125) (lf 9298140892434703007788) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609439694991) (lf 124804502355988) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584194605) (lf 828740400788733966) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563877015) (lf 810742494416699399) (lf 990910671452045372) (lf 14563877015)) (node (lf 35737953558581) (lf 8412670159695316156468) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 124805576097828) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 7010591491709087449108) (lf 2023669) (lf 2023669))) (node (node (lf 4362346513) (lf 1035945571099918422) (lf 4362346513) (lf 4362346513)) (node (lf 139650863194286) (lf 8855365002464456196160) (lf 139650863194286) (lf 139650863194286)) (node (lf 14832853205) (lf 1022435875420307518) (lf 14832853205) (lf 14832853205)) (node (lf 140203773386943) (lf 972859988790181910) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 6051252716781923729434) (lf 548899)) (node (lf 125906229436579) (lf 15436144742) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691323553) (lf 8855392031758801862734) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825364451407) (lf 990910671921840216) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 11476885643) (lf 3424565) (lf 7305793446681575456800) (lf 11476885643)) (node (lf 59927477755949) (lf 15435874334) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698537163) (lf 16845135932) (lf 14698537163) (lf 14698537163)) (node (lf 9076843046387410583718) (lf 6789077437138304417806) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013756563) (lf 3457383) (lf 8117540261217354580006) (lf 12013756563)) (node (lf 132504104607889) (lf 102266258800686) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839167571) (lf 1022431474689376278) (lf 5839167571) (lf 5839167571)) (node (lf 7449927759) (lf 8117504219226196017166) (lf 7449927759) (lf 7449927759))) (node (node (lf 981886983751221386) (lf 1026919680147488820) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178115550791936065562) (lf 1135012667535654966) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804653068487) (lf 1044959919260631078) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852564565) (lf 6493947550754970746902) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 828746997858500634) (lf 7158066364012550996100)) (node (lf 96218610196643) (lf 1144052852743716988) (lf 96218610196643) (lf 96218610196643)) (node (lf 1613893) (lf 139651802185806) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 666609714691473420) (lf 778333) (lf 778333))) (node (node (lf 43432789811215) (lf 3506491) (lf 7969741127546529169444) (lf 43432789811215)) (node (lf 1433647) (lf 7084360466799689891884) (lf 1433647) (lf 1433647)) (node (lf 15906414733) (lf 1022435872064864268) (lf 15906414733) (lf 15906414733)) (node (lf 1080992019110461608) (lf 8191048001141289992206) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1237015) (lf 3506547) (lf 972878680487854136) (lf 1237015)) (node (lf 1482805) (lf 9371972905825460846638) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 1022424877887946778) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584194665) (lf 6789095454835348815892) (lf 7584194665) (lf 7584194665))) (node (node (lf 120957017686156) (lf 138547525812278) (lf 120957017686156) (lf 120957017686156)) (node (lf 35738221977645) (lf 1135039055815114806) (lf 35738221977645) (lf 35738221977645)) (node (lf 119311374647448) (lf 1022425979412856888) (lf 119311374647448) (lf 119311374647448)) (node (lf 7986667575) (lf 7969714098252183502870) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1368199) (lf 3162395) (lf 6789140497428692369440) (lf 1368199)) (node (lf 7046832169) (lf 1135006070465789982) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 8486529212276024311894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 729121) (lf 6789149493632830849036) (lf 729121) (lf 729121))) (node (node (lf 2214731791) (lf 3227975) (lf 999889283538452516) (lf 2214731791)) (node (lf 131403519221903) (lf 105564659515436) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929432590) (lf 1022431474152505358) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941707) (lf 7010501416418004992014) (lf 1941707) (lf 1941707))) (node (node (lf 2214797335) (lf 3473791) (lf 8560280143281303289912) (lf 2214797335)) (node (lf 9002839869819446395028) (lf 7084387492795500675124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510599237781) (lf 1022424878290599968) (lf 121510599237781) (lf 121510599237781)) (node (lf 1085498367650955440) (lf 6789149498030877360148) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 52231030431771) (lf 1144019867529101376) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216705583) (lf 9298140900131284402234) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245001371) (lf 124808529051708) (lf 122610245001371) (lf 122610245001371)) (node (lf 8389500989) (lf 8191147084731138834454) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1384581) (lf 3211559) (lf 7674674284960909033504) (lf 1384581)) (node (lf 3959808043) (lf 981901273039798302) (lf 3959808043) (lf 3959808043)) (node (lf 5436416069) (lf 9372081016405773746266) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132901) (lf 999876089398919180) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879587985) (lf 3211609) (lf 891803990382575654) (lf 11879587985)) (node (lf 62126769446929) (lf 131952938975276) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191291231262545068174) (lf 1022431474555158548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177957) (lf 8117396132835138928654) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416458905) (lf 1144008872278605868) (lf 7969885257028256448574) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 9371927873127721943092) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232641372183) (lf 1022431475628900388) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 8117396136133673811988) (lf 2007219) (lf 2007219))) (node (node (lf 105563922038928) (lf 1135024762902249558) (lf 105563922038928) (lf 105563922038928)) (node (lf 35738356228145) (lf 116561118134336) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810645) (lf 1022425980218163268) (lf 1810645) (lf 1810645)) (node (lf 1148555359906676926) (lf 7674701301061115166742) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 7010483408616565243930) (lf 1335429)) (node (lf 8412490009117514285188) (lf 16107044869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115624272032) (lf 117661569302606) (lf 106115624272032) (lf 106115624272032)) (node (lf 52232641437727) (lf 1022439175968505948) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 9887652990688889487364) (lf 3473719) (lf 8560181050895361425440) (lf 9887652990688889487364)) (node (lf 90673421238057828838834188) (lf 1135039055815114782) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027415749) (lf 1022401787203895308) (lf 14027415749) (lf 14027415749)) (node (lf 57731273498697) (lf 7969669057857863204878) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10182836929063844724740) (lf 3211625) (lf 8117396151526836600880) (lf 10182836929063844724740)) (node (lf 8855301943827363070096) (lf 9298023799943902789678) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6107586579) (lf 1022439171270885398) (lf 6107586579) (lf 6107586579)) (node (lf 7449731119) (lf 8191345238716696985614) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094669) (lf 12080701492) (lf 10403094669) (lf 10403094669)) (node (lf 105015911211163) (lf 1026937269984591926) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061571270) (lf 1022421580829409328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549845) (lf 7674539171474529533974) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 565253) (lf 3178773) (lf 855768595756974106) (lf 565253)) (node (lf 1035920284480454790) (lf 837764092583575582) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 117661971955796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376071201) (lf 6051207673089068548108) (lf 6376071201) (lf 6376071201))) (node (node (lf 81605370651179753903570950) (lf 3309885) (lf 7969786163542802956324) (lf 81605370651179753903570950)) (node (lf 34637770711055) (lf 98967589650476) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963874826322060) (lf 1022398488803180558) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 909421) (lf 6789122473134578204686) (lf 909421) (lf 909421))) (node (node (lf 47830836371475) (lf 3187075) (lf 7674701319752812838968) (lf 47830836371475)) (node (lf 33538661720085) (lf 131953073193006) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 1022438072027676698) (lf 48933972254741) (lf 48933972254741)) (node (lf 7583965233) (lf 6789122476433113088020) (lf 7583965233) (lf 7583965233))) (node (node (lf 52229017165851) (lf 1080966172666970119) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658630518499585720364) (lf 105565599039546) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1794139) (lf 1022439173552586808) (lf 1794139) (lf 1794139)) (node (lf 1024123) (lf 6789140491931134230550) (lf 1024123) (lf 1024123)))) (node (node (node (lf 204817) (lf 3490079) (lf 6789149504627947126816) (lf 204817)) (node (lf 12416524455) (lf 442398) (lf 12416524455) (lf 12416524455)) (node (lf 127007486173379) (lf 9298239994716249522262) (lf 127007486173379) (lf 127007486173379)) (node (lf 843875) (lf 792710504258076684) (lf 843875) (lf 843875))) (node (node (lf 3288473613) (lf 3440975) (lf 8117540260117842952228) (lf 3288473613)) (node (lf 131404458745999) (lf 8486430109994477797420) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 1044959917650018318) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958059) (lf 8117315068041846112270) (lf 1958059) (lf 1958059))) (node (node (lf 3825410069) (lf 98965106622494) (lf 972881979022753852) (lf 3825410069)) (node (lf 34638441930775) (lf 9297996781644673400884) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330671253) (lf 1022438072430329888) (lf 121510330671253) (lf 121510330671253)) (node (lf 958515) (lf 8560036929110215540756) (lf 958515) (lf 958515))) (node (node (lf 52231030431759) (lf 13825531982) (lf 52231030431759) (lf 52231030431759)) (node (lf 69823216672799) (lf 8855473085556978401338) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224362949183415074970) (lf 124809334456380) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139105000128748) (lf 7674674279463350894614) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 756688309946728580) (lf 3326247) (lf 8560118000500578123808) (lf 756688309946728580)) (node (lf 12550774955) (lf 981902372551442462) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 131956697071716) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229124) (lf 5534689832924518449166) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1204243) (lf 3473755) (lf 1044926379994873894) (lf 1204243)) (node (lf 91882494649641645356941328) (lf 9372080991117006307372) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8781650092016033906830) (lf 1044959918052671508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 882783596854083598) (lf 16980484325) (lf 16980484325))) (node (node (lf 1269787) (lf 981880385338818606) (lf 8117540274411494113342) (lf 1269787)) (node (lf 106115288703129) (lf 126455917625396) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038389123694614) (lf 1044959919126413348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 936830091722719252) (lf 2023603) (lf 2023603))) (node (node (lf 12013838499) (lf 1080983766396960858) (lf 12013838499) (lf 12013838499)) (node (lf 35738222010401) (lf 119859653066816) (lf 35738222010401) (lf 35738222010401)) (node (lf 6376087639) (lf 1022439174357893188) (lf 6376087639) (lf 6376087639)) (node (lf 1040497) (lf 8560145016600784257046) (lf 1040497) (lf 1040497))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 8117288053041151606810) (lf 1335431)) (node (lf 1368103) (lf 1135039056553410672) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 9371927887421373104206) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 6051171644292049518604) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 11610988683) (lf 3211577) (lf 8560226086891635212320) (lf 11610988683)) (node (lf 130304007577765) (lf 1144052852273938462) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832722061) (lf 1022413881831981068) (lf 14832722061) (lf 14832722061)) (node (lf 108807456308923179341512744) (lf 5903651735997144842254) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268876947) (lf 3457387) (lf 972874282441343024) (lf 10268876947)) (node (lf 3959873587) (lf 8855364992568851546158) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 1022407285701640218) (lf 14295916691) (lf 14295916691)) (node (lf 16175194287) (lf 6124994653782087483412) (lf 16175194287) (lf 16175194287))) (node (node (lf 14832378005) (lf 113258757996598) (lf 14832378005) (lf 14832378005)) (node (lf 1126002723126591642) (lf 14362001462) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076798002144061472918) (lf 1022435874480783408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443416757) (lf 8559982887014198624278) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1613957) (lf 3293461) (lf 7969849208440028119066) (lf 1613957)) (node (lf 2751782949) (lf 1144008871808172062) (lf 2751782949) (lf 2751782949)) (node (lf 125908377182403) (lf 125358553464916) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241853521) (lf 7969714092754625363980) (lf 6241853521) (lf 6241853521))) (node (node (lf 113811198697611) (lf 3178821) (lf 7674674287159932289060) (lf 113811198697611)) (node (lf 91277957943849737030778894) (lf 11543167020) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1695823) (lf 1022407284896333838) (lf 1695823) (lf 1695823)) (node (lf 909387) (lf 7674566188674247294990) (lf 909387) (lf 909387))) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 8117450199120411656248) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 139649654702126) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 1022407286104293408) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 8560009907512451268628) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 34636831121423) (lf 1144016568994218042) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356244535) (lf 8855364999165921312826) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584816600607743361050) (lf 124807320944700) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072827) (lf 7010510428015306260502) (lf 2072827) (lf 2072827)))) (node (node (node (lf 598041) (lf 3244321) (lf 8191102054232423186464) (lf 598041)) (node (lf 15637749925) (lf 12482723870) (lf 15637749925) (lf 15637749925)) (node (lf 1035941177349128326) (lf 126458467762266) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892579) (lf 8191147079233580695564) (lf 1892579) (lf 1892579))) (node (node (lf 5436219409) (lf 3244369) (lf 8560081975002093977638) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 9298113870836938735660) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606508239) (lf 1022408384810631188) (lf 131406606508239) (lf 131406606508239)) (node (lf 1663147) (lf 7674638246268285353998) (lf 1663147) (lf 1663147))) (node (node (lf 5973155865) (lf 1089566) (lf 990899676335603772) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 9371810779537410097204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406036) (lf 1022408385884373028) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 811091) (lf 7969786154746709934100) (lf 811091) (lf 811091))) (node (node (lf 86441664369572064459407374) (lf 14228185172) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117039) (lf 9372026955618059157562) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389369947) (lf 127558583386172) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 8560117995003019984918) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1812062219) (lf 3440943) (lf 990879885126238240) (lf 1812062219)) (node (lf 11745452171) (lf 14630469662) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 9298240003512342544486) (lf 6107553867) (lf 6107553867)) (node (lf 57731273252903) (lf 7010429358823966933006) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3422773267) (lf 3440993) (lf 8117423167627042734118) (lf 3422773267)) (node (lf 106114751783057) (lf 98967723868206) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436465169) (lf 1022408384944848918) (lf 5436465169) (lf 5436465169)) (node (lf 16980484269) (lf 999877188910546958) (lf 16980484269) (lf 16980484269))) (node (node (lf 10404224882845061103626) (lf 1135002772669693998) (lf 8117540278809540624454) (lf 10404224882845061103626)) (node (lf 101716906541208) (lf 9372026952319524274228) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610110881991) (lf 124805710315558) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 1044916484390223892) (lf 1859795) (lf 1859795))) (node (node (lf 8338730055520019054755) (lf 1035953267547095140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362575905) (lf 126456722931776) (lf 4362575905) (lf 4362575905)) (node (lf 6376054863) (lf 1022438074980466758) (lf 6376054863) (lf 6376054863)) (node (lf 1024065) (lf 7969930271034297679894) (lf 1024065) (lf 1024065)))))) (node (node (node (node (node (lf 155659) (lf 3260675) (lf 8560262110191096102934) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1135032459483644004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96716463925156082222497824) (lf 138551351017536) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8523603999) (lf 1022439175163199568) (lf 8523603999) (lf 8523603999))) (node (node (lf 10403045515) (lf 3244337) (lf 8117423164328507850784) (lf 10403045515)) (node (lf 33538393350181) (lf 15301640222) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794251) (lf 139654083887216) (lf 1794251) (lf 1794251)) (node (lf 128108608413863) (lf 5903633721598635327502) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403111059) (lf 3506533) (lf 7969930279830390702118) (lf 10403111059)) (node (lf 132504104607917) (lf 1144009971319881774) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948497) (lf 1022421579084578838) (lf 16174948497) (lf 16174948497)) (node (lf 7584211023) (lf 8191210130727875624974) (lf 7584211023) (lf 7584211023))) (node (node (lf 14698373275) (lf 954862086109429812) (lf 8560289163674697580624) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 1135009369000722486) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804250415255) (lf 1022435873809694758) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 8117540251321749930004) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1335443) (lf 3260685) (lf 7010555466210603302938) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 16912539772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 131955220676686) (lf 14161600707) (lf 14161600707)) (node (lf 139652943790286) (lf 7010402336126691033100) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 1417357) (lf 3391803) (lf 8560289137286418513952) (lf 1417357)) (node (lf 1062946280693907596) (lf 9297942734051098345516) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832771213) (lf 1022424876948422668) (lf 14832771213) (lf 14832771213)) (node (lf 132506789404841) (lf 7674539167076483022862) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117110136316053) (lf 3391859) (lf 8117504237917893689392) (lf 117110136316053)) (node (lf 12148170899) (lf 8855419035764380090414) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 124804905009178) (lf 14698569875) (lf 14698569875)) (node (lf 17114718383) (lf 8559964871516177481748) (lf 17114718383) (lf 17114718383))) (node (node (lf 120957017735316) (lf 1089590) (lf 120957017735316) (lf 120957017735316)) (node (lf 33539064504365) (lf 15301640246) (lf 33539064504365) (lf 33539064504365)) (node (lf 12691760790363645214744) (lf 124806918275128) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800631) (lf 7010483406417541988374) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 581639) (lf 3277079) (lf 8560226083593100328986) (lf 581639)) (node (lf 3825541157) (lf 98959670804510) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 139652204838996) (lf 56630687948871) (lf 56630687948871)) (node (lf 761889) (lf 7010501415318493364236) (lf 761889) (lf 761889))) (node (node (lf 927837190347636870) (lf 3342661) (lf 936838887815741476) (lf 927837190347636870)) (node (lf 97318524477583) (lf 9297996777246626889772) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 124804099702798) (lf 52232104501263) (lf 52232104501263)) (node (lf 109412288176133264657432618) (lf 6493992582353198022670) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 117657878806662) (lf 3383707) (lf 8560226100085774745656) (lf 117657878806662)) (node (lf 828761849185206420) (lf 1035926877187260468) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 117112149942421) (lf 124805307662368) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587504) (lf 7674584206371291693076) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 52228882915351) (lf 1135012667535654919) (lf 52228882915351) (lf 52228882915351)) (node (lf 34638576148511) (lf 117660227125306) (lf 34638576148511) (lf 34638576148511)) (node (lf 121510733373595) (lf 108858295500860) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389566557) (lf 792716001816215574) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1384583) (lf 3260709) (lf 8560081971703559094304) (lf 1384583)) (node (lf 1400875) (lf 981897974504865822) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 9372026973210245202010) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280644) (lf 8560117989505461846028) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10805715085) (lf 3473751) (lf 8560118003799113007142) (lf 10805715085)) (node (lf 62125695688749) (lf 125355869110316) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609439662223) (lf 1022421578950361108) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501029) (lf 7010591488410552565774) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805780629) (lf 963864887317676076) (lf 999917870841004092) (lf 10805780629)) (node (lf 31339772813353) (lf 116560312827956) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775721031) (lf 1022421580024102948) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 7231952420594004721684) (lf 2056437) (lf 2056437))) (node (node (lf 10625612834976808763408) (lf 1080981567373705302) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 139650796044462) (lf 113262583201856) (lf 139650796044462) (lf 139650796044462)) (node (lf 16980353243) (lf 1022439173955239998) (lf 16980353243) (lf 16980353243)) (node (lf 1148555360443678942) (lf 990874387568099350) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 6493974574551758274586) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 1135033558995271782) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288670369) (lf 116562057658446) (lf 106115288670369) (lf 106115288670369)) (node (lf 52232909873183) (lf 1022438076188426328) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 13624369291) (lf 3473717) (lf 8191237162221244547104) (lf 13624369291)) (node (lf 33538124849165) (lf 1135033558256893982) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 1022395190134030348) (lf 13893197963) (lf 13893197963)) (node (lf 9076870067985174806694) (lf 675618013457858574) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 3506535) (lf 8191327237512327004198) (lf 14161240211)) (node (lf 7084346957107568115856) (lf 9297996778346138517550) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6107603027) (lf 972859989528608790) (lf 6107603027) (lf 6107603027)) (node (lf 7449927727) (lf 8560226076996030562318) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805797013) (lf 1035926879268028468) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124557991190806554) (lf 963883575726948406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122609976533143) (lf 1022418282294476848) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 6789095455934860443670) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 106501) (lf 3244303) (lf 7969822186842263846938) (lf 106501)) (node (lf 127005338443943) (lf 1144052852877934716) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042054213) (lf 8043744303011894837332) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376103969) (lf 7231790286609372577804) (lf 6376103969) (lf 6376103969))) (node (node (lf 25840603750411) (lf 3522875) (lf 6789194542823244169252) (lf 25840603750411)) (node (lf 34637904994343) (lf 7600869300864496861228) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906611341) (lf 1022438071088152588) (lf 15906611341) (lf 15906611341)) (node (lf 128108541542568) (lf 8559982882616152113166) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 30238650343447) (lf 3539315) (lf 990893079265771576) (lf 30238650343447)) (node (lf 33538930286629) (lf 8855473078959908634670) (lf 33538930286629) (lf 33538930286629)) (node (lf 46734814781461) (lf 1022425977399590938) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584161873) (lf 693635710502256660) (lf 7584161873) (lf 7584161873))) (node (node (lf 18144022454295) (lf 139647037456438) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723839311925) (lf 16912449590) (lf 68723839311925) (lf 68723839311925)) (node (lf 119311374647448) (lf 1022431476971077688) (lf 119311374647448) (lf 119311374647448)) (node (lf 17114783975) (lf 8117288050842128351254) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1630343) (lf 3408159) (lf 738678303845810208) (lf 1630343)) (node (lf 7046897705) (lf 1144013269854748702) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768226848774) (lf 125358687682646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 663585) (lf 7010510422517748121612) (lf 663585) (lf 663585))) (node (node (lf 3288473615) (lf 3260743) (lf 7969849213937586257956) (lf 3288473615)) (node (lf 96218744414351) (lf 9298023798844391161900) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 1022435872199081998) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941675) (lf 747675607495917582) (lf 1941675) (lf 1941675))) (node (node (lf 3825410071) (lf 3506559) (lf 8560289150480558047288) (lf 3825410071)) (node (lf 1098977826827436180) (lf 7600896326860307644468) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704738771141) (lf 1022425977802244128) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085497268139327664) (lf 747678906030800916) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 34636696838159) (lf 1080977169192976462) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705567) (lf 125356808634426) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956933029675210) (lf 118753900298300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389369917) (lf 8560081966206000955414) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1253521) (lf 3227943) (lf 7969822190140798730272) (lf 1253521)) (node (lf 3154468875) (lf 1026937269984591902) (lf 3154468875) (lf 3154468875)) (node (lf 5973286981) (lf 126459138850916) (lf 5973286981) (lf 5973286981)) (node (lf 134705812644005) (lf 1044912086343712780) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14027071633) (lf 3359067) (lf 972868784883204134) (lf 14027071633)) (node (lf 91880723694654925561987088) (lf 9298239971626505338924) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8781587041621250719886) (lf 1022435872601735188) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980517101) (lf 8191183109130111352846) (lf 16980517101) (lf 16980517101))) (node (node (lf 14563942553) (lf 1144008872412823596) (lf 8560181067388035842110) (lf 14563942553)) (node (lf 11511056563710617518104) (lf 8486529193584326639668) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 103367511432038939215151174) (lf 1022435873675477028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 8560117993903508357140) (lf 2056439) (lf 2056439))) (node (node (lf 2617548835) (lf 1026940570734198874) (lf 2617548835) (lf 2617548835)) (node (lf 35738356228129) (lf 9298113881832055013440) (lf 35738356228129) (lf 35738356228129)) (node (lf 16980353237) (lf 1022431477776384068) (lf 16980353237) (lf 16980353237)) (node (lf 9408965512754617893054) (lf 7969849206241004863510) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 7231844337501482516506) (lf 1597573)) (node (lf 8412526037914533249156) (lf 16107217008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624206496) (lf 9371909873022863589454) (lf 106115624206496) (lf 106115624206496)) (node (lf 69825364418591) (lf 1044959922884509788) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1206973497100812292) (lf 3506487) (lf 7969930276531855818784) (lf 1206973497100812292)) (node (lf 97318390292645) (lf 1144046255204073502) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832771275) (lf 1022405085738827788) (lf 14832771275) (lf 14832771275)) (node (lf 57731273498665) (lf 8117243010447808053262) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10182981044251920580612) (lf 3260777) (lf 8560118009296671146032) (lf 10182981044251920580612)) (node (lf 1466419) (lf 9371810776238875213870) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1044959918186889238) (lf 14430150867) (lf 14430150867)) (node (lf 16175194343) (lf 8560289127390813863950) (lf 16175194343) (lf 16175194343))) (node (node (lf 14832328853) (lf 1135006071204577332) (lf 14832328853) (lf 14832328853)) (node (lf 1126004372998078634) (lf 1035944469373550646) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8191327264458147414166) (lf 1022424879364341808) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549813) (lf 7969687076654419230742) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1155205) (lf 3195157) (lf 882790193923850266) (lf 1155205)) (node (lf 1035923583082487942) (lf 1080958476085461022) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11953940565910847266820) (lf 9298122900026426048596) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 778321) (lf 7969669056758351577100) (lf 778321) (lf 778321))) (node (node (lf 81605370723237347941498886) (lf 3350935) (lf 8191147092427720228900) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 9297969755648862617644) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472298791052) (lf 1022399588314824718) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 893027) (lf 720654009731645454) (lf 893027) (lf 893027))) (node (node (lf 47832447049751) (lf 3219847) (lf 8117423177522647384120) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 9298239972726016966702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 1022439171539320858) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192074449) (lf 720657308266528788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18144022421519) (lf 1080966174210916410) (lf 18144022421519) (lf 18144022421519)) (node (lf 11658900736126696767540) (lf 9298023806540972556346) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 104576584825608357357961290) (lf 1044959920468590648) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1040507) (lf 738672806287671318) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335889) (lf 3522847) (lf 747685503100567584) (lf 335889)) (node (lf 15637749927) (lf 138546787041310) (lf 15637749927) (lf 15637749927)) (node (lf 127008023044291) (lf 138552827412566) (lf 127008023044291) (lf 127008023044291)) (node (lf 811075) (lf 7010555458514021908492) (lf 811075) (lf 811075))) (node (node (lf 5435957261) (lf 3457359) (lf 6789194543922755797030) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 113261241024556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945543) (lf 1022399588717477908) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859787) (lf 6789194530728616263694) (lf 1859787) (lf 1859787))) (node (node (lf 5972893717) (lf 113258757996574) (lf 990896377800671292) (lf 5972893717)) (node (lf 31339772698647) (lf 9371783757939645825076) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 1022439171941974048) (lf 134704470204565) (lf 134704470204565)) (node (lf 974947) (lf 6789194534027151147028) (lf 974947) (lf 974947))) (node (node (lf 86441664369572614550798358) (lf 1135020364855738446) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 69823216607263) (lf 126456320278586) (lf 69823216607263) (lf 69823216607263)) (node (lf 9224371956382669815962) (lf 122052435230780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105000128732) (lf 7969822184643240591382) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1138699) (lf 3440941) (lf 855771894291857440) (lf 1138699)) (node (lf 11611234443) (lf 14362001438) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 138553766936676) (lf 7047159881) (lf 7047159881)) (node (lf 9003074085041039229092) (lf 5903624714399380570126) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1543675923) (lf 3490139) (lf 7305766428382346068006) (lf 1543675923)) (node (lf 106114751783085) (lf 810743594062610478) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 1022401787874983958) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 891790796243042318) (lf 1941733) (lf 1941733))) (node (node (lf 50029859659787) (lf 1080959577141149742) (lf 8191327250706466537534) (lf 50029859659787)) (node (lf 864792845361676440) (lf 9371981916323250487348) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 122610110882003) (lf 1022413883576811558) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 972858889278554132) (lf 2056419) (lf 2056419))) (node (node (lf 11476983971) (lf 14630821978) (lf 11476983971) (lf 11476983971)) (node (lf 4362575929) (lf 9298140903429819285568) (lf 4362575929) (lf 4362575929)) (node (lf 6376087631) (lf 1044959921273897028) (lf 6376087631) (lf 6376087631)) (node (lf 1040449) (lf 7969876227838769135638) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 8191075029336124031002) (lf 1597575)) (node (lf 30239724199971) (lf 1144046255808168048) (lf 30239724199971) (lf 30239724199971)) (node (lf 5570617411) (lf 125358150811726) (lf 5570617411) (lf 5570617411)) (node (lf 140202699612367) (lf 6124958620587021942796) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1155211) (lf 3227961) (lf 8117540257918819696672) (lf 1155211)) (node (lf 130303739076749) (lf 6641611587432091074604) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832771269) (lf 1022418279878557708) (lf 14832771269) (lf 14832771269)) (node (lf 13282128667113555558440) (lf 6493947546356924235790) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12147925139) (lf 3539307) (lf 990888681219260464) (lf 12147925139)) (node (lf 3691405347) (lf 113261375242286) (lf 3691405347) (lf 3691405347)) (node (lf 14698602707) (lf 1022408385213284378) (lf 14698602707) (lf 14698602707)) (node (lf 17114718439) (lf 6789077440436839301140) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832377997) (lf 125353251864630) (lf 14832377997) (lf 14832377997)) (node (lf 9224227823600260169882) (lf 14630469686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798001593970114710) (lf 1022438073504071728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041811574325428) (lf 6125039690877872898070) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1105927) (lf 3326229) (lf 8117423161029972967450) (lf 1105927)) (node (lf 3288670247) (lf 810743593928343582) (lf 3288670247) (lf 3288670247)) (node (lf 15369674949) (lf 126458065109076) (lf 15369674949) (lf 15369674949)) (node (lf 761945) (lf 8117288045344570212364) (lf 761945) (lf 761945))) (node (node (lf 783705509597364358) (lf 3195205) (lf 8117396144929766834212) (lf 783705509597364358)) (node (lf 97318524510375) (lf 1135001672419295276) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232238784583) (lf 1022408384407977998) (lf 52232238784583) (lf 52232238784583)) (node (lf 909355) (lf 7969714093854136991758) (lf 909355) (lf 909355))) (node (node (lf 118207768879251) (lf 3441021) (lf 8117459206319666413624) (lf 118207768879251)) (node (lf 101716973625493) (lf 9372080992216517935150) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 1022408385615937568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 6125057704176870785044) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 52229017165839) (lf 1080969472745799744) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738356244511) (lf 113262180548666) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825607806998102042) (lf 104461859536956) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089211) (lf 7674593214670058078230) (lf 2089211) (lf 2089211)))) (node (node (node (lf 598057) (lf 3277089) (lf 8560036935707285307424) (lf 598057)) (node (lf 12416589993) (lf 1135009369000722462) (lf 12416589993) (lf 12416589993)) (node (lf 1035945575395639430) (lf 9298194960918998990938) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859779) (lf 8560081960708442816524) (lf 1859779) (lf 1859779))) (node (node (lf 9731956877) (lf 3391829) (lf 828753594928267302) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 117659287601196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609573945487) (lf 1022413882368851988) (lf 122609573945487) (lf 122609573945487)) (node (lf 9224444023323630321834) (lf 8117360104038119899150) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10268893333) (lf 1105950) (lf 972891874627551292) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 8486430114392524308532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 1022413883442593828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 811059) (lf 8117360107336654782484) (lf 811059) (lf 811059))) (node (node (lf 1318945) (lf 1135023663390621780) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 138550948364346) (lf 140200551866543) (lf 140200551866543)) (node (lf 68725718605909) (lf 1022424880303865918) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523604031) (lf 855766396733718550) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 9597722763) (lf 3457327) (lf 999887084515196960) (lf 9597722763)) (node (lf 12550758563) (lf 1135026961187029022) (lf 12550758563) (lf 12550758563)) (node (lf 5302214667) (lf 138553901154406) (lf 5302214667) (lf 5302214667)) (node (lf 108203214782563847118798918) (lf 8117234003248553295886) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10134659219) (lf 3514795) (lf 8560145025396877279270) (lf 10134659219)) (node (lf 132504104607919) (lf 9297969756748374245422) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716465226540187664) (lf 1022413882503069718) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1941677) (lf 1044913185855340558) (lf 1941677) (lf 1941677))) (node (node (lf 12550627475) (lf 1144009971790233646) (lf 8191345269503022563398) (lf 12550627475)) (node (lf 105565532782744) (lf 138550545711156) (lf 105565532782744) (lf 105565532782744)) (node (lf 135804653084887) (lf 1022421580158320678) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859763) (lf 8560145015501272629268) (lf 1859763) (lf 1859763))) (node (node (lf 1351717) (lf 1035953267681312868) (lf 1351717) (lf 1351717)) (node (lf 35737953509409) (lf 9371981922920320254016) (lf 35737953509409) (lf 35737953509409)) (node (lf 8523604055) (lf 1022439174492110918) (lf 8523604055) (lf 8523604055)) (node (lf 925761) (lf 8117504223624242528278) (lf 925761) (lf 925761)))))))
set_option maxRecDepth 524288 in
private def p35429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9cc01652a781de1422952c32b065248b291cc7bf0e4e48e2951c7b9063a05e48d885b911cb22bc45d88f890a34a8c26686490c9e15cc0ed88e512662142951c8d511ae24cc49188e510a615cc32681daa5431efc3d7871f0fd148363d6920ca53f1ef43ca85ef0fa54a7607681eca53715d4942c93311c949e693c87e891b323fc46c5211a4224a1294cc0f100e94a5e45d88aea52b0bdc16c529385ee0b72948c895121b248c48652118de24842947c7bb063a0f1c1c3528da37624e290ac7bb077a4852945c5110bea16da944c7bb02f217ec2dd5287877e466a8ccc7c323314a0e91486dea43b195490e528181c6030291dc6d70efa1752906c13706c1465e223867e8b3b1674406480b887200b22cec59d15fa09ec3e1880b072e0f648cb480ba41a1f0c405520d8dde48328ccc39710171db43ea47f18dde1f522ced2830b3a4a0c0ba87b724761f0c3f887f316fe4a0440588f10be216e437d91990a1e2d9a928c50109dd1fc6928928716fe1bc43f852878df649462ec87c324a21f645bf5251a4a24a0a942c6fb16fd4a0e40685f125054a064a49280a5071f0c3f98b7f0fb21f5c367876d07394a065258713247646fc5a4527f890e14642f185d4a32b1f0c8c9839d232a0ca41959230a36f1f0c3eb87d90eda46da426c9351099206e40d8060a3271f0c36e827f0502464a44fc931113d228e47d88a2a4fb14442b8527b8de21d1293cc775072d49de09b8fe8a4eb1c743a5491d923a1b1a939c7190fcd49c638e82d8a45f1f0c3c08329065648bc2eb526f8f8617443c0839e9277202c49d526d8f8609ec1ec839aa4d709ec36f5269887e12c2923d24711c9499e3b687810ab949963e1827b07be1c9c1cb87750fdd251e37f8946a4c709d44a3c0a7054d23be4a388eea4c31c4c8df525f8f860a040c5839ca4bb1e542f787d6a4b71f0c37d85f10fb11f6e3e187daa4b31ff45ac52578e321fb292ac0b11e0d494e09b8ff2a40301849008370a4a317742ce524f820e051a926c5a30ae1146e28d851d0059492e130830ea48704dc1e882231f7948ee921924b24762daa925d24b249a2da2921d24b16d2490c5b5924d8c16292a921c5f30f86490c0c385d6a48749349218b810be61f0c3b987e6a49b492c5b4924317021c945b086151495492e9218b811496492c392860516c1492e9218b810f6217cc3e187e68b3b061c5b545978b3a1dcc2cb5249844643f2923c93312954916247848b0059490e3038a4a8d07195434152418cba1c8422c87b30d1d48fe2419226a477123491d8b60a47b1ec43f3523b8c0a292a91cc3df0fd148de32e86610465465e3fb8b5891ef23dc8cb91be901f203c47b5235814e0aa2919c93d11e148c6249922f892200b2916c489090a00b28dcd1b911e110a60478429021e00b2915c90b129548a632f86610059489e37f91eaa44b1bdc36f48a783f208e2440c65b0df247aa406c7f316fd131632a88a71156202c406887b1212247415e8683098a1b1a408c8111101488e43e890b9266242a910c26d056d487e13482e7056d1fc63f88b78a43b111c341521b921a248c47352198fc2482415b52178d8e23d4491891ca42b0c741c3521384da0c741c752118ff22de2907c50d0add48363fa8b78a41723bc4a3893890ff248c43f520990fe248c4a6520781fe04aa902c04d04621c8c8e8520387da0daa900c8a11037248440d51ff884211721a8c03b04a207c410b4347868e1db41a851fd809a094c1628230a3f720dc8fcc93710b5041606981e6820704140818782a3ef0c8c1cb51f58eea1e042ca457f8aee15fc3c151f3807205a403a458d8d0e16328f8c1f1042947be12e86aea12b013c212848308b542468f586df0f820632846d08d212a1194848508d88d611c484651ed89c6109422d446388c6118422f84d7084212c2231c4e308c547ae3e182750dbd47a60b891e4a3cf1c8424186de8b1b01342c651e5809a095403a51e387c21c9c1f151e184e21bfc8e9c4870dbd0006122800900020a1c10191d305dd477e49b88848b1b08d4015845e8b1316342c48782a3bb135c28451db809e01d284ec7310e6a42728ecc65d0f7e1ebc3c151d7831e0d3a8eac19b069d474e4428863926e218a8e6c04d23994746128804d03e208d28e7c2c52395473611a801500e9472e0268253046d232649a88c8a3930e3c0ee91c7914e24f442748138f6a22942dd838911de1d5440989390fa122963da88a5115a204c407893911ee16e42dd87530d721f428e2c72707ba1fa28e1c3cb016207628e0c7bd0dea1e4c3ea51bf8f6e1e9c1ea87e0924b46fc3e889391026229449283870d861d8a8dfc6b70d761d8c1c391bd925224cc45451bb928e22928dcc80b129146468c885d6a33f1f0c8cf466b8ca61e3c374866aa36f1b3c1cb51b586460d3a33ac65b0ce91f6e1cc839b0eda1b3c3ed51b38f82121c2ea51b182f20e3a8d7c13703ad46b60f4820f00e946ae3e0851f0c3612342e751a98f82147c30d848d0bad469e32d843f0cf546964a491a3927a229a8d0c31b070d19ae100866aa33f09d41cd437b82f209b42dc8761071d0de61bd807306f146763dc850f0bbe16da8cdc7b902f20e2a8ccc7950fb5465e407894ea32b17543c0839ca32717548c8c5250a4e00b2231c42508c5463e037807306294636136826b1549) (ReplayFast.packedGroup 6 0xdea492c7b51249477e1359316a363012498851a18cb64bf233fc6550cfd465e1e392a2a3231f048c84c1787a24c0a5a6c7a9232d24f63df9278926f092c9014463809e118a49ac7bb236124ce1d88b4c92631f0c96c492f8f764682496c043182d24ae37992f492470134960492184be477a48fc7bb256124763dc928a92371c2490f49178dfe48d247fc3c524250e2e3dd838a8ccf194c333411580620452102c0330409081e0198206840700cc1014433806a10ca218c035086110d601a8434813300bc04c4095805e025204bc02f012d026e017809a827b010c09e413b808604ea09cc043027102ce02080b2816f010405b40b5808202d205cc0410171089e0228226845301141144225808a089208dc031023510de01a84368457011411541198062046208bc031022d112e023844a889b011c2264449808e1122228c04708a1113e023844e8d03195434048df927a237a007c921001d230e49088c290e3248443848679242219a413c921104d233e49089169113248444448cd9242233a402c9311009230649888c090df24c443748459262211241cc931107122ee49888cc913322ec44c48579176215a474c8ff11d1215647f88549207248c48e488d92662232470c93311c1231e4998902916f22dc4634919916e246a469c8b711a523ee47d8918916b23ec45a488b91f6222a439c8fb10e521a647d8868900724dc40148bf926e22fa400c935100121ae49a886a8ec724bc3b1481f925a1d8a40ec92b0ec51b1e48f86c680c3207c0304817903a018240ac81700c1201e40a8060801f201c00748099012003a402c805001d200e401800e915f22bc45d89510fc14c6630883cf02f20e243b087b707161b143ad86bf0fc22524478c93d11e216fa1c3c7bb070d0e3e3dd838e87131eec1c4438d8f760e323e8c7b50fa11f863db87e08b771ee42dd45bf8f7216fa2dbc7b90b6d16e63dc85b88b7b1ee42de46698ca619a2268c04f09a14b1e02592c6a5ab1efc96a528180924a02969c65d25a5405e2809016a5f31bc497c52638dfe498a957c271255d495e3df92568fe31ef43f852738f7e49ca91ec7bf2479229e02688a6a40b0944902525d8f7a4972903c039240d47fe02791fea49f012c92751f78f8647da8f6c04f23d947c612891f08b1b095c2c651c58f7e4712118c04d046108ce0268232846b013411a4239809a08e222fc04f08bd1176027845c88b7013c22d4461809e11823f5c7bf0fd51fa63df87e88fdb1efc3f647e78f7e1f9a3f7c7bf0fdd08de0268236842b00ec10a45d38f82174a2e8c7c10ba10e7e3e1839e8baf1f042eb45cf8f82173a2eac7c10ba91f5e3de87d683fb19840fe442b8cbe10aa061c0490185031e02480c68d1f197434741438096050a0a3c04b028d05160258144818b012406240bf809202fa060c049018104ae01c812a8283012c0a046778cb619da346c65d0d191a2e32e868a8d13197434442138076084a10dc03b0435085e01d8216843300ec10c4441807a11021cbc7c3072d0e663e1839887371f0c1cd439d8f860e7233cc65b0cf119ee32d867a8fb31ef43ec47d58f7a1f523e9c7bd0fa54c1e0249306979b1ed45e6527f8f8249fa7d4c03b1f514b9637992e4a4771f0491d5237809a48da98bc3ab262b05e4452919a900320040075313a5be0af2988c0bf0112022c36f442788be197c2138782a61f1e0c0889308a61b1b64140827f0f064c2e2908523005941e698590790c9241ea985c64f0c9a457a984c6d90dae02449144fc7a1b2444c1ab8fc6a60f039426a930689a31344212845ca60f022c06053058092013416d4bcd8f721eec5e653038e26186405891bf24120af2980c6e904020a4297fc6070bf229fa97ec6610db2085c15252fb8ca61954638437782e20dda80bc71b090613c27d4c067003a085a75dcebb1f52070c80b501da03a3ebc0e18ec0a5f31c6c280874aa5ef195438787ab04461a0297ac307055542a685c8fb706ae42a2447c88f10f3248c43c52f388fa4672978c039007633946b283331b4d4bbe38d8746a5db088c87051a184da4682975c2e3056d4ba638b874691af248c46b45798af21e0a973c7bb04da0f141c34905866e2414491888ea42b09ac1d19214a5cb00dc01d82f904e20a92971c29110ef240c4998876a5c31b543a55083a106192484252df90fe22aa8ded1bd0ec54b761008d64a5b708f46c652c9a592018296cc2c305920e7a96bc0612592026a96ac7190fd14b4e38b868aa5a31c7417f8746a59f248c48248199262206403048dd91ba0182966c16300e94b061628232908324d442051df82da4b02493c93d124e1d8a560cb4d15820ea45564b4d87560ecc5a64837926e20da411c82323be0bd2965cab907522b22964d2c5102d305e07b813a982717d42fb85f9182d17fe2ff860318254b1e0b28140a3f347e441148939266224a494c93312521d8a415c9351055486e48688aa8cff1ea42b7921b0cfd4b1649b8822a58705bc960c0ed00e94afe077807493e3010c421813a93df27c44f78074a57b01841028863102d4aee8d1889091bb206449888dc90cb24c443252b981ca01d295bc17100e94ad617f8418a5670c341858074a56309ac1d5838aa55f0be4956c71d05b9158e1c588e50b7d156e2ad876b0ac54aae91d85d50dbe149c29282772553)) (q (ReplayFast.packedGroup 6 0x9bc09a541987be09ec91c8775073d2fce1ed9416826b319409a8bf2a68f1e249a3541787320e6c3ba86d50fd15056413883aa8270c6c1d08388a82301bc189540f84f60e7a9dbc3df276d09be2f8826ea81b168c621540b820e050a9fbc7fd19114f76136919a84df16d41378c84a7b71e743c153d78dfa1f52901c71324054ef6100878f0cd14ee6362838ea7630ea4497538b87b64eec9de87d4a6e71e5c3ea5349879609b449a532384e20a9a97ac27105b949f613886dea4cb05e41c6433784020cda92ac50f0b71494e108834e84df1ff41374c6782524ec2624c1db26e630ce23e8715099d09be1378c0098331eb40eb864d24f909be642826f18c53036111920c97ab491436f476391321d8a5e0c8110d8d2c9e4438a7b913e0dc209ac26f026a319c53d8bab07b6499459383d117821fbc3d88c4927ae494a5e0d265164e29ec36a872507364d3492a8c18977b1e6c9a44b21a61a0e72137c26f15252c2e390938a936b1e6c33a426f84de4fba4d9c6c10b6d20263c586eb27ed09be09a8bab10120fa49c49337281626cc3d8826f07761faa4d9c5d9186509be9c485d9247a4cb438085ed04dd202609a844587b60c863f587ed0eea4ee215dc07f005909bea0587b5279209bc2878c0d16422f0423e817927b909be3da93db136a26cc5ea8bc116162ef4111847d263e02c447a88f3264621fc46b890d27ea0af415d84cf25ee0c7c190826f04d20374222824d25ea2022a05c7ab18f530ce2f687b5279230cc9ed8bd8a81347fc2af540787b24fa2a02c2f7082d500e38891bea8031eb462953ff82be050209ac135190923de0bc91970b721afc47b4c678fe6319a9fec2110ced04d609a93eea45748ac97b53fb8f661a2a9fcc7ab04464bdc948d29106b94fde1d987d0a7eb19543d58928a7e70c8c1cc53f1878e2f729f7c7f3190d4a2e38a928aa7db1e74094855ea7d70a041cd53e984f647da9f3c26b07564a3a9f2c0b10e2a0ae29edc179063a4f6a9f1c0a70dfe09c417b82a6a7af051c927810907314f263c48c42826b2a4c09a8c62979b0c749064b2f80e616ca09ac5ed179a4a842ec8bab279232149eb8179063a0f1c3dc87bf23be04d439391c50f421dc43d886231866120c8cb85b904ce1b0c47986df12521bfc3c48ada826b1ee45908b2f0f12143c32a87ab02694f5e3dc93d6a7932f349e48bd9276e2cd29e4cbab055a4a845ec93c90c42120c39287e9127a1dd43678275073206640c98417082a097c188850301c613bc93c84b4a7930f442ec86230f621fa436a839b02ea309c23e93c90b7623d432788d727a12f365e68c62a7c3110c2b9481f903e15c29efc1370f5a4936286924ca62f1a3c2219316979b17b45e653dd91fe23942dd4bcd87b62f341ee85d917562f649eb8b34a7b7465c2dc86c326d54f5e0bc826d27ae465c3108c32a7b31b7415353d784da23fc8cb88ad0a1e203c9e38c0c986714442878c32a7ab04dc3d685a324f94f4e09b87ad24f94f4623e80b10e2a132a9e7c31d07114f364528388a79705940a253c988fa02c42dd81d910ae23e29e3c47d25114f1628893c384da465a9e0c4830c454efe12a8236a77b1b24367893ca7771d943b687e927731b541cb53b78e4e09ec49e5283844643a20c5c18b03120e5494153b582de16ca9d9c79d025215729d8c79d06954ebe0b6837ea2ff15ac8bf53ad86460d2a9d5d005036e3c4a9d4c16102814e9e2968928a74b01bc2d953a3830e4e5a9d0c26b06360e329cfc3a304d60e2a9cec7290dbd4e6e0b785b0a73309d41cb5397890e17a42ea539586461e0a46ec8dd09fd4e4e0ba926ca7230224063538f84ea47da9c6c27f0502146a9c5c45909d54e263d7871f0fcd4e1e1ec9350a70b1bfc05384b6a7071e444945247a48e15c29c0c80f0b714dfe0c3839ca6fb07d4109537b830e46529bcc42108b54dde2f18519268a10fc2d8816b0ac1202e09483251016158240fc8e9103d4dd638f87af0d1e1a2412b86b2a6e7110c096859a81e70664079537184ae08c29b7c431116e01829b6d1b109dd4dae407881ea6d3021c05f5367820e4d960b18140a6c705c42d8536182e216ca9afc2630d594d7613a839ca6b7098c358535988fa1444484890f2466236447485bf099e070c2ba535785ba0b7c13c8234a6ab15bc94288f2a6a7222c40b535184f60e5a457c3cf115e4c629a7c31b07114d3604380c6a147416c33e90a2a697205c44582f2a69308441a4520ba4161f429a3c6eb0fa14d1628c85e3087e15629a1c80310594d0609e933f9082201a99ec7990ce949a637b9268a677021c06042fd85fa0bec03a53398bc614642e7533787ba4cd639387eca6671bdc3cc843f0ce94cc607280c4a64711f4991919ca65f235c47a532d8e4a48f2995c5f126531bec3ec53278afa16c2992c6fb0fa94c8e47a88d709954c8613086aca63f143c98ec47d0b6d4c6e182830100e94c5e32784cca62300a40a05303820e050297ec81725eb222c17a52d98b2e16542918140a5af1b9c3e852c18b4215ca958c26d071d4aae39287e691ab2354942856ea547038c062528b84d2240a276c6d309d949e6210845e826b24a447985b8826304c409a921f9002201a428c60510a1131638a84c4a43300bc96b52138f824aaa2b1c7bb0ac5480e3db9218a3931eec8e4437b8796) (q (ReplayFast.packedGroup 6 0xa9aad4c33102aa0452ad3c14b2b4b03dc09c4b718cb62dc2ac4c1112451561eac38df708da382296dd58925b635d2ad1c3351581568641d8116ab3f037cacec07f017d566e01d803705515666069959780f60252acac65b0cc2515aac9c16b0a9a16caac8c0dd019e333295ec65b0cba314c95e8c4eaadf55bc5ba558f866a2d92ac6c3571689562eac58ce5065e336aac5c33106663592a1bc379286e0dfaac4c24904863572ac3c47508e237baac2c0d301b632aaac1c819102a2094a3dc83728f55606018803519d155fe19f952eaafb01fc06155438e66550aabdc74326bd55e6675856b19ad55de395935eaaeb01c40378380aae70ac466a5571987a1a4c61f556f8d262de2ab6c82b016555ae2338814aa5f196c330952eaad319946a65567829a04eaab2c0d925f9558e02380431a1555863268d5aaabf1dc43be865d0cbe166c2cc84d708b9557629c8b64aab7556c32586451c1d556e70286411c05551eaa09546aab31b142de55578cb6198412e8216aaab552c6a655539a9a14d46a9555189be5162aa7c5f50a2216e2aa6c65b0cbe4974220554b8c9e37baaa4c64f1c11152632d865f0a9211028d0c06900e203ac07891a0aa8f35443248d52aa8b197432f857d08bd550e15882f0aa8319343278e02aa7f0c0c1318746aa7b0d5c67c55278072549aa9dcd7519ea0ccc6db55398cb6197403386acaa6f35843328daaaa6b35546d983ff1b3d4d4e9a982eeaa67382439a8da2aa6305c403a825f04b60a92a97c25b042d54b60a98243297554ae6a18d3d06663362a94d5291a8610046a05529880610146c74e119bfe38442b58d14aa4f04040409228aa4b1da43e9438991f24a5c1c455238e86524aa90c185030200b29fec79b27f9547e36486cf05b951de0b29476aa3b1084220551b891a13c2a8cc2550469481e0af9206aa2f07c410950d9856a4362a8ac25304c21a32a89c32904fe0e5aa88c68f26e21a22a87c67b04ba19d2a86c6f7087619eaa85c6ff055139b673690cd05124482a84c0e901e212d2a83c1870bd24652a82c0e126d1540e3a0873b0dbd48be3c0922eaa031b7413f828123212c2e2418501161553fe24385cea9fb19743d9874ea9f7157c255855ca7b71bbc9b9474f8a2e4f6a3a6c74f0d921d325a6c655169953e63c085c10b96464c1cf54f78f621faa34cc2490d3153d630e87eea9e7058c0a2522f8bae124c91754f18a3e1652a77c5cb2329479e32e91e6a34f1e648d354ed81aa0bbc04a92c5110953ae38c923ca9d3097410d467f888e19faa73c26b070d53963ba8348a9c7084437c82a2a9c317b421f94df8ab61584a6ec5170b61536e0b794d981de07b2a6bc327023e0d2aa6ac5190bca4ecaa69c18724fd534621f8560a99f061ca66c51f272d4ff637c93fca9974bdc111891111320d8256cd4cb15b2177456e54cb8bb6178457254c983865172a4dc3330405042e08581090f0520ce2418729293512ee469883289671b2436984b4895f12ec36684b2893b12bc24e86dea98f0ca413f839ca98b0454a61c36b114620f2a4cc465083a045ca4c8430a98319f411348758cfa089c22788d310e952fe4358225055a02faa5ec02f01ae201aa5dc0d3005e010c07b94b9a8d22052a5bc6cf0dba12daa5ac16d01c25132a59c73d0e6e1b7aa58c6ed0d5d52be3cd867aa95b234c42544f382260ccc29a855f069a2d92276c4ed09e51a6e38f87ee85e3205c44582f08d33011401981ef0d32089c4358861100e1a6c1025489a9122182a55c6b1295301cc2d854a780de16c2a08c0732821529609c800b0449528ea4c8116a673121c99c54a18eca1dcc2ae549f95b6168c56f549d8bda1572a4dc6ff24f9526645b883ea57b1a4c628469980661a6434992bca92f01c4284549588d62062a49c0f10a11524636686dd0545523e1b98410a91b1bf43cb87d28933126425486dea917098c359454f82ae03dc2b5813c8a87150c2a78782a90f052c07b81d1022e521c05a481d921a2072a44c86b044d521e41c882ea90b04343c1548381ee045aa40c1f5042d51fe1288230a8fb19c4359486980ba016402f820310d220f4414947b822a51e60038094a8ef16140a1547588020dc2a39c869105151c607c8116a8df135c2c7845aa8db24b4a35c84328d320dc08b546790d220f2a32c35703de08a2a2ec07928b9518ea0a8096a8c30454a0e813aa8bf01e405b545d816a20b4a2dd2c5012d516603f80df0181515e12c8216a8ab1e74094945386960d3ca28c25b0429513e0769438a89b00f403a54478f861ef4499944728972d6c56783a7176d511e3e187bd288e51265aa83a3156d511e3e187bd288b0eb41d08ac6987317842ee8c38a887147c2cc54419eb23d0c1448e2ca87f2b341d58bb4a87b03ec09c543b80fa02d2a1cc16d03d950de0b4834ea86b37ec6c3867d1c2550ce29981168d47205c47d86a2a863058c1bf542fa85a2bc41d28ac4a85b0ec41d18bdea6174c2c2cc542b822200b2a14c26d05712b060f7820285370a6c10a4aab99ea0cd46ba4933958224cc1d283af1555509e01e80370969471e1e5826d2386471c1c554258fee1fcc6014c178446305a9fbc4430ae930169fb8c04a84705840a2542181c20312a0fc115283b20dc421541b87ae319638987e084df070c75c41358be217a41378c650ffa) (ReplayFast.packedGroup 6 0x10b425856b19df641f40db8fe68cef1bdc33b56af82d604aab16c3ad2c595ab612a8232ad570b6416b872926754db636a86d90dba4db2b54d1491eda14d489e526f8a1e16f22e9d26f0dba174ab53d1f5258e167aa87d50f0d6219d29acc70d088e4d6434156a5804a14a2b51c67b2a1e084ab50c90d0d055a7e183969d8de61d2ab48c26d063a088ca72c35d056e524643f8894a4631d94a724669a9e605140af834a83ff1c7417c86f30e8e0a8c34881ff0589062e24386f1031517463d38b98858b1b9c3c38668845b1e0419392310bad07f62e88273064a08240fe82c5045a5244b4885cf0ed650da2e8d69d2a4217442e98527092600b2b4ec5250922173ab4dc487014e5a6637f84b8ad2f00b4027967cad2b08240fe569386464d72b48d6910f02173ab48c5d30b9e1dac2928349041254825e0c47d17824f92b47c6ef25aa5a363b287d4ad170eb41728269260158c613886f30dbd18663898619016258c43f054578dfe542ca2b82a6ad131f643eb86c92d0f1d943f452918f56088c948869325ed539e18d83a729cd04c6021813096431f0c590418b8f86062a2d3c1570b4d4dbe232936ea8e708f4a39433d82d20cf2a62c155298953863cc94e0a6b3183c9ac530d8f864c32213c04f084d0dee3dd837aacc711dcb3155e180fa5782a64c0cb299152ee0a694baa9971eaca6554ef8b8253ba9bbc79926ed23de30888f6915f1844457567f863a59fab3ec71f2cf95a1637787d8acbb0554b2e52bf80964afaae7c1552b9d578e06895e2abbb11c4aee55d182a25742ad1c23d2b4554fe379953ead07054c08b545d81965172a5ac2632969530612194c0a937091ca4d54258fea509209ac5f302694fbe3fc93eeacdf0594b37560d84ba5832b40c4df266119c612e8670abdf057caf7547d84ba51f2ad5c2632c152b0611e8ac0a3431b2c8d0556d8d9656aa5a6c70d1699517e065945e8537096414d54038c32500a9a2c799268924b60a5892c9247094c49148ff8f7623fa441c0cf05e655b4441566b81be59aa061c0e3018555f606f957c8d371ebc34d520583e248128f8c03b23e159fe13583c9070d59f63d79510acf706dc0dd8eeeac9b0c9cb2652a9a45a4a940bf839ca41348249f25213814e196c243921309721b7c0c0818508764aa2991c2f926454f4630793d0aa1b1e6c10889172a1a09dc139802d064e047c1a75679890e17a42e9567784ea59d61ed893cace746e43f052b784be4adab38c2590425592e3a1964aacdf161c0a1566d88e60374403455789ae11822a3c5470aae1e0ab35c07f28b21ca405f56698f661a32b33c04302a220624dac213136a0852b32c0e509be4cea338c671042d50ce07c81572865598e127966182ba2062b2fc0e326d1134602780750a12570435384d0acbb0ccc08d565b880a079ab2cc40505e9595e9ba86aaacab1b2436a82a2aca7222442f565184c24a62047c08f011a1b7ab27c0f104c21d0c188564d864a00b2b25c2610d6551fe0f8947eac931c6c24196478de21b7a0c4c18900594afe0b092bea5770c741b092bb070d59163d892d4a72b1f0c9ca5643a6ba47acb20c18302fe48a2b1fc6f10906405cb1ec2cd05bf038c8d842d785be1b5416b563b8e120ae2b1cc7d70fb21e5c90856378cbe196c2205631ac620762b1ac0e1267558ce28f861d0b9d58c642a894eac5f1c5c344562d840242c2a35c0f728d5520e0a5948298631994618562b86662da243ac0c1017e12f41568874a90b043ca42562780f2589a72ac0cb1ca9469e37b91a6ac5301cc03881ecac4f032c04b5625824216caafec2990dbd12fe25f95fcac4715942d8562182d616c209fc13f2bd5587e2739458ac3b234c03042ab81ca0aaab0dc52b0b65586637c873d0d65585e19983708557136c06042a185421b3c155545b80f20164a2d48ed82de23b2b0ac13d2c2752b42265611823a01d2b07c16f2bad583633886aeac1705c41be55d5889a575421a560989ae116ab03d3ef190951a60b885ae91db006c00992be8b4f169ca3488ecac0b11342b28144a3f704548fd81e6ac071c9c950951905b1580603d8096abff1ec431095d2abfb119c22455fb84c601d2afcc5e50a321752afbc0c507ba18a2ad2c8a3109151ae0a5946b2b4957d603c80cb0169521e0659486abe705c41bf55f184ba476aaf7c0ff028557b639287eca92b011ca4a55eb8026006c03a55e98022006403a434186820cec3c1547ba58a51eaaf3c4d70afa116a9b7c047083a4dba1a1c2630d5d0cf6095833d06861e0aa38c1bb2acd02160a994708107020c04286deabcb1604aed55e3898606fc05a551784a2545aaf0c1c3056202caaefc1c3287552e601894b8abbb107433e844aabb70594a0555d98a2e167aaebc03701ce01d226ac4d509c21b7a218c465083a112421895d5917e232aae9c7250fdd4cb6310932c859b0b0c16686deaba315ac09d5473813251cc56055cf81f20ccc08a466f8cde0d42ae6c8730451572e0158440ab93041c96355c7847a07bc10355c584c6096c33b55c3829603dc0e3946cab831424adfc6f10971030e04482c3018556f603e80b2ab771bf4adcc7690fa956de66e867d19d556d62b58d16ab67021c91455ab8db256aaad8c3c714c937966f386351bc956beac58d611b4e0cd467055ad819a3332ad5c2a92b2a)))) (q (q (ReplayFast.packedGroup 6 0x106ab86c31d078e06bc1c746f58dea5c32bcec307128e1b54bce57c98d4a19e2be3c811057947d63df87b10f06167c8fa8165021605022dec3c70b794b9e18e92e6a8c303dca3057c584da0e1abe1c6fd253d4ee68d1923327715f0641c9482a3c31c6c27747238f82197439191e0ad3710fcb4d5653aca6079a5eac71b17a92cae1738b2aa7734ee42df51b982ea49fa306d7b50c1a46e2bdfc50124e95ef62168560af7709c415157b984e21c7417c82d8a91307bca448206af6f1bbc94f527b8e3649eabdac7110c1a1f82309c7110c261f82bd9c27105b55ec636686d30e8d5ebe038806f06f90a7614b829d0dbd5b160c796c500e95eb620d91fd0829207632a881d25ed5eae17f83e6af53027c24484b6986702c4619574fae9e5c7abd3c275061d5d0638e8744aab318943d99740a35b1c648d645bd863a1ee40bc97770b7a5562bd2c307128e1b548d656b78c3e1234b5b972aaf4704240a357a18de61d1abcec6f1060e46b4bce8746a51b4a341c3579f87564f9c946d28d0fa15da638b9768aef3182cbbc51ad8de60c1cb4f80a70a0e5e3449591ad08355c0e0a3924f2e055e7618385e9014e251cb4d892b2f3709cc33857998bd64dea949c72725255e5e0c38bf2af2b1b5436792f90a020c2cbc9c6af0e895e460378310af1f0c1c931578d86ea0dcc95980750a0e1d2abc5c45308555e262d9859aaf0f1ec48e2553f84b65954a9f5785844622a4449835c936724fc49c892911de26ca93dc50124f55e0e0858146ad435a84473566d900259b290dc8ff24364bdabc0c2d704ae4d5a60bc269182d5dfea2c9665096d5da63769768aefb0e3ca13c175272d4dd68e882d8a4271ebc38f96f30f82121c37f969b284e484c9ba54f18c3a53c2aacd559071d5dee1958398846f095c11b5779878e0c743dd850f02f25ddc2df91bd8d8a1b048de8934aeef0f1c18e817922755dd617f92f8aee70c1c97c487790ee4c02bb8c2e306c61062bb7c3cf29cd49d617f9274aedb1bf43ec4901a3762402bb5d4f50da658cabb4c6a50e8d5c863e085e91c1e5c8478857678e3a1f043788524aecb23d4b7bc47d2ded1fae3f487eb0e4a188abb1c307082d5d8617f82d6aebf1b54153575d8bd253fabadc6ed0ce95d6621d842aaeaf067cbaac6f3054d4bd617b82a728b24bd29bad37926e95d4e2f4969aaea346ec9325749834e06b4040818ca7bb038406052178ed2196c8f88348845b485cb7641fd87964f7209fc18726b9028e379861d0a3e09c417c92e5054e4c1415180a303fa083c104819903425d241169751027e04420ffc27103fd4f5e3cb93d6aea31b7424884932b3600b2a46c5eb29195d3e3699748ae9b1874a75572f8f621e0a8f1d72f23c65c7aba5c6ef0fa54fd69fa88a8ae93147c30e85d6ae8f58cc369971eae8b00ec01c834eae871c9ca7a55d38c3e574aa7ac7b129e95d0622c9510a6531dd43f745e78bce4ca2b9fc2230d055cf63e0871d23c15cee17192f8a37346e498e57398a0e4792b9bc71d24d558c638e9630ae6b16642cb852108b958feb1f92f8ae671efc393926aae63061c9f9572f8f6218743f5572d8f7e1c9c8f0572b8c3e4aaab94c6fb26e55c9e1dd92d49df33744b908ef8ae4b111c8be572382ea0762b90d39123a55c7e30e923cadd717a4b6c861f2b3e405a292c4870bd24e5c91d85250a4e5bac36f5427807a00dc03495c1284d5b6637885012db1421e7828ff1036e421ab8ec501090612d2b67d6c10c1e5c64b6788f907f2215c8e1571b85f209c44a3571988fa05e41df860f0ac55c5e280848327095c5619182752c86245c10492a8a83f03dc0a5941eae2705bc0f6571187be4d42b82c5db2e095c3e38f8688a4fb1bf4add927c93e3200c0a589f0ae1b00f401d867aae170f7c9f457098f621652b83c0e123615c162fb931eae07149c9cb57018caa1c3423e8902adff1b5c3c156f5863a1e24b7a422d864a08b2b7ed64d0f055bd628696f4adf7177c92a526f8bbe49bab7cc32307395bde38a8902adeb1eb449256f3809a013c3474871844a21c442356f18bbe5bbe307931e9237088c48d54f18f6253c2a0fd41f02715bb60bc96c0a447195491156eb84fa09e401656e98f760c7490a87ad237952de05394b7128d57163cd821124a62ef4ae282a1014647cab73c02b08765a8ab72c6c507155b8e22084aeadc30fcc1ff90808b7b22a42de86c11251488e3d489288d030adc9118680ad2b0c94b4a56df8e3e1ebc34556dd820204aab54d2df27c944ee3dd88f311f224a494b86c3071d3d9e89d8f672d513b168538ec503a23ecab4ac2732d295a96b52818cadb700ec01b82a0adb3120c25b56d780520632b6ad4850319494e3cd9252a3a71bc48e956d380e601bc18756d1868e0d2c12c879b04295b3e9f296c1246621eab66c25f061d5b2e7d681d11d7d5b2675b8fa503a241fa89dd6a90a6614e489d56c79d823ebc0e890a4ad875b0c7f481bf1d1d5b0e0dd81b71df959eeb3d96c2ad8b083c1a34f679ece14c47b556c3a0e63e8c0e88eb4acf759ec7ed81bf1d193cee8089073038e3e8a73bcf191e76074473b4e339c82386c0e88e32ad83143c307847d0b7d5afe0df8e8aad7b01c4037837ead772dfc1b28baead7309ec1cd5501aa0248bc1ce56b78ee6175aa07c3df281d5ad612f837ead67) (ReplayFast.packedGroup 6 0x143430b941b129660cc49449498f2e2a644818b3b0f3a311498b8c690c2205e44a4941b0eb64d24456880f2ca925263cb879d188a252491996558bb6495298bc797045a59cc4818a9916761dac3b294272eba60442f98c2b262e506c4a491a311fe2eba98bc0b10e261d6c3d1838f18fe22ac456871710fe235c42a82bd2386087498b53e98d5e1d3229ec50d0a794c6637996550e95240e3cb931918561c4430189032e7a1c1e38387e092071e5c9f48bdf1292468cb50879727d22f3c116879d188a59cc5ef9319120631a45118a273071240e615847d0e221edc329970511ea240c37487f715e24f8c6035319845a1bc43cb93e917be1e746228bcf0f0a1da43b388330906140457886e9305a31a454c861102f24c6445588ad2e824b3c407869124aa199c2ec96b2a6331bc498c83a324ea301ac16c797045a4fa45ef96731446289c54c83cf305a60e6bb38175071e60ce18e8baeb05b1e5c1168501179e1d9c3b4883315e21ba424186f10f0a22ac96797410d22199c21685e9096114f62d1853c929b2534c15d403175d5cf63cb93e917be5a861e48baea7d309ec116871d0f2e1e7462287690ece59248e98c2b18d21c4423e850f27d159ce3cb879d188a099c35f86c52d4231a4287973d15e209ac1348bdf16764fa69f496f907762a640ba8baf0c2216fc3d39672ae7b08b43cb973d16760be41338946ae7b1e5cb508c690f3a31142ed8797175e1e9c1368bdf271e0eec116879d188a5a84634850f04ce1da43b3860d2d8b592461556a18f2e5a845ef876d04ce4dfab50c797045a1da4136826b16765cf45785687ad4215d2b19c5a318ad4eee1d58a38845b08b43f9822d0f2e1fd464247078f4e2eba116c22d0ffa1c1c11693bb0ff2309a9ddc22d27761fe460053bb845a1e74b6293bb30662f3c32987852c6660ac629850d0c02168cb4383db17b2207c5d55687b0661c94b43582ba65a60ca9eac5fb27a95cb662595d38a1a168c40f53bba77608b2383c22d0e0e4eee3fc8a928e0f1c1cb198bd9045a60cc3fe93bb18011c1e5e7822d0dce60cc3c287650e0e574cb9685df2de2203c4a187d1074a1fe4ba1cb35238a3002b96d5d30e0e08b4c1987850ed258cc5d58b3518c65cb457685e12f3d58ce3fc822caba71c1c11698330f3a310c591879d0eca60aa383c22d0ff209b41e580b1045a60cc3ce876b18862eac18e870718c6121c2f4975d272e58cc2f981750996314a383c50f0bbe183c8cb422db0662f3c32987970f3a1e143b28c45190a2a64c168c07045a31a4c1c95d31856181438392392e862f7cc1dcc570a1a168c5d7881f8f760c7409b87ad103d1c1e3cb876b15322cec38393a317bd1c1e3cb87652ba630ac3b583cb0e0e2ebac1cc7970ed608b46348a990eca0eec1ed83dd17be2cec5d78707306f5cac6154707863a09b430280b12eba4e5c30e817518ae132e09b91c8845b2f3c370879715321e7462286530eca1ee4c1b8c2b0e0e11f48e28b3b09960f6c5ef826d0459132e37086530e0e13ec26558378f2e1e746228a990eca4f0e392850f238a4aac3f48b3b0be60f6c2ed8bdf27862ebac16c797305960d647f8b98a79f0e949e7582ba38a1fec5f64345814e1dac3b487670eca4e5c1a2834106ea60aac19c79730634fbc645582f8ffa3002c16c7ff1909132e3dc847d2e0a17dc47a88d71206132c13380a923ee2f7c136826b16764a4c578581b82a647eab62c7f918854d1e22a9510979f1e6cc0d87fd17f21e6cc0d8bcf0ff231d25e7c79b303660b45e783db2d892f3e5e7879b14062814bd24bcf8f362f3cc0d879d187a2a1c57383ab305e17849a3582f927246ec9f38ba6b05b1e6cc0d876525aa5b163f98c78868b17a405396c5035a0d14091982ba6360a82b62c1e903d65b12c14c71d23a5609e1ee92d4b04b029cb8e58238e7e1b7ac10c4f72d3d10460c78410b03f1db43b58187073a1b742eb53bb87b64eeac0ec6f12e6d606e3cd879718ed6066b69929cb02f038405f58158d2631dac09c40d0e9560462f491aab01f123430f85ceaea710e4ba9580d860e251ac05c3072ea95b5604796d4b0135054a4158078946156ac02c6ed090610fc28085ed09610afe12981f7057e08c2a52c8d7099d21be422886f2949600e03c80b2b00300f402480e3256d45de3269176afff120c28084b0a68b4ce432d93770afe4d12bfec6ff04ea245c053843f04164aa425c57fb87ca4e62bfcc1290f3a4eb29cec27b27395fde288860926395fd607b94b8a9c709c417c94e2afe70ea41d28b5caa7f0c0ca9f5489847a522290bc77f242d5cde3e19736adcf1bdcb7351d38f82474aaf0c0cf2bc1184e3d28612ae3b1bc4b8e527d8f7a49f29dec6e9277952d602494b489e70d8c279480b8eda202a43ac24310e95fc61b997d2af770bdcbdd49058dd24ef41008904afdf1bc43a357ed8d4a4ccabc2c31d2f0a4b9abf5c7af23895fa611d822694830f1452057e787ba0bfc20957e5902223aa46cc8d911591ade28785df13661f4435b86b9125223cc8ce57e38a1e177c2de570f8f5e5c3abeec3c72fb95f863b59396afbf1cc46c857dd878a2912bedd2732fb31dccbae56a984da5aa497357d78a0213aabeac3ab268d5f4e12e8346af3f1bacbcf57d1874e2bd233bd47f0ced5f3e0fb8238af9b1c64b4f57cb84b2)) (q (ReplayFast.packedGroup 6 0xc7e58183c91619028e3cb834514c60d145c5834511be181407e879d17da178418f8651070608b438c8bcf0ca61e14ae9979f17e22b34a7a80a307c10d16116876524e617cc96a83bb238a0c7c38c971f11be19443ce876b068a29c45918c35173209b4058831d026e509c8e44345845a1d9496a83bb063e1c64b8f865101fa17841a2895f12ba29dc52a96f5075646b451c434581fa17843ce831f045a1c64b8f85ab0eca471446f84bd068a2c0c5ce80b10b465c821a2c0fd0bc208b43b292730be60c7c38c971f0ca22f3c32987852ba65e7c4f589e9068a2b7a18fc651063e08b407e879d0f0a30ec4fc89f717ea17845cf8a7d2f3e46b457148df8ca20c7c1168bcf0ca61e743c2876511be30ec60d9273265a2e7c53e85f32e59237e328822d0e322f3c329879d0f0a1d94939971f2e562e442f98c15181e574c53446518eca08b4328831f0f2e10bc98b8bf48ca31e5c18f822d0e321e743b5876517962f0c5da92d524e65c7c8e2972b170a0eec52e85f3178e2c345df85a30a1a04dc3d680b10ae223ac42b942703b90c7e3cb87650f3a2f3c329822d01fa1ed437385dd063e194423e878511be298c30796f103b623d447c88d710ae4b541dd88e1176a0f7c58980b125164f44566864f2e465a4a470c7b507561edc566971b1625237e18f847d01fa2f3c37387b5045a194c3c28765085e49cc8e285f3233a076c47a88df14ba1edc52148df88fa467447a88d70e321b9c3da865311be2c3494593d130422b1246fc7b507561edc4bd8979235a2a923dbc26d2ded194623e8bed085e47145e18a71164609b4bb29288863f1e7418f8a710f2e194418f80fd0bba08b43b292d5265a298c1dd8a77085e295452e977327765bd2328c31f14d114f63fe8be689031ff4531431f8f3a03f42ee822d179e1e1418f84810ca21edc29e81790bf649523dbc6e711ea203c96789430fa20eac0ff932d15ad19462ee932d181e2c7c28785fb04da465c5c8453da65a303a240c31f09024cb45df4481863e03f41168765085e1ff49968be6863f08b43b28651063e12043db431f8a1e17ec3ce80fd0bba16d45e786e7045a1e143b281790b7223cc40788e112861f441d292d524e60eec311831f11be2fc429e842d3049237ebb9822c8f6f08b43b287970f6e237c5df97731769237e11687690ece1d9421782752c922f9a3dbcac5085e2b323cbc7fd01f919462fd879d01fa17741168bcf0eca30d4288879715b619440bc85b911ea23e4967929703fe60d45914797845a1d94240d727050a17ec07e85dd23be03f4116879d0eca1204328cbc3085e14fe3fe8bec890308b407e876d0ed21d9c3b28481177e26e44dd964925aa1ff45da92f908124acc09196d103e60d1a240d70b0b6a08b43b292730c4610bc07e87fd0a1e08b43c2876d0ed21d9c5f88b8b0b464f5447188df2c924be429f827f2da6044cb5a96d0863f477c56d8adf2ce62af20edd2f30bbe482a0bbd13b0b7d03f63cb8177180e03f44a689491676240c3db8c8b0f3a31143b281e3063e315c3008baf0f5a04dc92688eb10ae076c0589836863f1e5c18f8bdf01fa1edc645861d303d0c7e3cb8949167605dc60380fd129a240c11687b719161dac3b2972b24e630ac2f9942703c609b48e191c710a621fc1fd93e482ef03f44a6822d0f2e1edc64587190f3a31145e786530f0a1d9421792732e3e2ebc5ef85f32ba6315a07ec94d0f2e252459d87b719161e74622876518d203f45ef817902ee301c9e18baf185623fc47296ec82ef1e5c634894d01fa2f7c0bc8949167609b43ce8c450a1e240c0bb96cf185505de3cb80fd17be31a44a689030f3a3114116878502ee315c30581790a1e176c2dc88f311f2238494b853d273e10b4c128af082ef1e5c3db932d191503f63cb8c69129a252459d8903045a1edc64587190f3a31143cd876501fa1bc42178c0702ee0c7c615417783c617ec3ce80b12e0a23d447c88d710ae4f4427b817703b205d43a596932da616ca217c3db25a90c7e310965482ef17ec3b5876501625c1447a88f911ae215c62440fd929a1e5c4a48b3b120608b43db8c8b0f3a31145128a210e562f3c3c2876518ae4b541ed8c07175e04dc3d6860b0a1e1ee432985db0b46078c9ea88e311d64a1491988df124e215c47e96ef24aa247429e80fd063e076c3288177090210bc40080ab11b613fa4a6c797153125263cb8a990f2e1e74622822d12922f7c4a6941b18d159ce3d69778a8372ebc28785db0bf6465c135971b15e1253611687970f6e322c3b292730f2e25245ef87b719161e746228bcf0ca61e142f9861d307525263cb87b719161d9491c4903845a1e5c3db8c8b0eca5c9a3dbc79712062cec3db83d3175d1ede3cb89490f6e2bc24a4c79715325a84615879d188a506c634894917be5a4c0ba96c1101e253cc1547b78f2e5a846158a99283631a44818b3b2ce61edc5e786530dd25bdc4a656a1845a1e5c3ce941b12922f7c48187dd1446289c3cd87690ece5924140827f2caa50ac28084830e361bc43cd879d0ed21d9ca8e84ef05be4be2a15c50109061c6c378876d0ed65c7425881a10332567c27786250b1e114ca1556558a02120c38d901709d6567ca8e971ca8371e5c4a48bdf262f1dac9d149498f2e240c59d87b70f3a31145e786530f0a2a644a48c570f4a) (q (ReplayFast.packedGroup 6 0x4a9c3218ffc887b2a4c1498c6302622cd4393971f18a618045d5813728020c741e3837b25420b8463d8267088e0e3c45488ad250a21542b9864d03ad0dee549829318c604c459a87272e3e314c3008bab026e0f1c1ee8c0103c6075c42791a3279e504c64285eb2c7108866138a930526318c0988b350e4e5c7c6298601175604dc1e382210d7e1b141358aed06f6077442988d7099e111c3918c7a86f709ac57686c315260a4c6318131166a1c9cb8f8c530c022eac0ba82c51886574c9e48791190a52345bc42c5852649fc631422195260a4c6318131166a1c9cb8f8c53175604dc18e83c70c0247240ba940104424a3c0ba81310526318c9cb94f50ee65d0a110c29318c622a4942924d24fe310a098ca930526318c13683cb06f622ac43f81310c3a5c7c99693890e02309c63d80b1057a088c5d5413186f622a494288931156235c43f8a93079609b41498c6314322854629847b2e56309c38a80b127ca0af410e822118f61c7c347868b08861a440989401175504c611f8c530c0222a494288ab11ae4b3c1498c6314322854098843d03de49749bb8c85058a31d2110c23f01621c543d48447044204c223dc7af175631ec1118bcc86f70a4c631837b18f61ebcb95871f2e3e2eac97385e70bd2484c64283ab15d90dee1bd8baa887b310ca06920e8263181426684cf09f213f423f847b026215d42b985130b4a59b21bdc70f15260f2c136829318c6088c47f81752d6e309c05882bd10fa224c5e6974f18a50c868ae8f790a6a4592149d32b052617e42fb85f5190d0a4e642829316f20dec576938d27de177421e83a917b209d41ed839715262eac3ba91c5166a0f44950832118f6229c09a9248887b0fa43c585dd272a2f6413a83db072e0e6c5d587750efe05d4b5985bb11e64a8421e91c5064231ec4538135044643c29cac5dd06362a4c0bc93cd07964f8c59a538db05e32121bdc29316f23214c1783e90bba202449c91bb11de24fc1d9878b27de10f41bd8a92887b1ee4ba187b10f5e2eac6298c7b06321444911437b86f62f641ed8bab06420f4409a915685273214a8696d117b21ff46008bab27de2a4c1918a1b142e0f6c8fb86d5087a310c149928527aa1fa43d88c52887b0c8c1ed839902fe060ca89802d23ee1b64367809302525fe4a2a938d236a0dcc21e939523b226d49f687b129555b46642950d15da5b442ee91df15255436a8681752d262f640bc8a92aa1b3214a8683bb271e2f64b68cbab078e2a4aa86d50d17b24e3c3fe93ef07b63002b59c47908fa309c3929226aa1b54342ee96b318020e944528813adca204ab59c5dd27c62cd4b5985b90b76144423e87f3190f314c613932d190d5b3e2f681acad6723e494b88ff17555a8633082391b15543650d8a170dce543298bc70f262d59d6477875d2639595612f8310aa1b543463a4bcd878e2f329e7cbab07760f7c1ee8bd9279e3002ae2c0bf26d24faaab2c1b11e0d556628c85e5301d13d639284f4a9eb0e941d08c852e522de295ac3dd256950ae18d878b25194aee09b92baa2771ea489d542781261f0436b84932df9506e3e096ff0bad4f0e3d187e0a7771dcc2e587e6a7471eacbc253838a1e4e0a96fc60f0b75466e13693e525be466a9cfc09f09714c8e32e865b0d5d1096347842508b54c5e1e292e704464b7c15b4c4984e23122976c26306f94a5612e8214a4cb0ca413f839ea43b3bcc83b81b71fbd470e1a48255286d46b6049834f0696096c9d7519d9dca06dc7e8515b887612e289dc70d2439425638c967498931c9c94a4c1d87a24bb25e7c08100592c7e049803b00720d3233bc6a50cee1a2a552c6f92b89253631187e692933ddc29c915a92073afc0e78fac91fb120cbeb47b78f761eda475c17924ca1d842dc48df8a2205e42df47b78c1e05e423e87b7115623d4370c6e1269107861e5860503c2078c47041e1879605e423e88e103c222ac47a88de8dc31d842df41e183c202c438a847d079609b43dd865310fe235c3db80fd27ca0af49e886e1047e13e4ab248e182f211f48e1884f2466468c46fc5bf0ec24ac207ec65301f91e7637993228f3707cc141476790fe4882333d0952a110a563028c1c852723ccb7d817507310a4638d84ea845b0a5406a829081fb1ba494540a388a613aa049c0fd0fe6028c0498af3045a03f43fe8c09145628a4bd2409381fa1e740518c470bc22f3c37387b50ca61e143b580930fa21ff41d58c0917c2501c9d18b3d18d609a41498c2d2eca5c12149d407014608b43cd879d0ed21d9c38d96492caa5e5413f9558812708b4051879d188e2f3c07e86e70ed21d9c4a0893910f223bc333842d11c231acb828c2d2c925c74133809311be5cec14948df8146199c216822d0de224e4477879d188e23846359705185a5c743b487670e36020c46f8a2b145203f43cd83b1075630245f09407298e50acb2a48e1afc2237e333842d127246ec477822d01461bc407e879d188e17843b588df18d62a6c2438175145628a4a8385e92eba2f8425884b9075609ac1c5966503223bec0de907c91bf05d43788c472e0a49bc61684790a025c743cbc1990961199e05187850f3a311c07e8941259e2f3c37386670d2224e4477822d24f630b4b828c6b1536028c07e876b176246ec9f393a317c1194630781da868b447c77d82b121e1) (ReplayFast.packedGroup 6 0x539c36886d90cb619841f4809d00ce01244c0821505b60be423d8a1e813b30143bf87690696539c36c8a13073a02741d296f12de62c443ce87fb17b902763bf86d929ce284c1ce83e90cba1da4602834923a21b4404e8b1117c656ecb7d83e305b10276a738a13180a1dfc3b4834b06921b2c1d1809d2b761f4cb7d819d2a510276602877f163e1da4a6b92290cba0d248e8834b29ce1b643658b3f15ea027498482a7059211fc6d48d7f06ae341a509c3e90cba1da4602877f069247441a58b1f0da21b6436581012452021c5758a130706065c3e983e305c22cfa509cc050efe2c7c3b4834b020248a41f4865d069247445094b77aa7a34fa575cc050efe2c7c3b4834b020248a41f4865d069247441d28a13810e1b4436c964116220f8c1704a118db219745098a11279e320c5758bff16ee0e94beb83af17ae590cb2096f896ef19745758bff180a1dfc3b48da706ca2ddc630c349069647446394aeb8cba4f3c64194e7166630143bf876922ba369c6308aeb0696485c639c47f2ef12bae32e8aeb0cb631cc330821925ba2dda630c65d152230146d3877f270e2f5c5088a130da21b6432d86cb0cc2197c3b482f705460a9c8e88d7d05b60d5ca2c807f1a0a00b423f81070696349c10b817900e631848d48144a2bb19743bf938717ae28445098c050db21b2c3b483ab07522bac5bb82f722b95f5e32e8a1114260e8cabd8bd6a9cf539cbc4ca2b145255eaa73d4e717c15de668283571af9539e156865d29ce0ab41c1865d0cc208e41f38d7ea8030f145eb822316213016a0081712f12097c1be96ff2ef23014bc484091bd61dfc36c83970ed21b2c3ea97d72df60d3c6ba8ddd15e60a3c65981a1032a385c69d87cf070a2f8abebc30730615e26b7f87690d961f5436897858e8e60c2bbcd6ff0da21b2cbbc97892f095e563d5870f078a5a42bc4d40102e230143bf87692e8a484c51592b2af0b097cb059400aef31d1c9095765967255863fc8b3e965b196c32e8b3316721a4c59654e799022ec41118b3ca8031da4a0086cb0faa60c2a00c6610cb63014b7f86cb0da21d1c1858307042a103c3a294e715e65004147976518f2128ca7395610cca4ffcbb9c64d1be15006a008dd0aecb325c3268cacaac3558470955b7ab6e33d2ba1c6931bb95cf6b9e8df8ae775cec6a75213a42604c2ba0c46b08d2384ab9ece090cfa3612b9dcd3f0cfa356ab96c47108ee37c2b93c65d0cc25462b91cded0cca35aa9b9cd6f0a6a336a947cca7195a14d46484c058d960de49b9890e935f26bc509822313011c8e6028723251d554eaa98cd8ad4f4ffc6ad496f8db21dfc365839d032a25ba9cad3951b3955ee36c877f2d4d2c1e32d865d2af529165838b1707862912391c7fd0e45539e6b7864d1a7924069de890129cd5c2e36886cb0e8e54a4b7fc26326455bf61309322adf7196c330920eadef35041438d46a5974b2c1d983ab16ad5bce01b86d90efe549c1ce96f1013a047c91456438da21b5c3bf86cb16ae266cb218ab8ade30e941d88ac892ff25fc4c09640addb325c6a082891a7925be154896f12da5902b72c2a704295b4667b8cb9036e3462b66cb5d13961b4436b877f0d965fcc1d98bb92c862b42b59c253246d5a9eb20839cacdb01c4991563982c207b2b03cd651b260a2465155f19b3e35c41448caeab73091c1258d5eaae719743309572ab6710b42af557386160bfc11952df88fa4b7aab4c24b01b20bd2a90cd790cfa36b2a86cdfd0c8a37e2a7ac65d0cbe161422f54919aba19946c0548d8b8a189aa09d641073d50362a89636a80319346a353ffaad234f29f7c19b031e4c229f6c77f163e1b6432d86cb0cc21da41a494d7252a48a404e82a6a79f1b2cadc53c98efe1da41a5539f8dae1b2c9cf52498cc2197c924539599be14d46cb538d8d961da40cf87d2a687067c258528f8ff2302a928c257246d493632d865d00e21ab2909c65d24254926a90923aa427484c3498c80a427196c63c520f84b208528e4cd710cca37ca8c0c0072d05457615390f1a9ae027491450998cba196c3554c89aa92356a643c1072b6531d666a8deb056a3632631d5731b19314e19883332195286650c864f0c9a4602613c13117b31fe45bcd81518fd2bb63ff81309433427c3249098942f1b3c36a8746942b034c4e8c15303cd273e3fa8130921f243c3fb87fd1915243e60389098fe63022429c0ed2d991c8e3ff8c888e0304dc7e146c38f62147c28944f5891a13d2345c71b009e012424192508c331c7c3d796f289a71c6c36684d30e8916ee2888909121e48cc47497f70c7e15ba2d2c03b2be115d612a82308a27012c027859e89fb27444e7802c89f31dd4b5344cfa68602d2266c65f08b9132e1eb861884530d5c114447f81fe4ffa23dc7f50ffe302221ec1412f110a4e1498a7d06f7181c63542938bf217ec54d4131942e286c1498c630262541c5ec4131a65604c4b0342c5a41a524415e4221863a132a098c29318c604c459a82210c3e5adc99a817506f50886549829318c604c459a87272e3e314c3008bab026e500418e83c7184e088410e920d112a225c48688e92276493463d8c4325420dec0ba82c48443309c1498c6302622cd45498221015210f40ba81b10bd20a4c63187272e3e314c5498bab026e4e5c2938519028e16aca068fad2006))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac112800303de206c6b482590536329c0658cc9009201d21b7ca6115922c4434a8241008a196c330840306de226c450886b044a000c0f7881b1ad2034c14d8ca696231b2c3b481591a9a06746f987d31b8a1f3c5d74ac994c20d5c23f8d088d2b196c32e8b111a120d5cb7e8df7174e1a545d44a6186c62b4456483571a122984588caf52dfa37da530c36315a22b241a98ddf14c235345998b1119d235a419981552b0209040229200966703340698cc9194e2cb6164807f019202fa588ca610806353257ad72d08d62a76a7a8dec94c30d8c5688ac919d235a4199815504822a7407a8115107a228c530837095a31dfc3b4834b2b292b266748155048235a40f78333044a21ac44d8a6106d52a2e1969595151635a255cc65d009e268cb7e8ded0cfa37da50fc18f01fe287a54ec35727523422545c32f1b8929960b0929c94c30fdc6e24a4f8dae1b2c9a14a4582a6045251ec65d0cc208d411c91d12e4e28bc11d82ad1ad236ac6cb828907fe0bba50fc04b261128463ef809c9397056406c965305dd26f606680d9198125be01c93ee92c71b44365957312c649443a349638d960ec496849318d2604c2441c7310261104650f81af036232da04ec65b013a2ec4bc48963110610441dd8c05137a293c53097dd1262272c4b78a3c939702741dd841117625e244de8a612fba24c444186d90d96272a4dec09d17625e24441841107761b6436583c707a22c4449889bd13970bdc15149bd813a0eec208978917620f441e38b1112622d5c32d896311063014564896f840225bc54e496397a60f1c5454883a79e284404e83bb110629144d78bb10db21dfc4b189cb14ca0f1ca098bb892c702741dd86d10db2220c52282e1135e10445d88c050efe0f0c57a8963149e0e7c1b28c871a020d6c6bc49af8da21b644c0c049009a0b82498c6d10db219748e8959505b1220e5d88931013910465d8809d0822220c498c3d107822992441c4111262291404e44119262197433082390db202741dd91f71762220c1a9835519fa012c4c08b33082235f24c0cbb1013a0f141e88a60910726f436c809d077647dc32e8661126208e46028bb11af2500444189812df5220e498865d0db202741dd91f71762198411c8c051af2500436886cb135e220c55c49af8cba24c43308239180a35e44d793ec937b30143bf8769069124c649886d1013a0eec36c82d907624f3c4de4931926202741dd8c0505ee2b42498d3cf013a0eec36886d90cba24c48e882d92df60be4c184931a79e24c4508c3b1145e2842498cc050efe1da41a68bb1013a0eec36886d905b20b84024899912622bd4ad88bb895eb0f0c1de8a6095d70d6c6804ad18da21b643bf8769242e0d24b7d82d8957336dc1a98d8c953b35846ba83530762357253dc7f91765027604e8bb0945f19743308253046928b65bb8d42943f33e40e18cba8a9b15342d64a118da226f63659784933300e4330865f010e0404016497f82f217ec2ee93cc92df1b2c34892d1242525b6135928c91071d1c59643b18cba198412b8234813b1da436594e7142202746de87d5180a369c1d8888312da4bc4abd496d980a25b46d383b1133255ea4b6c77f1b4e19743b48c60910730143bf876912de3414441847f0695220e441896f1a0a25fc5808b5716ba293c4de8d93143e036406780d51a8e331c6518161284651640a081071a4e46a44b64a1f980a369c4418b0112de34144bf8b5d137a364c1258b83143e221c3fc82f2943f30146d38b0116ba26f46c9824b08fe33944e6c15514f526f632d8b7305fe4264ba18b7c92ff0fa41f1496f910630146d3877f0cba1da41ab8d7d23a20d245c04883980a369c1d8865d0cc20d941b3896f1afa08d411c82d3239e47440398257198e364c6b295af1bba25fc68288831a4e549c6518289133701e4a7648838cb601f40e188830d262a2a4bfc0ff028125be6028da7065a196c33083571a0a25bc0a0807302be085cac5496f865a30146d3865d0cbe03fc083958b1a4e555c6ee867d1b92117422f91a9153631ac0bc8be090b356f43fdc82b10b2079a1d8c04b009a5de204ecc050cb61b2c04e83b1003601947d4899b2b5e04ac94f8a2f07660ea44b789bc87630274a7383b1279e1fec053956c92db05e45b647fb8db21dfc21e938712fe0e7221ed2cb17c65f445c143b1876256ec21e89cb16ba2b441d3957b177110f621e899915720e8cabd8b56887b0eb41d0896d2af62b221d8c43d076228b45c183a12af62f8a1d8c3af07620e944cc9642887b5b34605409d9422539c602877f0ed20d2404e87fb18121046330865b0ed230143bf8349139a085403992952df6104432e8769180a1dfc1a491d106962c7c3b886d10efa1b6432f957b29ae04a4588922905b602f423f8a6108ba284c09b843d1791284e67e8d170cfa342a208c769180a1dfc1a489cd2df619748e8834b163e1b4436c838314260404914808705b60f9c2084a13939a30143bf876906961b2c23f8a13147a0eac3ea8a9c9427301432e87690efe0d248e88a13139a1df40bc8a1f2e524e5c6364a1f87562bca4e6cc050db21b2c4c089cd054d284e68f8cf706ae348a4e6c77f163e1da48784981ab760bdc18397648ff719748e886d10db2196c3308067009227344c0821505ee0b6a04ec65d0ed230143bf834923a2) (ReplayFast.packedGroup 6 0x2a746f84003910e35340068dab080600340018d2d01f236ac0aa885d022a20f445182db06e1221e0068dab110e0db45178d80910f365c0018d2d01f200346d5815510ba045441e88a305b600346d5815528e9217e03d80d50129217600687df1b55000e0018d4d0dae1b2c527800303223532001c00d1b560554089800301b2034c0668d97194e332456880370092599464395af1bea342458881bb28c1000e0068dab080600346d582db00061f7e1988dc485b7196c32e823b049e092c6fb8d970e861ab2001c00d1b5605543ef81e705b6377c32e866110ba2094458888710be227c4918d8100060ab4b2f8cc9037e06dc6fa8d092bca5dca44fc00d02261dfc3b4834d1ad236ac0aa877d1b2e227c4348ca7033237cc2b08dc5050e0ee42f08ab090d300c4144809528f6259400488691029227e36c86cb0545217e00681130cb619845688d9710be08641a882852342360417782ad05624da4664485f801a044c9e4485d801a27346d547df801a36ac0aa811310ba217c44f88890fbe35a45688d97049629141968370948b00346d5811315a2365c12581550062196c32e86610cbe555c10c83511bee0a146c0949505de37b4158845d09b633223efc85d113e0554123961685b707040de8df52cca3322006ca451b2e2a2c6a680d905b600349628b0703321f7c6534b078c8e37ca57ac4bd08912b2603c809495170b6c36b86cb0322293e0c984b8948b0b6c00688370cb619845228ca7006e020414d8d691b8a0cd40c88d4d02a6045407a80f72452012c6844a45801a4b145228a4f199201e404a82852df635a4530c28f1b89293e52782db001a20dc02480870d2a35340a9811501ea03dc9148d0914a301ac0a04a4581a629821f8c2c926d10b6e5228d4d001a4b1469682db194e0fc434a8d9687e303541f89596948b34b40a98a8a85b734b45288a451b2e0b6c545cdc501f2003441b8115065a0cd4a978d6885b705b416d80eb006e0034431814b1a12479495f8d8104b635a46e282872b45291616d803701f2003441b825f148a04540a592bf1a112916330865b05362912528cd2d01f2003441b8d4d02a60454527c32d2a5e29166b483351b890b6eaaa82db1b2e5c9c6c086d10db229146ef82d9055e365c6f787710da21b2c3b4874b0fd21f5439a8b390fe62cda522c40b05b6365c00680bb1bde4b1436886cb0fbe329c9c6819f1b8a37cc3a583fb0e6a1f3c60147df81360fc632d8661050a0a24a288d6885b7003443197271b0202ec96283f119921f7c6538079012a0a14b7d82db1ad11f7e330865b053635a400688371b8a0cd436b86cb096206640cf8d2d1a9a153e07c8a4487e3003405d883700921f7c6b4854f1a9a054c1f8803700fe48a407a8dc5110b0cd408a43f1ae4e3604006886301761f7c1f88d688fbf012412f800d258a196c330803b2a5e085414d832d050a329ca3d9597029634b46438d088a9f003443197271b0235a452783f1994e0b6e6e2828f2b4502ee6f780d701b6329c5278d4c801b5c9c42180311b0201140068d0902962a2c05d881505b6153c6f742db9b020034684814b151600c402288430176205406482db194e035406983f08a9f037406d83f194c2365a16dc0371b020034684814b151600c402288430176205407b81130ee21df43bf87770cba1da416d8df12abe109c6f6854f2ba20d6c6ef8ac91b2e03640678d4d1992012403f81912b110b6e6c0800d1a12052c5458031008a210c05d881502e2588c0b880f7029624b409e835b1bbe2b2457a8d968177342432e865f01765bfc6fb846b1bda117422f84d709b615946fa8cc903a224b205dc65b0cba1f7a006c00d1bbe02ec1f88d96817700346ef81631b02011401886d10db2197432f82e3047e221416d8b0714a202ec07080e508ba35346f78ded02a655aa528c163001a377c5838d81047e0114018865b0cba2ccc6a6815314a12cce0b1800d1666377a583c0c915eb03645998d4c910b221406480d5019e329cace8cc8910b360411f800d1bbe360402280310cb619744428a51902a2bd41a18df6910b1b640a981571a9a37c420595c907c25be41bc47df8686561a1f8c40916d9003636c877f077600341f8809d07a60f5c1e6839714a10fc63b886d10fd100366c08885160e365c11f800d1bde03741f8873505e500366c08b071b2e08fc36886d907760b640b188850ee2196c32e87e907e202743ef8df52d0200346648df7019e55dc179400d95ea21b4465865f28de37b433e94c1001a5812583c3bb0ee21b445838b5d8fd20272583c3bb1b0221b436c877f0cba197c3ef8df516da103c6a683971516552c583946f16ba37da5b6c25f28612d766f6867d04560f245eb4a8b847e090c6cb8df7160e2a2a599c40b03d92c462b2865d0cbe15b422f8dec959310245648cc901c60b249b48d2d035e50e46a64ac9836e513c6a64ab9808a090c40a4a8baa9629866a6869582da103cb5a436d81da0db41ab83531a12377c1b7c16111350db61b696fd06de2ae434a489b881a07b234acdf70cb6197432f89a717522e9c33e89311bda4acc22f845d17164cb43fb809c86df35a41b1877f0ed2059c674834d06662d221b6c0ed06c600ec12c8ad102ce2ae403a40038482011432d866114c200e434a8ac916220dbc6a680ed02ce2a2c1b6889b1142)) (q (ReplayFast.packedGroup 6 0x55464840b9894603bc01e80b9055a5acc64d867d056a32942069639081a32541b780a90ee21df43bf87770cba1da44ac929d02ce4c3a05cd6370a56128c054803d192a0dbc03e80b9105e20e44228b831926012c98480f501fe045c648436f81de07240e18ca506de324a416c4a3093e32bc32d963701de1b643bf86610ed22f240c79325081e2b44a858ca328aa56bc3e78b7e8003110c00080cb019e2df425188bb1939000632d865f0882110c36c86cb0cc220b4412882f2c4e2df424f80ef094622ec64e8bb9016e01f464a8bc907d2063c1538ca32dfe4a54ad7800119312f263be876903da063c0b7855c97730ab4158925119352df60548b7c9707520c07d8c912ba22ee2416c8390cbe196c220852b088602a436c86cb0cc22e0c416800700f201f45be84a3192a063c64882a72dfe046494a95ae905b02a42218b8316e6196c020865d016e20c4416888b258a025c5be80ef094632745e48bcf03da01cc3574bcf8e560fa41798963047e326a5e4c8390cbe196c220852b0cba1ab49af823b04ba327c64c80332cba2db46488bb9a81a32b25bec6d10dae13bc65584ab0dae1b643bf865b0cc21da49c28191271a066c94a8b7c9707196c36886d70db21dfc330876911762c1c545938503224e340cd84ef05362df61ce834f1b9a33b45578d6c96e70ab49288b731b0a0ac415a8d9b1bc609842068b070dae1b2c25b80e7270a0c3a5b9c2ad24a2128c45d8b73005e326c1588c9c9177196c32e88ba96e72dcc15692511072197c32d84410a5601046bb82b31afe2df46bc824b16da361ca068cdd2cba4f24aab8d5c96fb03bc5bb4b7381de010415882b521321d0c6ca8b731b1e2dde205943896e720e432f865b088214ac36c866104822db46ce940d02de337c0f6965d301a4a546af4b6d88d25982227c65b0cba354424f84a32c6e325c01780790196025c4128821105602dc156844f24a234fc1588d4111771d0c990444f907222ec29580411ab611ac5b68d53281a3364a418cf9089e350c0aa824f1031113eb938d5b08d6110cb9d844f0aca53ca5b6c46b00821df43b485a12cc615746a1957f1a7a0924b33847f19f12b0600184f70c862b046aa85492a8d2d8e2f684409583190c5608002969f383c2b58d1296730eac3e84ac18dae110c36880a909ee13bc5608b10966708d496d4b1195162c1e2f6963695831b5c36c877f0cb619843b48191033e4e340cd839d1baa33c49c294530cb6198410c8d71155f0cd454ecb4f16c60eac5574a8b8dae1b2c25b4a61824225ba4f9c5810c4527be3a586aa84071df43b8859b1bfa080c7074975935e54e402680670cb619744fa897513de27cc3498c7494a31b4432d86cb0cba1aacb7e874a939b38546fe856d1a2517fe04e87710efa19748ff859f182617fa4b2ce07098237fa432ce1110ca159c2b48d0a90cb37ec2b68d1089870584a0542bb8096041c4b242039c2e344c2b592bc800b130c2638df88007000c67482031be200140ce864d1a9900160018ce9000a03fc15d820313322732002cd09040637c40028df3000633a451e886493331dc43be885d8096013c2cd420390ba353415d82030b0234240028b0690bb26640268d8100ce0aec10185811a1200146f995451bda000c67486d70efa1b2c32e8769031e17543e9885d0cfa4c8c6fb49998576080c2c08d09000a000c674803914a204844cc4a51800633a4522c16b0b6528f636b86cb0fbd273601c8999a73e48a2443cc391882176c62f484d8cb6197461342bb909a0aea432c6411a9921764f985dd141d21360018ce92bde34240028df30c8e4e6c6a642bb800633a4af78d09000a1b5c36582bb1a9a1f7e0cd84b88577000c67495ef1a12001415d8df0800b000c6748197033a34b46a687df00090aee3208df282fb012415d4005829a03ec0018ce903423714653807b01a60014acc88251052208496288651116213442d817d03ce0e841fa8a3d1b563604abf8ac11ad11f7e0018ce9035e06dc69680bb19910db607f922885b71b2ca9242038dae1b2c10184b91bea080c6f9800319d2066c3178d4c840737d40018ce9033a18ec6a640bb80922662006c65d0cbe117a002c285051e0a2c6b496fb1b2d000e001800d1b56044c12582471b2e2b446b44003800600346d58155000a342407b885d022a02ec07b80431bde00346d581550062197432f88351076210440d958708ce37b422f8565027a0d5c1d88d80800b000c6f7800d1b560554018804b05b6221c41d836d000a3324020881510c61f7c6b483332b9e045469680f50016080c4b28a61194d2596330865f006e2f3a3efc0031bde0db416d800d000a3324089877f0ed20d2c006811315a2365c0208dab02aa00c432d866106a2555c10c8d811bee0a14aa14005910e20ec025800d1b5605540028d690076321c69680f90fbe0452002c887107625946cb80031bde0db416d804b001a36ac0aa80310666573c08a8d2d000a002c6438815006e218c653828904052596025800d1b5605540898ad11ad20cccae781151a5a03d45288c8686db00346d580c901ba034406b80db1b2e33246538d4d06da01fc6c082c7017d221e00180bb110d227e12982c7246d221e01880031bde0b6c0068dab02aa206c0208cc9008e37b432e865f08ba53d42738df10c6237d216dc47308ce) (q (ReplayFast.packedGroup 6 0x85c0b78041015207b41c08975135e0df4ad7895312e226340f0895487031984033865b042e102c1ee838085e71df436586d70a9212dc0c885d501ce05bc3b886d10c4e07b4c0992d4822712f4001803d0ee21df43b4849f01de128c089855d02de142417981ed09fe4922227c55501390bce3be849f0ed2157422784bd02de19748ff877105e617cc2cf85b085e71df424f87690aba113c07784bd0a1205bc25184f705e607b407784bd0a121dc427fc4ff25aa0274315855580ce1dfc32d86cb0cc21da43e9834b042e56bc2aa462b8da21b2cb7f840f0e8d15563f9899689ff1b4436c877f0cb61b2c330876908161034bf782a706964c1494a8381ab5e25c4058895485e71cac3be87690aba05bc32d852b0cba12f48ff803d0da21b643bf866100ea08ec0f683e925666034a2a82190702102cbf789632b5e0bcc6498c91193e326c07b84f186ae5312179c0cb2c4e20944148839111613c46758cdf16e60bca278d483023605546804381897a02a43b886d10db2197496a82dd0c4e5a841c08cf31bb235cc03c828f066a51ca227c16f0946127c98181aa870332a42638cb08227000c25180a9007a287c001940d0cba12f48ff84a3093e044c43286d70efa173c3b8859b0152196c3308a610252019c4f089e32ada085c4c485f712ce08046b94113a81a19748ff877d0ee2166c24f86d7031e175431140b78cba12f48ff8d4f0982131c6a88d570946325cb138825107258dc295849f0efa1da405b8cd90aba0694a4195e519f102de2518c97019600bcb1b803d0cb61984a0681291aa611a405b8cf92cce08ec10b8d3d264609246ad40b782420494054804b26064c22000c0030cba000405b8d4f23fe044c24f84a309ae355464b8d5728ba074467c94f50c56354a089c65b2a3a197493c91ff01521b4436b8d5109e255142c78d5319f2044c255863d1aa9044e29586d70d96325c25b96270aaa2094be08cd8816f000c08984a32c6e113c65480cb00f2589c410882b016e209441c945d0a5603bc05484ff1a16012c0b08a6119d60e040f68de1081636b46e481550662046a27fd627104a20e4a6494831a5e063c675444f8cb658dc251849f015200f432e91ff09ae140427f86ab089d13fe02787710efa1dfc3bb8769261204842ae94f5261d113e295877d0d961da40c787d30aba53d42278079109a32ca227c84d1c3232cc67a94871a2d044e05480030da21b5c3be865b0cba197c3b48441022647fc119844e8227000c08980a90dae1b44277865b0db21dfc3308769160e08cc9c28a8b19d64a540c8938d1ad647546e4839d155d044e119811301521b4436b877d0db21dfc32d865d108a13bc7008ceb1622067c0c880a7271a17546978dc9073a1a5c27f8c2517ae0eac56a469798422b4c1d58bba89ff00c423a80d100821a4c34b84ff11ba236c0a581571056342c6fd943b039627cc6ff48458da21b5c3be865b0cba1da48ff951d089f13c4aa2949c822702a436886d70efa196c32e87691bf247fc93c951d09e214acaa2858f1a1a08cc67694fb290632ac41d80b9904e589a000c0031582113c00080b9022608ce0cd819d1515044e00080b91c1211ac36b84430da202a427786d90cba044c6f18233145e5cf46c282e1056a2c6a119cde31c1202a436886d90cb61b2c32e87491b360b741598b1916361a4c58e411399da1b5c36880a909de1dfc32e86610ed2044c11989232e7a513c6d78ad11ada0d341998b5e8467044c0188e09008202a436886cb0e92366cac8824d0466211470181571032209444d88312972343407a9364913714cc70284ab2c4e32aa422c16d0dae1b2c2a484b7105b039c0f642339c12044c6d7873108022f92089ce090da21b2c3b4840d0e921f5442640b98da21df43b4849f01de58dc29580b92c4e51744128821107220aca2f8113046615740b781ed264a0e04422882d081a368cbf7884c905b36546738da915a259746b343818ee21b441c042338172589c410882b28be51743b886d104660e061dd83d716b908ce0b381132c6e128c07780a9007a08cc4168845031e0484094930900ce0e02422c40f08163652416c1671b1e226c6d44233a81a5d0405c865b2c4e2084415945f055a4b1441280cb005e58dc020803d0cc208cc95f92370252085c96d881516da053c6884233808202a4033823b102a2db40a78d1101fe25ba089c0b92c4e2084415945f055a209441c92c5019600bcb1b852b008202a432e86610562044c631823304aa094411d8db71aea2db4b2e8e13281a33d2089d6370a56128c24f877d0cba19843b4846b049a20544168113106205542ae81ab2b9233f4b568d00905b128c01e865d0cc22114416804b261203fc11c8cdc905b58dc251803d105a50340909309009a361c0a88cfc908b0524981818f105b19743308cdd19ae08cc12a814f19c102e62518041196611ac05c8c9d019e0934416884512b305849814845ac6e14ac2518c93031e3244418c14b2fe920b606796370a56128c01e8c95105a324c0e195df105e20e44228b82905b325403e824d019e11ac07780410152012c95f8161261203d407f8c912972055464f91e504b6326c64c82b103de02dca608873106102e62518cb32c6e14ac054803d105a325403e836f0172015405a882f107221145c18c9300964c2449080ff193e) (ReplayFast.packedGroup 6 0x191c67841e581d2198432d829b0006128c2ca803d11160794c0092b70dae1b4402784ef009a00fc0258001089e054c0018595281a1da43bf834f0a921974a8682031ada37346668d0d066a06dca308991088e2612101c0030b2a58dc2958549000219142338d711a26362411e883083cb0004445815300061654a0686610cb60a6c10196370a561524ad7811b107620f445181e506d6191431c8d711b66385412395451bfa011c46dc46710350dae00080030b2a128c2a486471c09079607480030946000402b80db089e07946d7807f113e0dac6c283531bc6226e16480be9117000c2ca940d094615240008cf10c8a33b2441c6d90cb61b2c33096e51abd0fc607183f08b2b000c2ca849f2a820002434d727108920568fc809a8bff098ca26436d80960db22cac00100061654251955a8b2b165400086d70d9612dc45d85ff1b3a19046cf45ff8006196c32f877d08821da42ae8121024a0504001803d0b2a196c32f877d0ed211042ae81252766555c36586d7096e21a440a80011176237432e955f110649e42ff8d111ade0a2404d8829258a222c42d889b1b620ffcab4810505de1cac0db81af055a493466793691a65226e32d865d26be1cacb2c48699176196c32e823b2b72091411f86ad1ac25ce46ae45ff8bfe0a243208d708bff558c90c84690bfd205646d80008b2b000c3be87692c6e15740928121028216522ffc6411bf9165600185ff2c6e1df49d9865b09461b6433088150b2a515c10c459580021974001955f24f2226c44195630946236c00184a30b2a0004066865d0cc2589c412881904762cca40ac0030bfe58dc3be87690aba048409280010006128c32e955f24f2226c46d88690002034c017865d0006557c93c95630cbe128c01e866100920394016807500ee08ec40a48dd81b2034c64e481591062054962809711b732b43208cae91375d046fd84771c01220e0ad814d1a2121a6667864119a1211602380451b051a5e5a78dfc8bff556c0004595806600bc64c444f81b656b2101c0310066336a089ce132b6a380206fcd7915d636a204cc07f010e06aa002cd491a7a227c69f81ef01ea01fc06f8cd919f20d6ca5f8d47106a2212000c0010006001465d80490226127c25180e51aaa080c04c844f0bfe356c01e86d10db21b2ca06953115a216522ffcd5b0da21b2cb7d85959a8215563a388828133044c1018d5b01ca128c24f877f0ed234f42aa940d01325bb4c00952b069a0e040d2850126750266a068cd92c6e14ac64b803d0b2a20ec41388670136026406a80091a82526cc008d428b2b3364024948319f2321c0d245558226127c275c44f1aa9080e24f8d550406113e31f8d528467098c8f94203894622ec1018c971a820354b1b852b281a5bfc66c8d4302aa026c412883902360cb4aab952a8407196c3308285252a5bb2089cd512a8e15243218d54816f1cbca9940058006001411984a301de080caa68549281a05bc01e87710efa4e6c0f6844f0a1202dc26d84df0092044c2cf444f8da21b2c2278746854b136c8ff4233840655342a4940d007a1b5c36584b701ce1b2c36887450dae1df43bf86610cbe4e6c05b804900fe00b40608191022253d42c084ea84072944b7f8549281a22ec25180ef2c6e14ac0b7803d0ee21df436c877f0cb61b2c32e87690d564e6c357960d0a02019c11d834d054a1a5c8ff92490226167c31381ed238a0312089cc870355001600180050406044c24f8233296a21a2119c65f0cb611043be8769093e15740c7927f02ce03bc32e86ab0d5e0ec4280806714c207b432e91ff02ce1dc406298270c4e11fc96c88650bfe34545c78db506ae362a101c20304650e0632e956f16e108ce36587690faa1b2c3688745109a08ca089c6d70efa1b2c3b49637293a17b408942038006553407787710efa0e0428480b709be136c2ca865d000649e4b1b877d0ed2127c2ae954d267257bc10188651896177462b4381ac6e1df43b4849f0aba059c01e86d10d961d1c434804925664a72002c03d0da21df43658769097a001424f80ef2c6e15542ae8167108a21a4024850907021d1a422c005093e15544228869999e18fc668484581de58dc3be849f0ed215740b381ed01de00f4b1b877d093e1da42ae8167009201d411d865d097a1424b0680bb24fe22ec25183e9097a1dc406080c500ee0ab4c13809d0c4e180c6588d731b420a24a764555800a58dc295865b094603bc24f84bd007a1b64330940d02de14242aa88bb2dfe07b4c0693c9252a18ac03a823b0d2e4cec0d54697996a323c6618cc1197a0554b2e833301aa5054434462b80ce4c8a2aac16f01de1b44365874703da113e0b7862b25660bcc22744ff80920e0695981ec800b12f436b86cb000a1524aa684b714a2516436586d10e8a02de4268cd4800b2944b1b80b701c21df43b4800502ce5272002c6cb0da21d1411984bd0ee207b499d80c5238a02741c086270c06001470343818bd248ea119ce090c92384a089c19b096d02de66a86cb0da21d1466680058e5e04c2000c003000202dc00196370006044c119877d0ed20014a4e42f38ee21b4420687e8800b197425e91ff000a259401e86d70d96152425b819105e61df43bf84bd0dae17544f981110d9612dc07386d90cb6198432f97a9270a00b4a2a839d1376189c33080670cb6)))) (q (q (ReplayFast.packedGroup 6 0x199464c8ad10fdf103c0f64797800214e421a88b7107e520a2a6cc910efe1da40b6816f2abe2b4464f834d2c5632621b7c003192e034465580cf193a324402a8193192a328c1b79461065a0cd4aca8c988a93000c64b8c9101ee000402a85650ad632b40b785ad0a565262227c003192e067415dc001085a080e36b86cb097102ee000842d0dae0674ae0400380b2032400080d3019a000c1019585191e22ec44f8cb3193608ac654841d0cfa0aec64980bb192a03ec0d7844f0a921134a5695668a9308ac6548001085a1b5c2b2856d0ad632c465684df02d61534ae0444f8406034c15d8c9300b256140668c8f0006227c64d88bb196608ac654867d017632540d7844f0002107402480c90efe19743b48c910a9215ac65692b715a2327c1a68c9906660d5c5a340bb800208ac654841d017659946488cb1037615b42a4d61312590aee06982030006561445d8cb3019a323c44f8c9b045632a433e844f0092321c15d444f8002196c32e803b089e27f215dc20301a6000c0668c8f113e326cac288bb196608ac654867d0092000436c877f0cb6197464a82bb0072057c651839d17ae0e1465282c92d0232c495c81b504b22a0c227c66519310aee10181df0345080e00180db01921b643bf865b0cc21da401b829b0406113c6b6807f1b9a1524698839d05760db444d834f19da378c19a8385036629222a4c001085a1b5c36587968577036c10180030002198432d829b1ada0aec3328e0904c2113c024803700fe48a4064877d0efe584408842bb81b61984001865b0536080c6b6844f113e36140f78049006e01fc91480f51b9a015436c877f0576378c1cb854910c2219c41d87ef1a1a0db44428cec8fdf015c064835b297d15260f780570cb61da4ae3820507660e9c9928bd08577000c1018b2d089d080e0018a2f019a080c15d8ccb0002000c45d8cd50cc2196c14d8cbd0cca197465f867d18dd10de02c805711f61a7a0f2c05500b2079215dc001000622ec066820319aa198432d829b197a1994064804f001a0dac26b82bb019a080c1b584d719a653d431a8cce8577334c01b87710efa196c65b859903764adc6618a2f197e0d5c5294203840608ae26d836a8407000c115819900020124a93877d2cca0aec0ba803700fe48a407a889f1176198432d829b019a01543b8865d0b3e152425e87ef040610dc66b8cf319b6337467586650cfa15b462642039a2638540dd8202886f015402c80010a72045c41a883b1192230c21b8001085a5c8caee94908fdf345c6ba897119ea377470081bb0ada165619a94608a93000c03f9280899b000421697230cfa5242115c07f000608ac940436b8cba1332115c07f000622ec330865b053603243b886d109be136c1b5822b11361fbc5088dea84571984001865b053622ec03f84bd09be136c1b580c90a9206d41154549913e00043b886d10db21dfc32e8d1f1a3a34bcaee81ef113619f446887ef073e34a45eb8873013a0f34a60422b8cc2000c32d829b117601fc25e84df09b60dac3bf87690ee21df4a0d889f00ae0324000842d0da21b6432e889b0fde0e7c04e80bf055a1524a4886652e4657746b3867d11a22f5c43983c90455152632d85f914f10dae001889f0192000432d865d1b1635cc69b8dff1c320dac332867d15050dae0d980bf0592379a0f2c1e502750a964388138840704b402a8059000212f426f84db139a37f409d841d03cb211c46684488007036446e89bd01b6366caa8863b1b410006001800103ca080c46e84a306d5080e000820302a6079400185950a92259c4a98d9f2cb6254c00185950a920004b1b852b040625bc657888b1a6a00f41528d13009657946438e15037e3342152c0030b2a15244a989631c2e220c4b78caf040658dc2958001297606ec23582a48aab1b44365855492c7254c00185950a920004b1b852b040625bc657888b1a6a1b2c36b84b712ce054c0f281df2dfe54d4082863b1c2a5994af28cd1036e344a441c0030b2a15240f289531b3e25bc44189632dfe385a441c23b049a092444142a592de080c00185952c6e14ac00082a5111632c4aa28ca8854b000400185950a9225bc4b288430d961b5c25b82032c6e14ac32e82a512ea03dca4181b71076559c41385652c4e49e465449758b2a25d46ff94f51a2925d6aa28d0b2bca34ba4b8cd3b19aa599470c496f8006128c00085950a92254c3278e0492cf216c4b2c0030b2a58dc2958203000220dc042854912ca520c4b384a312de0aec68686451a2525be00185950a92000469886451a69259e00185950a9200046578c95192618bcaf28cb092cb4b1441b9181012d258e11d824b264636da1b5c1e50002036c06c8d9a854b1654001865d12aa0a941b58d2e92ab332caa28cd286d7197415296651bfd07960f280030b2a1524b1b852b0002080c4a98caf01a6258c6fe895506d634d24b1c0030b2a15240f28caf0d961b5c25b865d23fe0a94aa294f5097a334470a8d1303a251724aac001000616542a481e512a632bc06986cb0dae12dc45d8e170406054c018846b12aa3344b138825258a525455c824f1b125c9c6d94955800616542a486cb0dae079425b88bb12a6385c65782032c6e14ac000803d0092227c6438d892a5a344a4a9c6470001222e069836b810a5054b004203800616542a4940d0002) (q (ReplayFast.packedGroup 6 0x372419a8d6a82fb00046908d9f19be03ec0e1853928d902763be819f000210b43b4856102de04f402a8cb519a232e407b85390b5a1594a4c95c312a900363bf800b013a00140be81e50efa067c3b486610cb60a6c8ea8001085a157c06f88bb001a384c6778d6f1ba2383c33283352ab9037e36b8001085a1b2c258400d8cc2002c32d829b0efa000421687690abe557c00688bb01be33c466d957919ea14c461840df800210b432d853501be38046e48d6b2e46563a06fc0f701bd079600180550002354c66c8cbb1a3214d407b80d10822045c6a888352abe003442095d11a9d05f6330865b05361df4000842d0ed2157c001877f0322354c66c8d3d1976351c1a7853500af0cd40688b651aa222ecb5340058cc2002c32d829b0006015402b80c90efa1dfc09e811103224da41648004813b000c04e8d411aa6336406780dd01ee32ec6a8822b1a9e037e2b580de813b002c36b877d0efe067c0c8938d0baa044409e809d02fa333c2b581e482fb15940678d9d001a15ac6cc409d82fa079406880cf1b36557c04e41e59982332c0f2959082fb1df43b884430b3602740678cb501ee037c667413d806e198432f817c81bf016400085350b4d02763be8001085a1da42af93951b3e30dc2ee8c2e8017000c02a8001085a04f406a836f013a557c006800b1b32350467f82bb033a337c9ca80bb81ee5262005c09d06de557c006813d0196000c0648001085a196c32e88bb0176002c517869519f232ec6a98d5b1a7e5cec6a7835b0ad6352462682c927fe4da4abf81a2801702ec09e80cb00060324005889f0a9a32ea005c0bb013a22ec1b7955f001a000c02a805900ae000406f86951aa634fcb9d8d4f083a15ac226961511a2002cae640df8176000c064854d19f102ee04e88bb06de557c006813d0196000c064865d145e037c22480bb14262ea205dca2f1176557c00680bb0cb619745d38ba9173a133408944498cba5cec5d440bb95a228bc45d955f001a19745d48b9d286a15ac4328ccb09be02ea06fca2f1176557c0068a2d0892037c27996fb09fe167c1ab83551b0635f46bf856b07ee10345f844ffab76196c32e8d171426341461383f7060e2ff2279c65b0cba13cc68b8a1309fe31ba279c4f30b3d037e51780df0f2f103494e44f3800210b432d83571b063634a48856b189d112651788bb02ce557c568800d08921e5c000842d0efa1dfc32d87691a22345c66b8cfb1a0213fc27947978efa000421687690abe167c3cb87ef1b1a0d5c6db47ef8cb630d427f813714dd1e5e000865b26e614d467a95790cca313a2cfcdb106ae361a224c77d000210b43b4855f0cb619743cb93730b3e50d42248e128f2f1dfc3b4834d0cb619745ca8b97168a1334a9d459f800214d4abc8b9c813b0dbc09e80d50196035c00180c9000210b43be877f0ed235446868ccd1b36380c44f8d850a9a36bc1ab809d03da059c2af8ced15a20d3429a8d6d06662d1204ec6cb0ed20bcc3ea809d0b331fcc5d7454d82da1fba1b7c36f0a93000421686d70d9612d2224c66517490dbe0648001085a1b5c1b784492b8213c60b7844f8bda16ca224c001089204f406a80cb198208ac6cc8cff06de05bc3b8877d097a137c2cf8da10b5a15b4295843088930dbc0b7813d0196032432d86cb0cba1da445d844f009e08ac65b8cd509e2330c5178cbf06ae11242a492b30faa309a2a4c0c92e260dba224c0010cb600ec224899e89e305bc06487ee889f1a5422788bb145e284c2a484f119aa332c33e8cbe8a9328bc3bf865b007600e458f8549099a5484ac5898a8a931dfc58f803900763634a9d8db706ae260a227c8bb0efe196c32e8a2f0d2a113c278803b007227f458f89a1131e54ec27fc001085a1994a48953706ae33ea278c04902de1dc43be92c32736167c27f84df292d113e000865b0cba32dc66a8cbf19860d5c4d18ba5134219949618259197911263328cbc86df04f406a80cb00060324000842d0cb6197465d8d41009208ac45d889f1a7e5cec1b792b700765a9c4fe436f99f219746a1835717510796aaf800c827b000c64b8001085a04f40ce8a3c827b04f4654800d000210b409e8ca903ca32c4aa2928f1922324c2b280f70006325c02a8001085a1b5c3659483106a210409d836f149e32521b7c0c9038a070c6528c8f0456139c65580c501ba0b2464e41e5827a32a46498003192e01543b8877d0cba197c2f9800d0aca16640b7845d25560274b0d8c9101ee520c41a88410c0e04ea09ecc9300021dc43be8443083a113c64880f706de17cc2b6859f09e204f464781d1098e079209ec56d000210740018c9700aa01640649505267612f40f2844903a6234c652884b05a604f464d835716ee327a278c56d0be6000420e87710efa1dfc3b48c952836071c0f285f714e90dbe2278c930006325c1b78c8f0a9232ac06e8c9d113e326c2788c9119260004216877d0efe1da40b6816f15a2327c947855f19320d34199958c89e3324407b8003192e015c06481ed07d2103c5688c9f2b5e13c22a4ccb10006325c1b78c8f0092113c02a80c90ee21b443bb86cb2cca137c06080c5002215240b781ed0a12609c29286268a93324c64880f7000210b4947949886df113c6488001083a324c0018c9700b2032406880cf1956327445d8cb30a9215341b78caf0f2e) (ReplayFast.packedGroup 6 0x9c494948c380220984961489b81ee0452337c0930cdd222e06d88da8143004421f851d0a3648b405084b8910f06c474b4885910a17742ed89de910b27642f089fa910728ac3f987f514365a1451348778eca1dac2cd4189802209fc0c44871a4f64be4130871b264658fa40ed27b25f2098428086f10e36120cb6c84b101d210b4000923f2e6e0c3a0f7c7c309061404378871b0cba2c2c22c9737103a13ba04ec1ef013913a627484e50dbd0d36049834c90c316049e54847aaea07b2418ca710b4629da2c8c163028205142c8810a903b4a8c27482de902f1a9c97447ef8516217a044d307018a030428480890e3a591a3cac6030bee2a0234cc0112bf50bc611f804302a211dc34c82f0859b038c9b480c109060b323c9c1af02751b9e20e84650869197e01780d7102d16b601780cb100d13e62a88a4489e7004413d9513072e13cc016842109f1167e15982b121f915c676f8ed5055e3c12297c0110ef64a9493544f38022544c9a8832b248a00443ba87810a265e2c016444981260c9c1a744418b462f1a0bec151027502f613e80bd012101b615082a703e6085a01ec01100964b3201dc3552b4d00de3c485df241649ba00bd3d1265e5b0200ac0250912110425c4013812610241a3834b04b207d410a40118026024c00883172e890046224806d007a0d8c01b801500761e1c3738017002228a44bc89a704da0f1494683ab12d205f4b6d929108124a8450544498bb2005400980930ae217844ed406d80da26e201ec59f002500ee009803b007a1124a578a028893280c00a86ed00d501b62d6801380260054035c7f9026100e63d596908027004c01bc9c10ffa00569958a22802700dc01d892b265600440358013002a01b44c9896914460ecc32f823106fa269c18c8039140608040a090a880734cac51187b5002225e401c803b007a112437684f30cf2276c50586910f56088c40e90eb0a5e3d3a3c6c26d262d0cde3c783368deb088c89d4017a656005a33dc3350666398232fc78b132513ce37684f28b5b00e401d85a7812646d2279c03b007a5f220bec037007604c44958968827b010c4184011827a00443e28016827b05f409e8a2282fb288c2d6817d0cbe080427989c1075a169a32fd729132516b62d6817c8b730f648cc45adae52264c1009729132613cc2d383a713724c943b693868b4f276c0358039007600f48628f430a6a16cc864417d82fa280a2cfc03900760d1a09ec13d12d11656021934089e7004400b879509e5005e3f98a228023005c0088a288ae301ac01c803d29bd13ce0358039007a13cc28b85b10bde156a279c039007a17bc2b04449807600f43cc81a58dda19ea034c28b216d00462f68449238a00e401e85ed0ab601ac0348037002600440f681a509e606348f185b089e717b4279455fa5121b1447545558396070c7d8454d9d86071c743453ba09a0cd483444ff8f021582279d239089300e401e83898eca1dcc2b0426fa02a09bc7d3436f871216e200bca2906de112400b445f8f62510a224c72700d6004c00889db1372269c0a0895d031a5c7c2d789e9026e00e401e86010b46343c7928ff70a76574a00bc36f13b601ac2d987271372269c00b89c108be4cb44f484490ffa288a22fc01713821c9c03580690072004c008803d08be27a4b8f814103da03044ae89f703c605e475d901b0a6a3ca222fc9d3134e117c90a896925ca2bb222fc5fd0b46269c3d6850d11524a142b8813712b9005e4d3806b00d2004c00b806d07ba4cdc8e292a10f624734505845f028627a4624850d0b4625a413584f313a6111c8818ff906b645b2279c5f32d6e27dc4ae84cd8bb6465a224c17d14061e34329850d2dd225a4241927c86df4edc514436b9fa244a40dc90688593187c06042bb8dd625b20f2d3bd074e21da0bec7930de904f613886fd2b35037e02680490dba1b4c170409da936015ea3395ce8017187499c400580060004216877d0efe196c33087690016001467c819f033606446898cd70ac204446828539027a32dc067805719fe345c14d8cfb23aa1994ac74057800a03440678d0d117633fa006c4d706d500160058001085a1b5c3658005034212c4001800b000a066c330865b001a0a6c0ca8d470d961da40d087d31aaa000421688bb2d4e015c3e78d190822196c54440578cc2196c14d8001085a066c45d96a70efe065436c839d1a8e1b2c3b481a10fa6197444f813d04565cec08f8bd716de0ea4638400d801600140ca800303361df436b81a10baa35040678cbb027a048408f800d2aae15546ad400d8d961da43e98d550db20a8c69e96f715b10016005800300aa0164000842d0efa1da40068191033233646aa856101ee14e408b8835119200146a080cf01ba32ec6a8822b2cca353c6ab9459083a15b457a40058006351c66c800b000210b43bf865b0cc21da414d80051a7a0d3c02b8cba801b002c0018055000210b43be877f0cb61984088813d001a336465d80f701a2033c6a88d41053622ec5178d3d2d4e34fc6a38335022a519cae3400d8efa1dfc088800d001600dc02a8001085a1b5c32d86610ed205bc0cf938d0ac2175404e80cf01be16b42b2817d053622ec51791d503ca33c469a8dd51ae2070c2ca41e5800210b43b4877d0ac21974443939f2452013cadb804f000203dc29c9499130e))) (q (ReplayFast.packedGroup 6 0x2d1e096901d035e06dc7554b4586360c745a54b39a34a59fa599d0450c9e406a598c0e300e92cb6596906f0c9241b2596c64f0c9a4502593c0e101c61062590c04d04ae01d258fc1f5043101a67368069050e0a3c72e406980d2392a58ec64f0c9a460a58dc28f163319945734b1196221cd43989046962340a4397902a948f0a247354a3f93463b2c1448e2493031b3c364898087a70f4c57b83d7148d0f4e1e983d5147d2c2e1e68a59878a0f2c52c4a8b8c8a4a22541c63b0c664212533c02500560a0a4c3d0830c9a193c8b84603a1f6193482c45f98c0617e43038a66929f3e6c0db8eac8d47199423886a2926b2e2418c8b5685a30b4498386de923b430c89483331ee1241e192821490df0c745e6817910dd23de111870f07a209b418e93131269225e38a8891816221422ddc7ad0446111c2dd913a90df4ee4448485789222a2a417c7830ab210b400047e18e1e5cfa3dec0b118591e8e7bd833321991d6e7b88f6306a63d3a385d1f10e0a4742383c25d04c60d32382c6a52eb51bee3799763060e1d1c0f4869908251afe12f825b0541184e37787190e8918361a48325046117be1ce94c70efe0cac54142a5826a17e49c040b38062054c06c8806800f08fc437882f0166001c00482a48ba303ec2b487928b731f044c344f3879a319222cc41304cf09641a441358fea04c409a87f3175e17e44a7838f026a1fcc63f845918ae1ecc38b8897115a1f743d387e12f6a099c48744598bf2253c09a87f30fba1e9430987e10e261e8c4874135ad0a11642f785f9129e1fd4098845909e64f6c3778135071e241c61f8b670b720bfc96897690d2230f49de8adb04e21ef22dcc1350bf2253c59187130ba21f82279c13509e61fdc5f644f38bde11662fc894f071e11643f98c7e88b3176422c87f3175e17e44a787a50fc21af448e88f910ae23cc94287f30e262cec54c87dd121e1fcc28885f912ea04dc47b864d03ae4e4c5ef44598bf2253c3fa81310e2e225c45687dd0fe6243c62b87b3175e1e9c3f097b504cf1afc3898c2b1676116417f868f15320874133831d06322f7ca038b7e84cf24d41ae8bdf06c60f6420941358fe604d42f8826702f22a62133c5f9129e1fcc2f884f3026a05d45ef926d04cd13ce3ee890e826b04d44a785f10fe617e4133cb3b0e261c1a09ac2670fe6143c2ec81350c1a1e9c5c285b9175d04d613385f90e0a176492a88f30e1604d43fb89cf177e5dd45da4135a50a04d413d87c30fee1bec8f3919907b22f9a09ac7f50fe61d6ca128a1d18522a54936938707b24f5409a818302fe1e042798c548eb709ec3e1865d2d891c2e3fa87f30cba2e1438585b98fea1fdc5d5827b0dde16e45c5470b8f8609ec5c9964917591c1613385f9129e0e3c38287130fc21e9c5d447058bf20e3c5eb8b310fea09ec3f987f718f631fc5fe86ef0b710e3e38593c284cf22b413386bf0e261c14388838f06360c743f987f70eb604c45c687a38de22cecbdf8c2a8eb704c437787d501262d22133c5f9129e22b43f087f70fe61d6c3d187a70fea0e3c958826704d62ea458589cf157a2e2c3dec65d0f7a1c5c24b969e96172eb455f980d2e362c52583d0172b3e5b623dec7bd0e2e1bbc36f4af5ad2609d419192530df208440ca82a88d0b1a148e84ad589065424071927909dd185e30b8137248e2b52575c0e906212b5630b91be926f07140a783550272569449b4ad381aa08fc964885e91ab568c19a88671076226a264c239005611721b6c7a9088e1c34304847d0a222354264401180220db2560c0112af52abe008924895170044a134a8980225ff2541c01117a92a06008979c94f30044bd24a7580225402537c0112f312986008978c94a70044bb3452580221492527c0112e29062e008818a945f0044b4b4a2d80224afa514c0112551288e008964c943f004495b44d18022134250dc01126f5284e008950694230044b284a0b802253e2501c011245d27f600894ee93ef004459049f380224c2a405c01110150bf600882fc93d3004498649e380224c224f0c011263510a6008842893bf00449614921802224824edc0112325276600892b293a700448ca49cd802249124e0c0112459146e008851a937b004491449b9802246424d9c01123c926be00891e8934f00448ed402d802200b203ac01100e90bd60a78b2705e9268e14582871c390c7e18f83d3079a2e124d0c77d2f7a00024cfc78725ad265e3df972e8ef31df43b987790ed65e0a4c9c011253104e60a7813884430f1c11046778e2e19da4c8c6012ba51ade3da86b69117011c445498f8f724e0a4c6c3d11819211e0b6884693170ea4a1549898796466a470c3cb11c119463c48650930f1e649a241db8f12076a4c2c7892fc5241636d890480730f1401c4189811a06224c1c7c32739079613581e4816f13dc05b49798dd62ce2212c6d3084925d630593d292e30f149d1496f8126475a44dc14b1135123e07c95a8817b123c05e445f8c3a117a429c40f10a525b6290978a89eb187c27a49698196600a466c3dd1199259e04993ac92cb024ca6b434981260d221a7c093069d0d2e049834a8f3f024c3cf46c38c3a1b0a4b1c7c11df125763dc8bc092ab09c497a487588d621d24a9c7b913652416367936c8cd3024c33448eb8f1e241246ec03526dd236e2f4969a919b) (q (ReplayFast.packedGroup 6 0x24c1968e0b05da16448c34859810204a4295899b0e620cb41778b09213a054c08d883d116a101439a885922c5266e040909d03321cc439a8647230924de0db8f949117096c1a742ed82a6411c8b1900101f20fe41764689809a1a22444c7f91391217e1448b18810317b404048598ff20a2c1dc4723a84a1c8a3fdc1bf036e402a344ca23005a07c41a74673836e38e205ac7fb016911560db81bd1e45020600482e302521cac04080ef08aa06ac3228509266650e42d3c0ef02da0dcc9cd95eb2bd201d4c08818d003a169c93182148c8b04a422a81ab01de05b4a6a93b30f0214741a7933304b657a403a801d042a498c0c644558252024c22a84a32666029c2b08781069e515412d801d2c1d115609498068103002409481ad01d611540b880810f024ccc053834f28aa096c00e8074880b0fec202908088ab04a41f6d80703590fae33086cb0efe26d41a642e981de024c09489a12ff2319c17487750f02104c9d985612736128c250850930224cb40d58c0d2da90bae3c08c6685d3319c3c094db2765032623b920080131cc40044087837239f2040c129012606b4251856080130024bfc8129065a14ac63389650f02020483a8f6f226603640a983f9023620dc42d81e701923f740dd81af036e453c8198ef12cca021c8a3818d0c8a17148a640c98252024c064408198ce002404082eb0bda053cb70824b0f0204a4049832d0a5606b42b082e909460fac0188c2729060d5c41d905f220a222c88543eb9e7a3e143228f8885d70024b70824b065a14ac61b82ea85d3013c17442eb98ce1e044b2812901263c9c064d2c7293902060048c670eea04a41a3920523a251fc34480c905d60202176c1af23f50bae196824b2dc2053c2958c308103053c156804d2dc204a41968f3d01b20bac04089371e620b4c0d788591d050bae7be82ad0496217c71882d305163dfc0dc89ca819300246338129068e5b841258965065a14ac61b80c885d304a40d68081034d09462c7814681031e040948093033202042b0842114450326902877523a21a243c0812901263c9ca3b949c8013002406481291ede01342958c67068e44cc3ba8781240a09448e88a4118721a247ee8e67051603545dc807700f201ec5118ef120661154b1a40c998520024112804d025214ac6338965068e1dd43c08325240a09448e8947f0d120ab461c83ed05a6217ca41883b104e032417482ed07e639bc5648efe819314ac094947f055a01343c0825118720b4c42f948310762224902877523a21a2412582e301920fac58882ef00f653b4a41883b104e0bacb0042ef8e6a39ca064c2510f021dfc3bd804d0252024c0c993b30ac205bc4d384210192288c177808f050a19cc8f8485f84963df47188e8307e60a2c4cd43ed829e092c1718129065a14ac6208937290620ec41e882711460dc417483ed10bd30e60cf8c38926f3dfc79880fb126d3106094809303262dcc2b084210059217e738885f208530e6b0793b29853092c6148401187130a60948c28844b013409481eb03d20d1c1288074801308940048735228e319c1f5c0ef0252024c3c081ed02de5272112c401188100261f582e3181604a4196852b07d231347b790e72266520c41e88b5001244e492e8bd507ba1cac0358b3b05ce0ee2004d483106a21ac1ad82af283e08940e2800920660644733828b01aa2ee2626c3e918830fac1718c0b065a14ac0a78c41186330c4a414c4182520fac3958f5506ae4974617c06b175d2f563958bd487d704a41f58c2994823c9a584c7351f0929060b0896502810fae1718c0b065a14ac1f583e903d225940a08c371fb90faebfc8a4116120fac6174b098802290661497f905c631047ee90e7185e0abc1dd8c4905ae2c241e38a409893058407081ec98830b8c6058c39865a14ac61bc155023630c641e88a306e130a61718c0b2ff20cb42958c29185e10046134c2f812636dc6dc91391fba05841f1814502821ec40854c2985c6302c196852b18522e2c1f5c3eb226530a61f68c2782aa530c08d4c218de25ffa609c5b10b6615942958a6b925a5074a4149cf939e60c222cc37308b10a562fd82948f2b1e545354c0d8e520f9a605cc0b181a093411f90e6981b302c86b8243222d302e120824f04964372602c243049e4152601d05f048241d25ffc1f123f92f96839824120b92f8e198833521752f7636f85cd2da92f563fa983097a7094c11843b5916a0ed23d2c50d0c2f1e9430b42a58a1e0a925e7c7b30b3523ae18d83a703ca5dc44754bc99d6e404c0e18fa497833e4c80a81b71d4929061de8a40977b2ef40e481b3038a3a1a5dec26f036206bc74840078562001a2aac54d0aaa06bc0da8e988a9b2ef42aa854c977b3a747c581d1203d2eee51f8ed91c420a3c7634bb9b01202525d6c15529712e967fe863f1ffd1f5e0ce87d6887310e40164b7d844618542238b7c8e1b1aac8ff950e8cff1c3433f4b978e4e1fa25cac51126aa5fda5c7c0e92ca92e261f092a097072704913469982da03bc34c452f8efe14ba552cbbd154a0dd44f04b7d81621c5490682c5112a1b14a52429985322dde0f9821296e7021c04682dc96e300c4ac145cf81ee51c2246c519091a17942e74b6fa8fe095c3064555836215525b6c0732f212d7e74f900f036e3e325aec02700420a0a5a7c1f90469) (ReplayFast.packedGroup 6 0x58b45db4c41939a13ba61cc93307420e9c5674abba162444c1998f58875f0ecc1d78aba94773f44894835b21bd0a7e14f95fc946b28d41d48a3a986f2bc41d48ac49863292c52e83a7147130a6016851b085514ee29d8f331e6a0cbc79b4c0d985230347ba8333218d30a66068331065e3d1a595cb2b15cd303685e8f69066a44aa605c031006a00bc7174c058afa529c8ee411b82363c640a78f3498071accb2b8073264d2f0601296d6977b0e4c3c14b8f971e06bc0da900a971f3e740dd904a966300041508c9d1b26368c58d8d5e963b15f434741e58d2607924d0c769134128be51791351fda0d5c87c4a2f945e3f541a98fbe945f0d541ad90e293370d541ad90e484df0d541ad9054807300e413744ff8eda13fa112c225050523b603e80b48d1b010c34648b3837e3a12137c26f177a3a740e78f8a91070d4c7cf4859835e06e40dd904090733f6c0da8f8e9033054c42c477b9d261ccc74d45ad808201e401788190b5a209417380948ef3023c01646e3848e0ccc61b46db830600b22d6c5ad1056517a346c04500823a22322c04d04a601d231ec63d1f6a0cd47e8453b8a760cc4199904e8c7b0cc41998fb68b4f14442de44dda0c240a40d78fca891b123481381cf1f1912360e481c31f91115631d8b1c85db1fe459d40c9849e0322004c5ed00110bae3fc8a9885d3008c112c027031904f603c95e2823705540a9814b1f4502e66028c02813301245984039977a2f040de81b91d09002600481290a560bb401c97c3017204f49d980a70f02145c0d681ab069e319c2618209081e102c04c8645145e046c459413d825200e405c811905da4ff404989a10e56089409e81e903d623b4af48509014e120c0d582eb128e169c36d82e885d704a420797f918ce0d1c0c6877b053a13742464225807202e409e94b703d607a40948119081e103405397f912ca06ac2d895e913be0634bb58882827b04a401c80a7035904661078373068d026602480990a3502e601c97c30a3900e601c83b901724ecc3c086e318cd02e61dc8039017203840948099017e501c06081e9009204640d5807506e625940c691ab2735046607081e90092046403a40b980720bb4094872b0d1a0ee40d580b9027a08949d9864505d5089609e81eb0252142499985a718ce1dec174413d8252103c4e58454817300e41dc81290d1a0bb4004852b0e5630a405c93b30f02145c3bc8c67171e102c31e925d023502e609481ab05da002429595c9171e497451780b90816046e4cd8839224e446c8918fcb0f9e073c54c40b9825200241768a2f181a0cb429582250236302c41d80b91dba3b8c09e8e8a985307ac094840f1396319c18887750f0247149d9888313bd303606580d71db920e6b1388251072520c5dcc72f1f9d18f67ae8f5b0c7a3d7a5c7c0091165272e12c825f068d046ea41811b02aa3f124cdcedd0e5e3b8a459ce5f0e5e3962346c03905da2e3c08c89cb0d1a1b8e92e812929aa4ecca50851711662f52346c039171e07a40738119134e064417689cb081e102c9f9925d00ea266c4d985b10dc6220c4dd87750d1a0b5c36195ff26661fe497d896113ae27ec3db897c9337266c03a4b8fae52147201cc129007206b258ccb19171e035c0688e1a971f38ec0658ebc9633034c06d80cd1c5100e608c80389117408439790188233019c08c888a807304a401c81ac827b11d409e4b09836e06ec770485982b2053478f40398772216417689cb06ea0d8c004925d1612105c5ea87f907ba0f6c5d78b3b17be1c2401c8c7f2e1e4c9c9c44b0990b20bb44e5925d06ea1cac5c78bd5238a1ec42d84ac9a0c21cbc8334a2f9ec21cbc7ad49cb825211561a38c67064a4ccc10a408788aa021c73a4859a7661e0442c888b8252222c633485985da272c9d98781025206b44cd8858939749749d9878118ce0dd428e49c99d663e840e8906493370074999945490b3029403a481f8a22207a176c2ed0773497428e42ed87721cac1ba82ed29ba21624b5c6e5144d2166a458129012653421dcc72b077114763fc87ff180d0ee6094809318ce0d1c3c083b88013147442c851726c60022372c7f314551b8e37186e512d522ce20587ea801317b4004872b05d92166004851d0e56522c42c833b234d22c6094809329392166004872b24ba04a442c8bd491131ffc444451d85d6147242cc0930e0e47643584827849630da28ec12901260d1c395800928fa17b42b04405883605bc0f58074877351f42b042ef8f7e1c7c0478a2e85db04a49d9855b0f0251f41a74119864e1e0404f880a81031ac430c807480130b8c094852b0102101458880090e620cb41778b0901f2046441d88270fde1cd48b140098e620bb40cf8081080a0b8c588800902520cb42958b0901f2046441a883d105622d428e8735230a458c80087cf07f621641dc451d8e6a0cb4295812901022c2420282e3162203e408c883d116a0bb40cf918522c61f3c1fd851d07712166073816d050e434c12d89b32bae442c02495e11e1d1476025808105da458c004816d050e434c12d8c390a3a145c0a1440585da0204094819303221cc4196852b05de2c2439a80d522c646143e783fb05160ee445888b31072209ca3c811885db020442c800902521cc4584909d05c62c44196854f106e216ca9980d9080a27440da873501b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a3a09cc355027128d651a83a70766297a4a4c275301519ce72086731c550c864a48320948f2f6463d90869293252429885331ee505760ae90c9148e447265fd01f038a3ec265ed00306b6443265dc7f318ad32e628291f283cf05340f3410581a60412637d0a3212515663b98558952f31c46374a5b94b62eac9f88a9694b72eac1e48a5a996f19544c84a5b87aa296a64acc95196b4cac4e74cb19cc638dc1ab8e5082bb057472d828f216932ae89690ef06ae3f920aec28b050e3922066c1b9037a3a5205ac0cd016903260ae80c899532c8c2d18b2483f71e6c14181fb0691325650c850119292d461d583b316a1329e36f80830f35329680181b71e21327e1e783d5170d32763a1841a992b18a43514c918c9a383a5e2cbf10b462fb256ecadd07462f1250ccc9514311a8e64886a29927141c03a46a3992618cc31d909e849309243514c9b84e600b264cc6470c7e421264ac6430c8e18fc84b4c918c5a3242476c0cd11d9324e8c4864d2149324631f8647214131c631f864720f531be8b2864d20f90e1e38d8501070e4be2631d74b0261318624c874a95cb2b9415782b31c3d2b965728e26988f1c5c9f44c33988e1fcc6224a518da21b2c52887449853000421680a7040502260728088980b1c64b4e448189022a623bcc1c9039e3e62083c2e91782041c3bc4c0388d611c48bd4c018de25ea44054bef8e3a5e043a3478f98ca1e3a5f5cf8f1d4206dc8084bd997b206e40db8f0497b33fc40de8e96977b000423884651c0128c65768c00870f58f42774309af8a0e1c1358a3086070c0c18480748d9b1b34369874a9773125c3a544f3a34a13ca5c7c5dd18b512de25b84852dc52df62d495e894ff0f2c4bf42c185820b2c36f4a6dad8e29b480481b71e29253e0e58eb8891b123453f48b3883a11942264555919211322a6c5550a9a253c0dd88b28f2703ec3c94a7b94f6356468d81cd1a95027e28f91b2802b027c00a4a898bda2a225a2d6c32d912b869df8ae0854b176c152455582ea15523dcc7b92e0124d65a2893496bf183c61945d182b617423c9c14d0f252cae3d49358847b08f4a3248e18c1e2382587c4852eb123f638d88fc92db05843cb448b891625b2178c03305e10b161e882c494c31bc4530495d8e2a2572405c7811015157e2fd855e8a4b1f042924a4f8dfe293a514c6dd145129fe76d8e8b038a3a7a53dca7b036a07046954a7b9bd206cc69c4a738fea29ea536c1bb037e3a5a2fcca7f14da177453942958f2a17e414a47958bf21e52343c7f52ac1132634384c896130d541a98fc095cb0ac47274a598f32534218fc31f15ca29645f04ae5863e2cf216cc6c90d9e0b62570d47f04720c941a44ac784b22aea55fcf791eda0cbc7a44abb920e086a55bc0e526d11fee499944a87730e242d540a5a79616ac05283b9266e1cac9c494ab24ba4ccc9cd87fb294e4da417587f916f22ada3fdd39b0e5602949c494ab266649743fc82eb16f21fec7624ab7971e31c24e4c9c916125afc7e640a5ac420292524cabf1575100e5bb86de814b16ac92e94a9294e100c052872b1492029c0c8831500122ada524c5ab24ba292255bc51d2c16106a1dcc3b90b55100e2018a4d8bda16aa524c5ab001252a49cd851d2c161052519c7e31779100e9cd81ac87fb100c1fe919c9117172cb5247eb87a22df2052c0a50b551e3e5f785dd17d51ade24393c089bb293451983ab149112a63c486b6814b17cc3df85a10e56497493f86230e4a120c2f68009156e027c05380a529520ee45f993cb09ba58849cd8c0509be128c25489a107121b7c3f591c505060a641dd831503ee469c34782eb16be1cc43c744dda4fe4f2c2f6862324ba1cac6148c03158e13743d787e327362f6444544dd958e1cac93f86230bda30a460193cb29522adc05280a70fd60c549cd84dc958f49741754abf98de3d5c1978f408f1f1fe497d878f16560b9c587890115fd2ade2f696210355207e2a884ae8f1f2b9c55f8ab7158e2b94570878f103d104620896d0968f1bfc153493798c62d1c0d88936968f3a9c0d78e929623090487a459f8b3e3e5475381cf2075167e588859f1d252c460e481c31fd92b263fc8bae862b0c541ee831089bb2b2458881af09ba1cd45dc44dd959213743988b46911731848458fb3038a222a647c0650b612d1e5a38b10990f3b743988f0e98eb09749be4b5f96be31d40d881af1d1531d675981c31f41318e7d58ebd038640625a3c1af2001221e6318b47110e40722cfc1c51e0115c62cf857118ea449205bd533016e1cc46cd4ac9a13a2b22641c5e92da929fe2f085db14fd31ee7d781cf1d8131962f085db17ed31866309043035e3fd2614c48324d11fee3fd8c651d35001e0a78006891312240484b4fa3a22d3c1a641f98d1e59f40fc91d889631b2c36b84b0920f241c1a54439938210e46144907920e0d1a63ac2b521b531ce511834a98e33ecc85381c7204131be55d8335066242ba003c357000d31960dd8f1698c72d1c7cc46f98df2543a40ac2610131041640a810498c306cc0dc8f9c8b3f167c2b84c5f89065a6262ac1592401150e1298b4e8847150c21194810912288a627c6cb0db20aa2626c6cd27b12066364975e8237206408d469b8d361c9c9ba40c786ca2e42045c08b018d30e60f9821897a324cc61c8bd1158e) (ReplayFast.packedGroup 6 0x5a0404843f98db21b2c1518001085a196c56e40b7a79e0fe42788a350da21b2c3a380b70ccb106c51840b7946a2b041fc95450db221a405b8947126502de36586d10e8e55145de86d90cb60a8c05b81a3192e324459895e515ce213442f8cf51aea32cc5558245050e2dc205bc6cb0da21d1c36c82a31462105c0cc8665094e02da332c77f069e28c44e783dd2b3e355c3324a3587f24c8c2f68b2e87f31dc436886cb0ed21f541fc8747109a28c44e78e1319ea368c6ee87e90c9a356c0c9819f081634ec6598a351b6d0fe656086cb0da21dfc32d865d0d561d2c6c19323069601c4039825d2b5e0fe40ef81ed082617a4280862707ba2d845b58b531496238457e43f98cba196c3558d830da21b2c3a5932304ba56bc3bf834b0ed21f54b858c9d094e0fe24f7c6d10cb61b2c32e89ee950b196c32e95711885199632e865b0d5613743328a8494a329448c742bb87560aea04ecdd51b3e36cc6c48d7119e234d4143809c87e737546d983f31b3d328e6cf8d8905623342298c531000119960008d650cca377262acda71622000401a8d4718aa369a573c153029a335a44fc15302b233821fcc6d90d960a8c66f83f92c0e2ab2422cccb113e211256ecd3d2d4e5bdc5734ad3800200d46e88d2715ba328c6b28d931afa11bc144804515a5324662780010cb6329a42fc0010cb6328c6b2885f1bb913ae2758647192133be3268dd0992f000c6a080d5192d14c6298853919dd2f462c781449267000421686cb0cc2096c4da47fb8ff624cca22944895bb351c0ad8dd087f31dfc1a786d90cb61b2c15189330ff6512456e8bd107f23632665c0470082332a6c6c001085a554a653cd3d1a8e325c58d8d5a853f0a7c6534d8baf560f8a6c3c5ab19291c2e049804d0e16288c1a449e58cfa27926c2cd4d254600e26c1c6d10d965bfc3a34befaa3e2fba6c0c7191aa535fe9cd855c9af31c646bc408b8e321bc4272939101151396272871b09be35e6b1e874a8e731ce4c114d778f7e1c645dcc6f117721b7a6b9cc931a6116662cc8bb09adb1b3c0fb8d2c813f189c04f8628862303b4188408b8dbe13a40454cdd94c633745254beb97d635b475a81c31f4535b60d881af1d1935ae3f98c2a9ad31fa44e74d6787b6273a6b0c6b709dd31ee6b0906a966731ec5994d6186ae41626afd19d20d135762d18b9c9ab33e440db8ea29aaf21842084d538e9a52c43a54d519de63f7c0e190349a9f16a40b94d4d95321fcc54d4d4b8496091485c4d438c4659143134d3fae3a120c93c83869a7352a4b054d198e321c6c3134b7785425e6c1534a9385d62a4a10dcb77244a086a157c2af1a312c5e4d395d88ae32c543f98b1685e315c489290fd21a245e47f88f0522ea033c1784d379a0e17dc0634b09ad76301a51dcb0914763f7c1ab90e889b313642844d33920231e2696cd2d046134c636792e09a5f2cec3f98b3c9a5b205c11c4b11849e2c42584ca3b06aa0d4c7dd499b93362c247ec4d2b9e3e3d341ad8f648567145c2cd42af855e0aca68bd0e922320ac47794b6782d24bb2088c523065604424f9c597009e27ca2c1cd1716cd15e62c18578818f2d840638be69a53039426d85089a4710ec259488391063e8a690cbe31e8a0cbc7b242b385663b3a68dcd1b22591bf6add86fc9a3f09741094d1d8a2e5024b844d179a2e2fb268dcf770666432237ec2750dfa206462686de8abb14642ae4d19a1b23b62036c6ff00d9100ea74825d0dee100a68bc365173134561b28b9c87831eac38783c091d723ac48049538a2217d44a94cbb99763162406c80d1701344628090789a1b492c3a24d079a0e2fd21e0c22307820c641b294e49a171bac9454d0997021e2c64548eb877623aa683cb6b06ca2e7a642d41114212de65bc8c849a0b0b8cbd04d0180ea276440b4cff91ca23fa050c6ff0141159e2b485671ff533ee37b8cfa99fb1ba4100927b25f21a4417192e3277933ee21f87992d4533e634897ee99ef0bfc89d8b4d043a1a4416c92d0905f1dc44174cf384f65e9a623cc470e9524be3d6831d125113ce38e82f92d390f361e684f3125d1e8e3d19130800f033c0034cbf89a647825ecccbf17b24222676ccc1202a074c7c54a318a3a28c2675c64f1e1515d62ba97ac99d30c1cbd04ce791161ff45e24ce58816211a66fc7690efa56cc0004cdd86ca2952505ca0b0ba9222eb198c44821f043c445482f8ed21dfc3be882e99b7096c1094ccf8efe5bec1a7406f80de142233dce2d0cf63912112c08d04491de63bc8f051fe2070c81f47798ef23aac0e28e9699873e0c8a1833122c118de66786371fde070c7814637838a072474a445588aa18da631cc63199a071474c4c7b8c9a31ea22ac455198518de22a90a10c6e425a66acaf30fe62bc23f7c0d504961fba354c6a900e9334e0f9920e8723531c1c88281022200b2667cea9207a073c7cb4c63839233323f7c28b10461fba51ac48f282a1fba26eca3509b911ee487847b18c532fe5ec8cbe999b3c1c82081c31fe5240e06a80cf1c4d05460a881571e4503360668902998f448477e82b121e506f60de81b32ac906f682081bd1d592f665ec8cc699930bfcb2f4cc790b23e6c0e08f928e931b3c36a874899871924319909a9983071c0e68fa698f7192480c4bd9836606bc7f948ed836223b252fc1b1035e)) (q (ReplayFast.packedGroup 6 0x6f484442979a2a2da2124cbd31a59090e65f84ec846b05d4631422b9416174a10ad7a30cd100162f6800484070afc6b641a18e863212089c1b5198102de30093de813b5e1c8f14091852e334a03fc5fd0b7500fe2818ad480231f0c2f7400d8f525a1a002c3271015000e3048b9480031b2c36b8001085a0034001800500ca004400686cb0ed21f4c00280b70eee00344178003000210b44428203032248ea002c00d000210b436b86cb000a000c0b780118b661f7c4d04005801a0b6c00880050a6200343bb882f034100460068003000210b451e4005800a00fc008800302de1b4436587450e8e2764a6c403f801a004470b800d05b62132008c00302de003432d865d0d565bf42d9872b1b3e0d0c4d08db3031e066c6ea83f31a6a1fbc657400580060034000842d0962080c0cd8191000a003445d96ff26460ec412e809c800b0034707800119e214d40488e17085a080c3bb882f0da2196c33097ef0536472461e4003801a0004216865b0cba19840018067009a013c31580052e76356c4ff93ff18520852002c647000602dc0028565191d0016315804f177a012c002804d007e003400080351a2636246fe8e17029a090c20e867d000f15544034003801a0004216865b0d961984089800318524e7c4de80111342001c59785b319b24c8c4da81710a72356c1f593ff2a562d92008c16b2c49001e3238003822600340008035085a355400182350a5626840b580071c2e11c425882032c4203aca93856500ea34d411d80111a26010c0a6933f0f2500462b2800d00021604a7a80111c2a37f403f8431098e3342003c00d1aaa000c0008035085a196c32e96fd0d5659b49918d9f0e560d0c590823b04ba36cca9a8d8902b2011400392fd269657c41568ca3184255f2003c00d000211942368dfd1c0a551411594f514da33440038d12846b00346aa8003022616ac9d28b2f0aca01d4000800d2646385c23880350cba19840a4816b02e205946788db31a2603dc127859506ae08d46c441a1801a31142ee8aaf1875044e00684ea816f2664315804f009a012c006865d1c2e36246fe869713c9024632e865b0d561ddc006882f0002383c70b8cf10a6a2a12006c0b709e24f3c05b800d0c5601943b886d10d9625ac3f487970e8e024205bd3cf001a0194227800d0092012c05b81970822257a05bd547001a266405b84a703461714048868b0c4502464cc862b009e012c048884d0ff2044c4f640b7809e012c3b8877d0a26323c43289ea81232664315804f0096196c32e89e7140228244988112801b1b2c3b487d5001a09240ce81a101220bccac988bb0ee21b4436c87e7016e0a9c44f42f3849206842a442a7adf6602c4874091a79e09240ce809105e61b643658249054e198432d92950cba1aac56081970efe360c20d83490762564c42f4091801a0242179c1a104931b2c3b487d505e60924006892115a256bc3bf834b0ee21b443f3880c85e71b2c3b487d5001a02443bf86d90d960bcc15386610cb64a541a7865d0d5600343b886d10fce360c1a642f3833e092636587690faa00341248ac10ee21b443bf87e705e62b441a5834dab5e2032179c6d10ee21f9cb7e86cb121e273c20482ff0e8a0c7c3328de51a91092600687710da21b2c3b487e704921f5417986cb0ed21f5432d865d0d565bfc64e890e81231b2c368874701210bce3a389ce84931b4436587690e961f5405bc6d101231dc43f389ce801b02dc1c08091033a067c34a8ad1189e56bc3bf834d15821b2c3b487d5001a0bcc406400d8d961da43ea800d108a03c445d8001006a29940f687fb0a3a00140a48248812302dc1c0809107f221a4ac981a1032e248a499c4df0c45248e45d889f2b2a5bec4b282f72d02278a44fc0010cb6313c6488cef0c9a384c6568b1b1add21a604880b715a20fe49e483e9070222ec0068bbd108a1b2c32e86610ed22b04ad787d5082a248c253956d1922000c5bf8b53156a0eac62a43f9812202dc1c088bb0efe1b2c3b483f92b2606840cb8ac10faa21a4b7d834919221fec67748698d961da43ea956d12ca278c51882f92d010fe604880b715a21dfc1a68381001a211445d8001006a1b2c3b48ac10faa28c439583f9189e32443fd8003113e09266b282491bb90fe62538380812302dc1c087710da2097c1fc8409279e1fa443481a1032e273c17f8cb91b0a1b5c36c809090d31dc405b83f90da210243f483810cca129c0d185c50c4a4d9caaf43f9816e4f3c434957f07f121a605b8ac1000210b443481a30b8a24cc6678a310f3a5c741f08d42926756541fc4869816e196c330829b07f10e0605b8381033a1a5443482f30d961da43ea8ad12b5e1dfc1a5880c90d30e040cf819d016e1a545688c4f01da29440f643818d961da43ea80b7126621a41c089472b2a5bec09189e0928f02dc499838103425bf464886d10d961d14426954887035bf456893c92b5e1b44365874507023222499c0b70ee21b4436596fd10d21024499486990d202da499c7451ad121a6b7e86d10d961d14518466581e2287a1fcc25f0efe1da4a1b40b7a79e02dc0ce80b72b2602dc560886907f21b4436587470cc90fe605b8ac110d255fc1fc8d83109a193470948698db21b2c0d082a7032e1dfc32d865d0cc21aac94a89ef2dfe0ec464e834910bf1fec56940918022) (q (ReplayFast.packedGroup 6 0x20cc434889f254601bc04883db0f7e5c7c10a806b060e15343f185e9053e16ac25683ab293e1f3c801813715bd12b647896b0853f1464633812910ae13fc1a381ad095a0a7a478c5ab18e11536939854d168a1dd43e7834b032e29b244fd72b2d6e1dd43b9834b032e603a434c09110d2227c1d5806b060e2b8a44fc86900de02441ee82e30776227c9968b292d52306a44fc86900de02441ee840d05c601ac183889f1152224c9428b290f1a1c646258c5d0f5a04dc5e693890f5e08742f996df0d1e1d0c22192c120f1227e9f392e71545169e3d685a6911f0ea41d58a9e90d301ac048806f063a0eec4bf83a90bf617748ef83dd07b60c1c55a918d232e143c3708ada80df02441dd885900de29540358307173e17742fd91df15791cd608592c685531bfc24c82a880df21a403797d92e5501be434938910b202441ee840d2546223c44f845511e21ec4ba6806f0e6923c620687c5042a23c41838c2e91e3295455e83ab1689227e44788690812227c05285ab175622ee939877518cd227e42c87c51175223e1ee886910b21f14048840d0776223c44f88bbae9a30ba44fd3390b55223e35185d90ff22eac1838abd231a2d24375898a90d3216443487f91755221657b80b1168521a630f8a5517220f7458183dd0122216430f92a3060e103430e82e3077609b405893e510f6468c9d88abd16920eac48f821514be3ada432d3e508fa23c443d4859a6562eba370c409081a259409485ed2e911a5e0bc860f08fa1b822c7d32b185d02461ed80911709139e9c4871f16390c5e92781470346069c013802105061272174c2e90345024620483dd07b610343df83bb0d2e216438c8307061a0c2c18b8bd727121ebc273886510d25b7c34787430d4a269c2c7885f23da187c39c8091044a201c442888f16ba051a447c93716a6193c29d488588fe05ac49b8649158a2d4c1d98caa900f048c483458f86160c343d787190d1e269c9c484e7060e0b8c996974d0b1e15f40b98123100d21a63d787192712139c18382e3043a0afc3068869265a5d34403cb0d158a2efc4038b5301620ecc6624869860e1efc2aa8b0d158a2f1c5df8b5304d21c540588319058921961ed8a5c90bf1ebc38c87bf2dbe1a3c212845b14ce1ce218bc65510b20c1c34b840907ba0f6c20682e30776297418b932d2e9a201e5868ac5177e2f2c13486eb12b90c5e5868ac5178e088c3878269100e21f44499285131a02dc18b83191786319c5a9485980d61a5a426d64b109a59f410582732469213618291dd27111836129860c908b493c0d3469787b615d69958bde85df0c2c18683070e3e4e243df82e917820894b3e85752dbe1a9439f8739134e1a5c17791ed0f3e04846a744e7a546038c05f84e700465442419c3db137610241ee840d077626a430c8a0d12f609b418e87ab04461c3c403887d10f6224c8d183612562257c02680492e1a070c758482f81ee14e408b480b8f6a342a403c41508360eec97547ef8216051a3efc3ad2d16223c19b47d387a243a23e8c3e5233d1656bf8825d03360a8204fd6790bd2027a2b1c3dd2809157e1ea92092805119e2ee855e83fb183c23e8715016207f413683cb02f2262447088ab115a158c06c887f11ae215428a82bd16be4f440ee823f08ce05342ca479784da1ea411192ba8c1b51fc3064783a4fe0604ba9827784ee326a250c4a1092a113a308c60f0c2230b23bfc2552d550a6e20a83f10835044e5ec829b0225000e2238002898f1bcc263477dada6483cb5a834881472734051802c8eef2d4456183a9156113ce279857f260e4aba39ad2d908ba4c44b9a46c5816221fc46b93d10e6a58ea01bc1790f120c6c1d487d1006e24e43629750885b1eb42164771ace62e2a1c7cb39071d0b5699882d505a11da6072933a8ec710241cb4001800235e2272c00109c91d8600094b28e73000439c474f80022ee236fc0011aed1b660008d3e8437000410d408b8002022a36bc0012e0d100e00084028af300042bc46d1800260a21c3c001070d0a7e000829e820f000408342c180020b02365c00118c11aae0008c828847000421142ef80020bba34bc00117b919a60008b8285a30004168459180021642166c001059913a600084e88cc300044c1465d8002607214ec0010539022600080888cb700044cb462b800247d2304c001247d17be0009736811f000404745d380025cca16fc00105bd16ee00088328b1300048e9457f800258c22a3c0010a8d155600096488107000404144d5800213522a4c00129090d060008340867b000419e45318002540a289c0010e9d042e000810a893b000424e449980021262281c0012361040e000810289e300042c444eb800215fa263c00123d512c60009090889f000436f443180021e0a1a6c215069910b632a876313191076058826d04410696049820d0349104620e844c87e7000438d86cf0dba0fca1fccc7f088e315a1f9c4e509dd00363b0800c85e70bcc63443eb9dce3b441ab8e90876300043df8a32870308fc12290aa80231bcc13a8010869b049c0b942f397be315c5d793c516750b6e1e191ae854f0a9cb6581bf03763a52153d3ab2141044e5ec811319da21647c9429b838233b20dec29b037a07340e081d51d3906f614d81bd203e0724761429b85360a9c4a79014854f06d40df8ea48537) (ReplayFast.packedGroup 6 0x60c09d802d0e76348a09dca2928220c4c09580ed2a12068c21d86da825b09d40538a8928ad049e10e8223248231fa088c17f022102d63d582e8812301d413197d280df049c1838013043601bc04883dd077602d4096932d014a04c2096ca43060e0fa41718a69025a2a343d7813b043a139c2d5413b94861c5413682e3056e21ec91991a311fe05d45388131014a5d3cb828a7c825b1c54136831d0caa1eac111979505d20adc127887d10f6224c48591a306c21bd447f814f01f629dc09d81752e9e212453e88a314e2263c1b840b58122086c00983dd148609b4093806f081a0b8c1dd80b5025a473c54687ab0e1e088c17482b70d2221f443d890b24661a0c221845514320a7c2f985d910624cb4a788a7114d24c7c53e412d825a0f7415f947f122e049a096c21b024e0c0418396df0d66470420e8a98816b0c0418382e3053602d454696df2c32213205aca4304da0c741f487ab0e1e088cbca82b710fa21ec449890b2466468c1b0868311fe04b40a78175055212f499696b714ee20c453e856d20b605ec88780b52d023b4a154c4430dfe29a42238a770f62117c2cb859b10ee29f42f9850b0faa17e498e429b8f7e472ca3f82bf0e3e0aa2093c013043601bc048840907ba0f6c20682e30776041c52181270bb20a6c15c964f05de472cbd693890f5e58bc015960885df09b4b6f8a8d0f1a1c3c11182b7186221ec9ed893b14e228e4bea8a988573086c00981070b5620c41ee83db148601bc204840d20f230c4306829f012201bc10d801307760b8c1ee83db1486041c53b87ad04da1a441748a8d081a0a6c2d584550fc617cc2048b2d06160c3438c81270bb220c418e87bb07d21efc42f868f097a14ec2718443134e29f439c81490a2208942b78b3311ce238c43f92330b6e1af436082b70572249c1ab88ed0f0a1fbc7d642e98e1e088c340429b824e086c00981070b5620c41ee83db148601bc204840d053641e4174829f04c21acc8e08a9285d32db412997ad0c1a2bac01384dd025617ac174429fadbe2a3411191070c9e416a14dc10707ba2db40a28127002616ac10d8831148601bc20480f12c9e129c18a86451962127c25282592dbe32ac33c8a8d044642b48888b1b2201049e10d8013020e16ac41883dd07b6290c0378833081210343518a190fc603c4b27812716da0c548ee86452a2a2a341118c6f0c8e4432093c5ab14321a8c41887bf2d0a276435b85010a62188c101829b195605cc09184dc820f004c10d806f01220f741dd932d020e53acba685f314fa29c4521831d0f76176c2878a6914724c7423e88f511f203f494b8a87061247041d58a98820f4cac99683dd29262db4009821b012210342d9907915320eac3fc8a368027086c037809107ba0f6c20682e305de041c9c48013024e0a7c179923d0d924a7c48f429fa7120b8cbdb891e824f5f0c183834c8027041c9c482ef0f7e024c14f854d0f62145c289923d0c560c9c36491ff0e1a4cf400983050602049c0a08b16824f024c2d481271a39004e09480128a9b0a7c08382ef04360f74206854d05e72db4a4985b108a90a7e08384091175041e1ed82f3020e0a7cba686e0853f0f7420481070fc620cc3f282ef07b610343df86230bca0a7a083c2f32f6e20cc20483070fca0bbc10d806f01220f741ed840d05c6137439f88f105c60c1c186810710be0afc3df86b7089d041ebdb84dd0f7e5d344788d01024a353c08385ed034d1cfe1ed82f3060e086cbdb84dd10661024177840d0e821cfc3f889d9024a353a3f8c86120f11cfe048821b00de0f741ed87e308121034171830709ba290c3c6873f0fe2472cbd6962f0056116a3f8c85f15191536be18a9285df227c1ee82ef16da5f0c1a6c21b15250bbe44f840904364cb41ed840d060e0bbc1a697b709ba3442177c40d060e227c1ee8409012201bc10d932d07b60b8c0b587f10fc6187c2a6886927960b8c47882ef149a069a434c30710d11fc69c492ab0eca1dd43f8834b123f1374478ca8d0f1a290a44fc2f310662762434c6e109b914ee392853b0c3e546a179c21b05e512b682e864d221d0bce92e8a9284374cac10d83bb07ba024403784ad05e62cec171932d18d20c74136886926910bce256821b26560bcc63445e78f5e1a3a179d32b095a086c048806f07ba0f6c1dd8c5702f20c7409b860b0a224ee442788e303ae25d432082f28a9b49742d544ad8bce0f74048806f043612b430e861f05c60eec2a68c5718562cec62280b10e2a02dcbf294288a9b0244037821b095a187c1dd854d04da0c74171927f02ea4ac4434c8ab10fe4f94615454d87ba086c59d44ad8a76086c206932b0bd24ce4ba3829b095914ee1ee83f12d6e4a8a256c5ab11160a9a10dc7f904350c5e39296b72776603a10dc40d07b621a410d83dd08fe1efc0988719060e5d3418b429b88fe5d1c422421b895a21a4048840907ba103410d854d2d6e0a6c29d454da54614ee5a283a907562ad420ec30700d5086e256886900de024420483dd07b610343df83bb0fca187430f92a300d617cc1718307061615340ba85c50b9a1074b58889f0c8e31c4b10821b0a75227e5b096a915f910763e283a90756223c54e841d156515362a683a907562ad22a6c54d026e3054b548b248a9b3e4452f8fa4895b12b427fc719026112b61ee840d0812)))) (q (q (ReplayFast.packedGroup 6 0x10763d587e088133cec41c81bb035e40c2154c31d2f2a0aa49fc43fd8d4a5b7a1fbc365059907e63d781f8876b11045e142f38ffa2e2a004c48300120bcc1da43f58126288c21843b5a666100c8d343b18bba254a1d0cbdb16f60e9c577436f8dee543a14bc29717e10c86a5495f2862b0c5419083a106122dfa1a6c7190b110c861848c06862b2f7c184c7fd059a0ea45da427184e20be43ce945925590c162f69716860711fc0d542f3814e17b421f8c5e859b0b34174cb7f0be20b345bf92110fb10b3692c806b05d22dac3e087c52422203438c8a4b16920b3457e83dd266e49d496882ff254204b4bc042cdae3e2da430082cd16a60f1c09b87ad063a09b417981752d6e2d8438a80b10fd60b144288b75043a110c2f342f3859a2d4c13683c7063a088495880b111522d84449972b131a1ebc5ba42e98f8a0b345a982e916d2177440687fd265a1ec45ac8b61238a292c23e8afd169205e467f928885d31f14174880c85df05e428882ee85d3292c17482cd16a605e428885dd16920bbe18e83c70b4e1f241b742e98c1e182c5b0932d16d10b361668afd0b3a4edc5c042cd932a0b341748b6b14de061c5f9880c85d30b34156859d17024cac5f983db16fe4a84a898b490bba292c5ba823907a2088c87e806b0326591420a8d390c050b3692d8b590ffa2dfa151c7bf0e4e0f74466827105ee2554274869b05450b2e0e681c71fbd02f67fa81c31e11020e04180bc85734ea4a1187b102150ade39a858727950aa63488d0482f703fc0a1966f02f50a7e3b285588047008cb01429b8a8a10c20fac357029a50f20bdc57b067904ee26b9378825b137c04440bb84c6269a05cc54b0a820ec200bc0170bda04ec304812d2a26498c50980a701720f6c20682a90c4e06b440f86a28173005c05385ed025a531ca8986ff0046498c3e182cd02761824be18275122e07d405c80bb055212bc0bd84b103e2082c12c97fb05361f8c2a3842306f2120415b82b90c9245247889165221a0a7c7c342b9a2863c348848cc306ae221215bc6430c7e45048838f0b22be3e0414fc3570662221214dd3892f2628c205dd71b017502e6053926304ea245c0969513298e04ec00b85ed0172008c0bd86ff0962082c12c87c3055212bc14d8551053d0a6e12c8a19031e528414d42a9802e17b409d860904ea245c9318259014e1f0c25082a90ab6049464994928553264c0b5829f93be5b3a14dc4af08462e943218649200502e64b6809b88fe06b200bc12d004609d4a63817b0dfe04ec25886092a26498c48b820b1426029c05c801712da06b42f8809b0c4e1adc2c5879f0761026e096802304ea531c0bd86ff027612c40538a130c1202e4a899263002e25b40d68497013505ce325914a823718e431a91408137498c4b695c908a9005e509812d027618240118275298e05ec37f84b1017205d4a89891703e2082c01580a70536046c00b84b7032605cc1ed8627013505ce509812d2a26531c37f80230f8604ec304811b014e09d448b820b02f612c405c802b03e205d400b84b70be2064c14f829b03ea026c35b82a906f205ca154c79f09d5026e05386ff025a531c01192630f860b3458c8285070638cc5a28e770552026cb3d882906620fdc1da429f942604b40158275122e082c0f89513298e05d437f802324c604ec0bd84b10c1202e408d8017014e12dc2f88303146102ee1ef8722802f182493180a704ea1f0c24b84a12a4606b434a840d29b6536495381492e365db43cf80170f1e1ff463485db1889005e27b847b2dbe117400b8f671eda44fc89e80bb1fb1005e2c18d07018e0c8400b83f71625046e509812d027618240118275298e05ec37f84b10172544c93180a70236125c0d6840d2eda120208dc12d04ea1bfc48b820b014e12dc14d86ff025a531c01192630f860b3413a891703e21a34509813b0c1205ec25880b92a26029c14285f10326126c58c82a9023612041ed86270f2a426c720908f17ca11b490c429b825a09d4931891703ea0a7c14d42a9a4c609d448b812d03ea0a7e3b183788537284c096813b0c12008c13a94c702f61bfc25880b903be029c0d692630f860b3448b81752a26082c0fa85f10f3e125c2f881df0c12029c3e1829f12925c6cbfd82a90d6e13ac596907919ba031c14d83f50c962c4c0588cea855348f42d58454853f359c51840b98dfe531c01192630f860b340ba8275122e07c410581f5014e05ec1429207031e065c09581692b965abc0a484af292613dca9189492e365db43cf86a30d6e13c405c829f053639943208e62853f38fc31f8e3c81731a3414f80b9211a48640658ec10c7e3afa14fc02f01a6026c962829b053e17e41fe878e853f45348728c0315710a6e66e8d070b06031c1fe8017162504ee369812d2a2609d448b820b0056029c09d938516c612ca09dd263059609d448b825901e21cec18983db196904b693180a70dfe05ec13a9457145219a4096813b05365e3c1828183005a10ec25a829f0ed61364587429f88761bfc25a82750f86524c8f386f8853705ec09d978f014e09d4a2b91c11ace467a0bdc32b02fe4d7209dc0a704ea515c8e08a291102245c93182590dfe1f0c0bd919f058204ec38c890e82f7029c13a94571452220448b926304b21bfc3e1818302f600b4b8d85bb0876524c25a417b82fe) (ReplayFast.packedGroup 6 0x1d2025c04b04de31ea025c8831f4d012608d81732289007eb1083b8803b00241919711003a007cb22806f0e321ec404989f70f7e293cb6994eb09e20124b5a868f16de5c3a00ec0090e320c8c04986f10f7e1d1c3a58507003a53acb2287b113d2196c4fb84f107b6113c36586df094214840478429189a0694025870b06921a3c8f7404b8012098c9d7823303590076004871925f21bc43a3874b003a495c96a92a1282e24f43b98461009a0d0c58781891a850076004871925f21bc43a3874b0a0e0c8c04987bf07b6085400e91d9086211843f1804b009a098c9d7823306862c3c35186df072a0e42026c00906460d2c1a4825d0246324a025c3212c420d2a00ec0090ee649cc4fe801c803f002400f806f06465c4438c86f10096531cb49839d04925b4c3be86dd2d6a0ff41a48259061e324ca84960d0e89012e004801f0646024c37887190f7e0e54047818b0aaa113c24280490f5e476421285490a5204a4344404980121efc38c86f1072a113c242808f00de0c8cb888a4f00121bc4b6996b506960d240808259005a324c1069792803f495cb98801d8de21efc31186b7070e19743df855504fe080c38c860925f21bc400e87af0fc61b642318199282d007619180930f7e10bc21383fd0ef9006e0e78f9a80331c64227400980124cac3ee896a80272c242c185df1a0d0026024800901be004c92e82428027168400c8619009a012cbdb8633002626a451389eb141a139c211897b0446257c09b83d11f861f8c7de40138b42004c2da868b24e6188c00cc7b1095d004e00e97b7009e27e4a69927f267217cc0ba85a129aa193451389bb0962006a004c0490026007c00489f900320124009801f0012007428097b729a649fc51381750c5a191c3e7801b89ce257c4ea89bb0846471c4bd40098c32006427b85dd24ba283c00489d706da006a004c61924ba283c02580670d164cb40048a1d13da281c35680a50d2625844d48137200d007e06f804880270124009801d2f6e007c4b540638c524ce200fc01f0039013eaac89f8803f006428085ed0c32019402789f90d8627ac2d88a0d2e4a275200ec01900c6142492e896b2ab2007c4fd40138092004c06f80810c320074083843f0f320dba083c7f91401007650285ed00ca007421f84e729c204a467d980d014e1b74adf4081a4ba289a004c7bf0d161c940048a1c8027012406f80130036159430c8663003213dc03385ed24ba283c1b689d70d161ab450e80a50d26462a00dc081265a006c5134081a4ba27b2009c66300261f1430c80670d5e139c3fc80810e3233a44f59645020e5fba009c7c50c32198c032804d0096019c2b286af09ce1fe42d880810e3226a42f697ef197a004c8ba40dfa4ba25aa024ca2b00ca16cc00c818d2382277406f85010c32013c0258a0d144e275427385e10f12108c4bd89a90f56088c024845d0d861ec42cd89f9085e257c28585bd1375012602680491da602c44af418d8c3201942d98019009e013403386af13ba283406f87190a025fbc00d89d5144e139c211806f12f626a4b22822308ba27ac223910281bf01ac276401b8be2006a00fc7f913e9006e00c80632d0a142200cc18d026200643fa8a2a8033013c0248019096e2754392861f0c4212ca00cc18d12be00640f680de80330b8430c804f0092019c00c897b07ba471424d89810d621d943ea80810ff2006c00f8a0e810301ac50e4019803218640588081141226dc4d2831d11ee1fac22f408185c202c403280630092019c27d8f010436020464341ed8ffe270a06fcaed137d007e33e8f09098245ca00dd16b0e5e45ba00cc1ed01be25ec00c86191419006600c81ed13520b840328063009a019c11190f90e5e020487f401983da037c4d482e10c32018c027801b0032007400f8a0912ee088c24d84fd0e4a241449e41ed935218640328063009a019c1ed83df06260fcc504897712b626fc11181ed03c6414c1fd905687e70f6c92d888885c30b844d483d112bd0b861dd82e112f6037e06f89810ba50b86170847b07e626da23dc7f913760b84995897d078a26b21f9c9770796256a170c3bb13022e5c3b287d5048701ac513418d809e012425a84d904860b84372964524ae0fcc0c680df0a81063623d861f00ca16c400d8019031a257c024804b0b3e192431b447b933a25cc1e289b087e74b543ba80670c321c646a992570f7e013c9cc84e908f624f41f9899d12e60f444ab42e189b212d427196450c3215141708a0d12f626a4111853a8a8b013c02486dd0a8347844ea453b809a43e4647864921f5138e372824389b2289c02780490dde2754121871b09c5136626c84ec8937013c0268049093513b69958a2689b312d437284d92c8a18644f584e7135211ec50689f900fe25ea274c06300ce33cc170830e89b31c6400c801d09ce11ecb4f97970506162225ac067096a13a430c8d8100de139a25ac4b509b228ac3fb89c289b3289c8e084d8896b019c25a84e9a65625aa273c7fd1385138e027804d00ce4704357968d0d1d136603386190d5e184a25bc4ed13a912d641986191b0112ce02780491ac2188a258c3a9059912be28b885c89373b4487b84c121f111ee02680492ec10b8602680490e3a0b8222fc9e70d8627d222ec5a313d5110631392410c49108e38c86190092019c17f83dd26ad)) (q (ReplayFast.packedGroup 6 0x200c03d819f194100ce6a2847f19c6001c6e186550066373c23786350a6a03fc6eb88bd116e232441f80852d06349407a924f04a215942088dc68067218402b4007800e372c0198d450c9618e40ab8dce80670104692847f19c600cc6c88c8d02c2508c9d48029004e008404b8ddb0166050c6d2842910ce19c441d813c812f508c2b2816108fe338c01880331b22001c6e580dd0cae1954329824d08ea1ccc04b869d1b9e244c31888c91bae11345e88dc682870084013802919c632340598da50852092c0a686711ac504f6ae78d628167148c976844906821eccb064041800e372c4ac95c900823512003c0071a8a256423f84a3093e06aa003c0071b9e077cae4847f0946068a02bc63b1bad001e0198d9100a204f46a28057028611fc671814902c63694059824b01b2011c23480071036159441d85a3028e03d4b4140078cae19542348006829311fc026930301d6068a0a1c031005e338c650815f01c303ac02640b39b8e1084a3786351bad015e11d807300e204f46a280331b22196432b93030282051423f8d25004203d42b28ce300ae00c46d283fd1366376c6bd8477008a03840598cc500fa200209ec0331b22014432c865702c228b44ac80ef04763494a1193a908fe159401080f519c600c402b8da507fa26cc6ed8d7b08ee01140708cc5019e01f490f40e18cb20aac43a8dc680af338c01086550ca6015c6ed825d1642358c6bd833329120ab415880bf1989015e6718d250292245441b943300ab127c6e94033806603846d280571a8a058451681a5047609646ed8d6300aa373c0a4891510c60534073c47f19c5015602a939a80af00cc0708da501ce57bc671864d1b9e1364aed823b04b2349402b8d6281cf00cc02a864d1b9d01560b284d9034a08ec12c8ddb00aa358a070c25f02a500ce0708d451b9600cc020c64b1b9d00ce0708d4501ce36946e580510cb2195c0b280331bb6098440a818d198a03a40208ca1005e01e409e81432bde03d4671800f0a5616ba09ec6570aca16042c28dd71b8e04f425d84be8067059406d80510cb2195c12784750066358c12c804d013203a46628ca1008200bca5e8079012e200407a81428067093c01980972bb657bc6928ce300af015c0a640e181ce36940ac8dcf0722046c0708ddb162209646b193cb00ab00cc32a865300aa025c21b88d082b303b40b080e71b4a372c02886590caa11cc322804d1af608ec1308259008a376c6b181490066244c48c88fb00c221ac32f80d1044e328466282ad2b39039e12f803d1b9603b46a2815901ce373a0acc63902af21846eb415381e200f20a7c46f01fd053632c86530666081a0a4c6550ca6093c23b869e81ff195c32985350869039e6e580ed0c963512070c2530235025e2c28dc7008e014402a846b2c39017606d80d91b96364412983f280b7193c6e540558cae19542b285851b8e11ac22640538ca61b9c6e38585273501460288d45029a340c0a98ce301fe05646d2815b1b9e01740a48c8d0cae195432995ef02f651dc2b2852b0aa2371caea8dc280a301444ac8d030296063c671405180a236940aa814f19c611fc68140519a4a0154671814b1a06055c6e78c8d00a2024c15b40519a4a0154671814b1a06055c6e780f900a6014402d86590cae169c65080e7012e244c435880100fa331407085871af5025ead58ddb00ba016c32a8653012d169e692805519c6055c6e795ab1bb603e4029805100ba016c32c86570caa194c03d8803122a025e34e85a72c15015602a805300a2196432b819b194201ec23f8d0301f6200441080968b6f13e46e145a784be5f7a2cec19b1941162e0c78d248b0f196432a8227055a02fc01092c681c303844d7457ba2b23f7c0e88ef2810f021c79c456f88fe066c01c4559999a15362a681cb038e3a422a6cea503a23e4a2a4d7110de20fea006c7eb026e1854223800c8a8f14cca4145459e3e0cbc78d45278a4e00b20bbc3cb08fa183c0bc87b70eba1d443ab875f02ed150639286088a77140438d86f11a1a4be201bc5df006d003e00795a08a5f182c46f45298fde14969e5847f2941146e24186608a131ff45da408d811a49fa27ec721268d13ee19882cc89e317c4bb64049809241bc836863120e5040e081812a89db0584a6c44e99a62128450b44e78e32131a117c7170d4e08bc9fd44e38daa1b3c072850289b305941f944b7874e0f321fad5ff0149002600483f48123002404840178012005a25ac0090f0509de004827681470024051401180120042259c0090cc912be0048d728943002434c449b801231020d0c009034112160048d0088f70024354422b801208aa22fc009197111760048c92887300246004429801231ca213c009087110960048aa4880b0024202442380121bea1fec0090bfd028600480a087f7002429743f38012264a1dcc0092c1d0e4600488c284670024119436f8012215a1b6c00915010c860048a788627002453a42fd80122982170c00914a509be00485248493002452742438012288a10dc009143d08360048a1a83db002450941a5801228420ccc00914050636004944c800b0024002418b80120bf20c4c00913c105ce0048428823700244ef41078012276a06fc00913b1020600489d280eb00244e040678012146a032c0091371013e00491f2805b0024016404d8012) (q (ReplayFast.packedGroup 6 0x1c681805319c603dc01a8dcf008e05f442180071a06014c6718837006a373c0198dc30082151c02a4035806a01746628041191a022201ac04100ba331407280351b8e016c65080071a06014c67180f7005e010c32c86570caa12f426f8dd70ada114446588d111a6200c439884b00f624b42e78d2503a6351455b8dbb02de0ab4169804d2fd235ea02ec0071a0600bc0298ce301ee016c65080430cae196403c8805104a589a01ac05b1942001c681805319c603dc01780410066370c02186590cae1084af38dd7006a116c2b2805d198a01e40e889f080bb017c0198dc30842016c65080412bce375c01a845b0aca127c6e980071a0601740e387691a49017e02d8ca1008200cc6e184212bce375c01a8c8d01a603540658d451b22331424a92a7018614c202ec05319c6001c681892d108618bc9628d452c0258d46924035800e340c0298ce301ee00bc0208043097a136c66280cb00f2074401a405380a600cc2db4053808200cc6e18dcf00b63284029805480b7010401984a31b85014e3208d450b16011c0178041000e340c0218c8d0cb2195c07d807b1006210c0be81c70386375c0968cc4808f159402080331b86001c68185690ad6375c09d8dc6805f00cc6e18041005e128c65040418082016c6a240419b96001c68180430cb2195c0238d2501f60104650802f01ae01ec40088212c010106020819b19c501060208dcf008e3494029852b00b21594a5483b880b3001c681804300a2196407d80310cae003c03e8cc5022e20d446480770caa570c6eb93dd2c3e015e25e84511b8d014e02093b51b9d011e0c98dcb0c86374a020c6491b9500d632c8657099d00ce32b8653006600d46e7846f086500d601986570ca6015c6a2816f0082014c6e580571a8a05bc077804d047600d4671847108ca011c6ed8dc710da12842d288631b4a05346b1405780a6372c02b803b800e00ec6814057806a338c0038d0300ae36940b88c1280af00d46718033000e340c32b865300ae374c29c84350dce51ac53584711b8e0d5c2b28ddb0b1a35ea02bc0531b9600cc64686570ca6129424b843308e2376c02b83e907fe0fbc6c88dbb0582068202bc6570ca600cc02b8ca1086611946e384711bb6014c6e5849701a600d467180071a0603dc0288c8d142a606c082885b065a0ccc142945b1ac6100c66287371a51015e02984a71b95014e01986570ca611b421940358066195c32980351bb611c4219403582d600cc32b8653006a0106b0d8434806b05ac32c865300be11b42328dcb1b8e06946c880351a8a011c077886d0b4a218c6b182050512167201dc1af036e06ec6928cc52cca375a01ac16b264e015a019c035000e340c46288bd117e22dc439882b10b620fc0198d450076017c02c846f08da11c42328dcf1b96376c6e380411b22014c671805d01ca03ac6628ca1036e25a4afa82ad056212f42648d7a80a721040038d030086196432b80f700a620040db80770556331202ec0071a06196432a816b04662c846d282291af5014e0038d032b4e226c4e8832d06ca56ac6d24041807611946e384711bb611b46e5846f1b9e00cc45b883f117a20ac0038d0300a203c40d2874302d6338c4178dd32a46129c69491dd097a32846628b452be900ee0198d45117a210445b8035000e340c0208dcf016600ec671816b00c2036406d805d00a636446e58d7b1a4a12cc0fa8da480c300ec6718035116e00cc6a280b30082373c45f885b000e340c021805100c208ec0338d91049609146d28d63067e0ddc1f481e680cf001c681804300a222dc01a8061047601046e7803b19c605ac1f98dcb00ce026466240678082373c01d8ce302d6230441288bd119200d40338dc7012e03a4b138ca080cf195c32a80dc807700d445b80331a8a02cc0208dcf117a21040038d030086014432c865701ee200403b892d0aca0344030808500ce33146c88079194203a401d821b1b490376260844a8077001c6818247048200ec6b18d7b17fe36ea068c0331a8a22dc41f80071a06014406980db1942372c41784a71ba502160038d03016624b42b295a7107e010c028806100ce36440688dbb07e234942a7808506ce14aca348da481a3038c0038d032b4e03dc09c835b1b4a26bc6bd4067991a092c11f824d048a36946bd8ddb1ac656ac0f8866f28d21a1419d8067086102ce0038d03008601440d781b7037234946628dbb07e2364406c8061047e09341228d7b1bb6358c0f882d326e101060198d45116e20fc0038d030082338c07b85352d05014e06981951941010601a88bd006635140208d25006635140cb86411ba5010642080071a06010c32c86570f2603ec2e8856b1002375c6e3807d00f63314b0f8ca0806722f401a804100a6373c29a803319c5025e45b88c5000e340c02180510caa194c4d3823b00c2034406e8cc51b22205421b8dda80a705bcb0d8040808f001c681865508de11b423884651b9e372c6ed8dc702de03bc59084a10b4a35ec6d2823d1ac5010645b883f000e340c020948319c5010645e80350067001c68180430cb2195c0cd818f1942349403d80fb1001001e073803312b2349407c80071b86014432a94230aca010446588b31b8e16146e785352946053a020c03312b2349407c80071b8600d432c8657117e053c6e7858500a6371c29c80471ba6) (ReplayFast.packedGroup 6 0x103c4b281e9028100be3eb802e8063103c018816712cd00c62069407271e0c8c22c80df062100be4e5802e800f01140038167081a06740c780310fb6037c4e74031800e06740189685196900c6206840f01da001c23f819d02ce00c4322803a80630154018830b00ad00c6206840f000e11fc0298055147600c4180805680ab03b400381670c89014e207805300ae183417f89ce80a70c2c4e74045800e103c206819d031e11fcb448bf3008a28ec01d87cf00a604a454c863f0c8628bc02a830b292e2cbcaf684df0c6d0156003816701da0132029c40d081e001c0ce847f031e2fcc022803b02ce014c12c805480af1034003847f081e059c02a4053881a103c003819d08fe063c5f9804514765a240b3805300861372029c40d000e063c0ce968917e6103c23f80450076066c0b380530602015632183f3145d014e206840f14761f3c00381670c7e190c517805300ce01541f9830b292e0fd41d040559962433c1478af080a7001c0b3818a808b10349509689000e11fc20791cb0a86474417f82f7058e5e1c1a48a930ef201146a883c700c101163e7863f0742029431b402fa3824f5c4834007881a001ca89840f12ce0174017839b008a2f4c17f93b7139e064c8db4045800e1034207805700ba259c022802f07361dd4007951301da28ec27d805500a6096410b937d23820bdc18395c501322a4c4e783eb183a02c495087e90e4a01ac6124055881a003c2078a3b09f63f4c07b814b07060fa40c98115007620f43e788b5076d00bea898275005d011620680072a26103c4b3805d273200beb38805e801f256402a400780ba103c206800705f60bfc17b800f005d00c621e87f30fea0e82017c131139e2a4c3fc9787238a2f7c5788c5728461dd409b834b1fbe0e9c166400f881e10348e08ac7120e017a003c09701660174207840d000e44a400792a123964384111802f2c8a01dca118fd3026e3142017c40d254201ac63f400f810a273a003c0b300ba015c207840d07d20b8c017805b01820c74be2878d1152003c003947f00a62032003c0ed147643a40b0895928464ea41ac9035004202fc779800722aa0e442c0858522b2072cb348a8f0fe62a42003cdbf000e00c429b93a680631b8c86182590099003e6df8dc1000e055401892a1239628ec874816112b2508c9d482b9008a0d6410f90352bfe53dc01080f50f0a4f742c08bd112523bcc8aa91510a5a01f420f800e8183030495091cb25062f5a060c0ed0186014c12c947f0181030e5aa87f316ad030651d8161009900be059805d00ae103c20683e9005e03043068a4106960d1c4e5877501863ef41118bd72542273c18392d30d4a2aea060c33116a500be059802f09f6015a017c31d00ba015c207840d07d21834520834701863ef41208223005e3fd41c88fef0c9203047f6402f866205540ef8371113a228441b88cf091e4ac4456885501a200bc7f740d18c6611dc0eb82eb0d41030e198815501ee0d5c06190ff049e0dc444e88372b51030e1c890fb0c9228bc060d64b0422593a059c05701a2025c06180c1066202cc58640c380ba103c206805b059a014ca3f8a3b2752009c0619670812f0174207840d2382025c02d84f1158e017a04bc05d012d034602e840f081a44a404b8b0d00ba103c2069129018202cc1d383a9154e030e18380988183103c206834b0eea34bc96a809881672bfc44787f9060e2bea04bc057081e103427891c1158e0d1c5f182cc80bb0174076809707a24cac04c830b00f502661768b34812f0164042c30b01da01ee0f4804c80ef103c206830725aa5a3c3ba834b09b9019e1e883c71619016e207840d1482016c51d405d80ba0f1c99582ff139e4edc030c06b17bd017617f8059a6562a4a02bc067081a015c4ac93a902120e64010942300ba103c02c875b01da0d4c796838500ee02fc0308b0c80ef0bfcbc38a5b0fea2f82033c40d00ae25649d481090732009c2078a412846017402c875b1e563d341c28067161a0bfc17b97872ce2296c79f87f5065e2d5a033c3d114b901861a982b51cf10176207840d00b23d4402b80ed28464ea4520802700420b34029967105ee0c1c27880bf02622a4c03589cf1cfa0bb409392a10162088c611405980ae03b40b0864480af103c206805700b6017402c80610a8a0b32030c07b081e103402b806100b20afc129835500ce3dac0b783f31ed201dc32181931ed901ee207840d00ae016c02e806100b20afc166863f0a8a0d540338f6d032601de1cd8f2d070a2972033c355038a073c7968e79058e5412030c40f081a016c02e805f80a60b3202ed47f05ee545a02dc253081e10343068347169e0bfc17b91f1254247044e740599ec63dc41aa8f2080af34ac02b8f5106ae3c8a02bc35506a63c7201dc99b007501561cc832b2751014e690891c80a301447f49039038a4562028c2cb206a074c7c8404783a607547474043814e0624150404189c20b4427184d4807743f44cd8ff106ae44da01ac66d252900ce1b997cb069100be12c811a800f01040298ce3006a373c0238055007635140198dd30a66001c650819100b23492003c0351b9e014c67180331ba614cc0208055007635140778047000e340c07b802f0086014432c86570caa151c007883500ee01e44648cc50556015c0604033808200cc24f8dc280ab))))) (q (q (q (ReplayFast.packedGroup 6 0x31fc1e882e7123602d443e869116f24a1499980b7188900a60b9932b004e2f7c0a280292f2e4cac59d8a9907b64a8463f8c691656088c5d74029a656009c0bd8bde804f02740b9932b144228940a283e9004e0cb406a8c7f00522cec99b9787238a17cc62b87730f422ebc18e8a99028e04dc0528c690c3e30ac1fc8851015202b44668af104d65df445588a9121a224c9428b4d06be03242b940a582e64cac0a2802916762ebcbc38c571532051c18e93370be60292014d32b02ce315c06a8c7f013a2a640a38baf063a00a20b3d32b01aa31fc04e802701260514395932d18562a640a3816718d21874b8f974f0a3e18ac3648175175e47fc386921b0cea2de206ac09d028a05cc99593890f5e4a848e283bb16762ebc54c80d518ae4cb430e8c2b02ce31a206ac31d04da4a841dd93890be61c7c3d787ad026e05ac634934901aa1444454821d250a4fdc347416b826e1eb495083bb0e3e1ebcb95818b1856110c058868f043a0b1204ec14502e64cac381870918fe5fac59d4027a6562ebc0b9932b059a009c62281451532051c18d809d16764cdcbc383dd238a17cc62b92a1026e0294634861f18560fe42f2852502f9029609b81790a2205aa04ed32b059a009c62281451532051c18d809d18ae1eb409b802918fe4e243d7871f0be6029410e868f0886062c63493490a224a6c454418bae56224461540a584da0b3418d82c501aa02c46349559185500a64c68097044600a444a409da65605140a3932d1856059c0058c68804f4cac0a28a99028e0c6c3dd83830f22009c3ac850f0a1a31a462b809d0c3a5d3c9968b3b271205d4615826d175e31fc958809704461cb4262402782e64cac0a28a99028e1eec0138c57265a5e1c6158b3b02ce31a430e974f271205d45d78c7f27ea4ac2013c1732656051454c8565014a2ebc01383dd254232dc63f402795322ebcb398c69026e159429587bb167610b463f93890f5e1c7c30f8027111606266878990828f0f1c5d74145a6562f52014c7310ecd009e0a2814700e600a4013823101a505f62308fea82f74edc5ea4173a65614720b5d3b9109e238c60c41598c161eb43da82ef0f8e05620b3c167115623d434b416784da1b120b2c31d0786144430581792772213c16d409b81360c0a0afc0ef0099056eaf794231089056618e83c70a2246f429785112eed055e1578d16803708d42ac801b1d59053e0c7814e82ab05547509031037e40420aac1551d6a06d477741558362072c839414f864646b20a6d59f05861554a2c411f823e068a0a5c101067905263d6936b2a9d050e821903b0e66409a0a0cf130c7e3c5209ec25500a9045624385d681e703cc0198a19006603cc02f8d3106460e743e1811508a903ce0798129027903ce09e805f064600cc698839d0e9a1b3404987c306960d3c383817126ce0134a5384eb0af25764a7e95f305225834a03934d01e60e2209ec323148a4d841a5405f803a017a032c32324be024c3e18399073a531c18986dd00ca1f8c218405f8286017c09180de80bf0c8c1a5805f06ea037a02fc323069604f4019809302861c64b88814106fe5b4c57a86f300be1d148ec86ae816b09a405a414186460d2c09e96932da60dfa078c37506e60132019c01d0065017e1918093098e05cc10491c32d2900ce0a48323073a00cc077850527b603c407280eb02824c0c0a5862700bd052e191814926fd00ce9ed890f064605241ce814d029600ca0a6c141009905260a08323029203c409e804c82930c8c13d8141029a0f940a780ef08160524026414f8282053c22e41539676322c5788c7f1856305c5d7414f864609ec0a6803307c905360a0845d27e60c8c0a6814b831e052c4b7414d8126523c992890e8297096c1a541498daa1b3c1a4825d0e8d050e9ed890e82834f6c0a08375121d0506091896680bf017c191839d030e0a546a68b45139219cc1458cd4827b097c133413bad7209ecb5540a38a2e196a03bc72900ee028a09cc7bd1679046e2a681d303aa073474241158b8a34643a7410980e21dfa082cc53217e0cd489740ff9ebe3d4c1588e7e81f7061c18940f9ad5e154c14d405f81f2017c13a9755139d03e613a9755103203e41ed805f1461026e4ac809a81f34ca49cc40f7a1aa0cd47c340f582d25b72076ccd5101a0e9c01740e980de591200cc7bf0031039e2d480de81c701bc92b40dda2ae3f9c0e78efa81b70f241c740d98e32152206bc26b075617ec0bc88a508ce0e344078755128625e206ac51110dd034e22d868e80cb170403240d180e203bc0768c468187455c31f91548183031438d8502816702cc0678e5481673b6406a8e248133181c8df4097863a09b4387822325ee486ca65891103865f1a042c7bb125d020e38f81f880fb0f443cb4045864e011203bc08f0105019e01584fc80c31efc15c405f8f861bf202ec71919d1016e003929c80af092400b40558826001c20a4053819e16b2022c5ed087100c66b58c2c800f0214003402f97be1fcc5f04007805e001c20682e3196a4a8461791c1271613c45d582cd17522e145d381e5157900be0498007081e00c45d5802f159100c60228031000e103c206830705fe4f6c2cc87bf25aa591492b87750696319c0ce818f0b56014c52b888b011618da029ca55170a2af45818b9907560f2c2f09156808b) (ReplayFast.packedGroup 6 0x44c23f81a32b3e5ae40d3816b019629ec391966b2b3e01dc13c849c80ef59acacf8077059e127203bd32b029a5164acf97b905b21fec25388fd0126085403b8593021505ae0de811308fe068c99a959e8197032c0b581c1039a404a0b5d077036a40d2065d159207206cc83f4095a65650bc603407980f2032c41180948297052c3df802702621e242f0802502e60eec0b592a124ae05ec1e38b03175213cc55e80d712f22e7c4a0861f121a33dc5c8417b8f1214343da8a5514862a3418e84f3244628e449f897882e7159429585ab004a1ff42f0814b0f7e009c098878902e60c74b7a82bb07520b3410a817d02f6290c2798a3882fb168c09b818882f7298c1ee8a4282e729540a58027026205ec30085e102e62e44013813105e60094bba8b0282f70e941d583a917162af419082cc82e714ac2b28173173e16ac6ae82f3004a2c0c1ee91c5266e45d43b985c5272d05ce98a86bb03b505ae17983c7077a298a0a5d32b004e04c43c4852b0aca16ac6a68599121e025c2d18137132234bc68782ff284653cc20d4105820a2afa087c1a9035a043c0a5416788fa20244a089392cea202a010c02126c905961fb8b02827f190c324916481fb4cac63f40d181a203f472b82871c8d03f6147828b216503468619119051239a2064d32b121d00fe378871b007d02d605a8c1b0bea305201fd2f9007e14ea061c3a304d64a1a020c04105a902d62fe85f71895029654191772111020e0f1816480fb083409f81870b860662012c0250106025c3fe826d055a0e0c17983c525ce22ac43f890d00fa030c5fa870f044610748f182bd08862fc405486f509ea2f9a03ec083004a0bcc18e87fd14fe298a012c083004a01f45cf85dd04da29542fd83cb262901f6012809700d6020c38c971f14aa2e74300807d0c3e55645cc85ab1aba459a03ecb912fb60e0c52a807d17521c64b8f8b9d088e02c43df82ad0de217a404584631ded01f638c971f0b6a0ab43d7972b014a16241018a6701a5009604b806b01061c643df826d055a0e0c3da831d078a4b9c45588a9252e21fc4499285128a01f414286eb01a203242f980b52e3e059c0bd87e302e605acbb4817d004a2a1c53b86530f0e267c07e80850bb211e428585d50de216240478203050600ac06940258e2a1c64b8f82ad01620af410e80d3004a00ac141834c82fb29a460a8c1f026e1eb45e6899f043a18fc9f0868e82e722a444982230f5605ca0bdc7192e3e22a49428893078a0c7413692d525421e840b5822302e713141b08a69026e30520b5c26d18a2308c54680b7016230fc8dc822082cf4b9c455887f078a09b4171806f0f1a4a8461193e5151902d606480d100fa0a1404192e7252e2514455890d078a0c7404b806b0e32188c07486f12fde1d2c348850725ee02d4bb48817090a07a40b382cd05fa201a0b3c80911d62e3a064c0d101064b9c455890d078a0c7404b806b0e32038c91e92730ee65d740648cf925ed034603e808325ce4a5c4a2809700d609b406882cd028f4be4186806f028b03c402a40d1901217642ee85e1062e30ec67e980518b501f604192e7115624341e2809700d601f402e869106424bdc183831d301a029c1b682731256097410b9769016903263119389016b2a344bf8c5c80fb020c97388a9250a224c1e2831d00d6025c38c8a3912fe2b8cba68adf00fa1eb409b80b7179a2ba456d821d0f5e1a3caac8443112e2b5a041c09700d61f343e483a907561f3c05a82cd01920c840418abc819f07a42ca815e81070eec049809700d628e4067927301a2020c56f932d2e9a2b5c0bb8ae281070c7404b82ad0f5a04dc0ac8ae32e562b5c38a87eb016221445748443010503462f98a3904da142c8cb8ae32e9a14642e08adf15b616aca4f8e0d1321033e51c82ad0f5e1f8c3d88ae115d2085456f82230c021c02064c719055a4b54b2292a100aa1dd410a8ae106c6033c57480c91579033e37997630846109406840c9878a088c1548fbd15be04dc51c40b5816a025c3fe82ad0706030e5c48bfc816b0eac1d487cd00d6025c38c87f90ffa09b43da86550e1e0bcc1e282230f56032448886c725ee030c34880b481930f1418e826d1022226415e922106ba0d84067824b05e9030e1548acc816b11e438c87bf055a0e0c1b183e125aa0b345669231053a5e8204bc09709620e0c3f98097126a2c2c05a87f30f8a35344bf8c6a816b030c1c187f3012e24d458597c5028a01ac13687b50f8a16646a680b519021f2c11187ab0f1a131417180c8818701ac38b8145012e2c2c1c182ad07ce1f1402a8d4d016a176432180c322a656ac06ac4b32fdd025e06a836316160e0c15683e700d61fcc3e281450b3235340b381471902088c4b880972f2a0eac3e7869105c62bcc87e8a172eae105a0a3c06b028a051c06a416780d6051406a82ad277e051e38b82fc828b1ff448440d587060ab41f387fd0fe6015460440c9a5f230b205ac3cb0fe61f144068d0906360aec1b68af2814b0db45cf409da34e4ccc2dc88db18e900a6013813080071ea400140278ff205140b9932b004e2f7c1ed92a118fe00a462b932d2f0e30ac54c8b3b01622fcc5d7934d00aa544c11183d12a323b42014d32b004e2f7c014817b167500a60b9932b005230ac0a2802717be0f6c392967715e22ebc3958a992542)) (q (ReplayFast.packedGroup 6 0x49c12285ab0c2e534c28881be82af01bc17f824b060e08f41dd815701ce08cc1f38255063207be0f781ed052507be13482e3024e1fcc37581ed18d6194425480310f5607bc6404127835e157c3d381cb024e480a0abc2450c020f9c2d594d304aa4f2c312927680bb01740ab417d80de09620b7c3230691017602e82cc82af08841664095812a09eca1f40ff84ee2d1a070c3d507a22aa206ac025005d02fe010805480b70d1407f83311dda4394158911480a3041488f8f79104e44ba010c05b01de05bc026825b136612cc06a94d901e24e6c0be8cb504aa096407084e924e2092c1e8802101da0e6c0c880d1047900860ab8ab72d0202fc010805082fb591499692a680b705f40b7805b0e9a00a20bec0d502fa4d6c9508cb482fb098c0a1936301aa59140f580c881ab05bc205824901aa05f420596b50e99035620580c904921c6425080d484eb0afc15e827f04ea2bcc16681af0bda33ec63c8c390402177486542bd857e0b340d78a9b167a1f0c00b8af3004e04c42aa82bc857f032465a8033806603cc0038d312df247dc0c7840b12cd0af661686110bba059a126d11f080244ba116c66b260208b419b8471049a0da49a542bb83d20a6e0f5804c84fb09e413e829a85730f74393803a856f2f2452f8d58856b143461d42af830e0196032820c855b17842ee8c3a82cb0594589424f8346129c0d3424380fe10ba074c62301d2189a111c007303100d63a680350e95086e310901683af0804463888d277a19ac19b8339049e11c45d641998a1e17ec26640d7826e18040eb406ba0a23ee40db8ecc80bb0ecc1d38574809709140cc8bc700962c9401281c68097071c03581c7019e071c0258c350bc21e245ce87bf03322f1c1ee8a7709e65e7c56f404b8e4e035c1568bf107ba4cdc17f92a116e62fbcb32805d24ea556416482d92c6a012c59340d7838e033c0cc8bc7038e0094592802702620b8402ec1c7189617740cc8bc714ee035c5ce805d078e0c7416683a912fd06660e380cf038e066462c807f085e01aa0ccc7f3038d033e3fe8bf080bb00a456f80cf00662f1c183805d038d033e56f8307038e30143f98c5880bb0914012805d164a033c2b1418d864e0c941218421084d016693f8185000900ee02c87e900fe1ec401d8a77038229c40a58a5c80771fb43f487b10c4617943f687e90f620984311803b00aa001c274858880771fa43b287bf0f6214a452a87ed04c2188c01d841706160c340c6821b14310636259804f0ab9012e9df82ff082d00ee95092b50832472c0258647007505f613193ae801b216407e81c1036200340e5407f80fe111403f83db004e0abc3d787b10eea088c035858f02fa2fcc9c38397249e06640c697cf2485088e03f877505720ad41ed87af0f621d94bcb8bf302fe060ca898623005a4be493d96e706161aba03fc2490e320abc3d787b10eca01fc3f183df04c20adc111823723965fba15bc7bf0ffa216407e81b1001a21c40e5407f856e092415787af0f620af43fe885901fa0afc0df82bb036201fc01f81ca857f0af43d787fd01fa21641249257055e1dd430f81cb04c2003415f81b0857b092492b82b7055e1ebc3ba8b8b17fa098415e861f17ce003458982bf830e503a15ec7af24ae1ec4311803f05771dd4b8842b78eea4e641248719098e0abc3d787b10eca1f8c1ef82b704c2088c3fe885901fa06c400685410395088e3008b8b17fa2c4c09b82231f8601849e584ac85730f6c9cc42b7846e472cbd842af8f620abc5f882b700d61dd4b88877507b64e643d88adf0eea0f6c9cc82b5056e1ebc3d882cd173a314459283b30446425453b97cf0fa50ade3d881c6856b0f6c8fb9407006634c4079885300a90abe3d882ad8ffa071a03ac07509710036111870f0019024609481e903d60242155c2ab2006159c80442ab855646242b6917c8557159c8bf42a983e20ebc5a042a1841a0a3a14ec5dd01ad038615093192a7e03820e4c457179d071638c806f0e95050e0b8804c817b167c2468733017a050c75781c50ef5050e0e781c91f3902f6246859f0e6602f40a1429b8f82149c00442918b920dba0a9d32b02a5004e995801281db4cac076402fa65600ba018d32b00610a3e995831484f74caca174127a656049a139d32b1611099e9958c9e84c34cac2404259a656353212ad32b0b31094e995857084974cac6974249a65628c2123d32b101909169958cba84834cac445423fa656339a11ed32b19a908d699587fa84674cac619422ba6561a1a114d32b14e5089e9958c6484434cac61b421fa6562b6210ed32b2859085e99592fe842b4cac5104211a6562892104d32b17f5081e99589c4840b4cac4d541f9a6562b3a0fad32b138d07c69958b8c83cf4cac5c341e5a6562e820ead32b1629074e9958c76839b4cac57841cba65630aa0e3d32b18ad07069958a98837f4cac63441bda656301a0ddd32b160906d69958b9283674cac5d941b1a6562cea0d7d32b191506969958bb683434cac5f44199a6562a520cbd32b167d06369958b3683174cac6364189a6562fda0bed32b18f905ee9958b5a82e74cac553416ba65631120a6d32b1735044e9958c1082174cac3cf4107820e4994115839f0922124c065c32b005901de53d81bd022611fc0d181a72b3e59ac03b84170586127203bd32b037a) (q (ReplayFast.packedGroup 6 0x17940ad805702ea0b3a02bc3c70c0204dc9a788ad10aa077406b80a903be191cb58401184e61ff40648111002216d4013827309fe4cb49db80c71a6e05942ee80570599044600885b5004e09cc08880c9265a0a4c66e8d37077617740528bb4802300440988147052e09cc1798bb502b2298a098c7fd04e5004e16a8d070026009c064835d00fe09142f993b702ca13fc13987fd059a04c499680c700af059c02b8acc82630b54683813106b90b56064835d276e0594013807f09fe33742c182732e3e5cac06385ab0162178411f82d486bb0d7401380c909fe33742c18273059a00dc683971f02960a5a1aecbb507ee2e12098c011028d00ce019813080330064098421b843604c201ac035026109c6138813081e703cc098435b89ce04c20e2c1c502610c86190813086b34bbc098403f807e04c21aac4e902610d361a6813081b3036409840c1818204c21a9c53b026108be1178130803b00740984305860a04c21a4cb0702610d06279813080030004098433b89ca04c219cc76102610cde25781308407080c09843358dbe04c2197cd530261022e0458130865334c40984327afda04c2191c48502610c7e23d8130862f33a409843158e9204c2188c6d10261025e04b8130861b11740984045808a04c2185cbef02610c26bba8130860f1c140984303903a04c2180d7b102610bfe40b813085fb5f3409842fb942e04c217cc79d02610bdec13813085eb49ec09842ef8cee04c2176d7ef02610baea71813085cf5f9c09842e386da04c2170d53f02610b7e93a813085b70bf409842d5ae4204c2169d76302610b462f78130859f0b8409842cbaed204c2164c87102610b1e4b18130858b5c6c09842c38b1204c215fc57f02610af6b4f813083ff07fc0984293ac8a04c2140c555026109fea75813084f74b540984277925604c212fd2f90261096e96881308493495c0984245a4e604c2121c6a502610896353813084431cf4098420d8e3a04c20f7c71b02610726379813083731bc409841b78dda04c20c1c2f9026105f6283813082d3140409841638e9604c20a4c74d0261051e14b85b504e6009c0988cdd0c16032403f85dd05e649cc16683190f5a188c3c584a90762160c4cf980517f1004666e8027026209cc3e487cf02221ff414b85110b6a1ed4064807f276e0bcc9398165059a0c643118145085a00442738bfd02ea134c35281490ca62fe20a2c2730766050e3fe8acc82571e2c1664111861209ca084d6dd2ef604aa014c243005103b600c802881c3038455e40e993e6166c229862681970ca406540dda2ae3f9c06e81b92c6a41f2073c18327d5038e3e1839b00721b3c16f40a582f2029206fc25f0211025e241809680b3016499c40cd8a420722052c8a507161aec40940a18c1e2192000c7bf0001022e3df808a812f1bc41c3403d807a015202cc5e30a3e1f0404993b300b213aa01ec05f083500de0bc803707520c6c35d86b9071a2394937403ba34e082c0508a58805b3ebc31f8fac80330064183830d00be001c02a8143005a286435180f10a0203a410680ec805b050c02f80070076006417f830b061a17a4016850101d206da016c5e900aa1bc422a89870c4e120c93d803d02c605a418f87c32a2615541c3828108a60444016403d934e0ff48f0959f2e3900ee00c803d000e16ac6c385e903dd006601e830705fe017c00387bf25aa038c1219645011601543b285ab0b2200642f4803b009e2a5a00cd6450c460064688403b8e325bac2f4803b148e033464c40198de2591435b80190f7e4b543b280550b22022c1218623044a051c01c8c30810f0ed4035c0251951013ea4f824107560ed201ec30b061a017c027803d00a9013e185830d0442013c035805f01be591417f80070346567c01c825880d7037c073814500d6021c003805f05fe59140be8986810f001c02f82ff2c8a135c052406b800e017c186830b05fe037c0a2809701ce33241229645060e0acc3ba82492a260e5cb388905082a117c0be825900be001c90e808700d60cd41234249860e037c0738145000e017c186830b05fe09142cb861b05661dbc1128554848b00f420a4145800e0c3418580df01ce088412d805f2c8a025c1838249048a051212dc04f0bda0fb2124c5ed0d4503b60768a96848b534c313422180be01520a1c30b061a017c0a1805481bf017c185809701be582c02a40df8bda037a0f7c625036f0bfc02f8007014b02940bec25504b20f44125414581da41e206fc05f000e051409280de828b528496a8c94812f0c3402f814480df2c8c0a5804a80bf01bc04b822100be362a0abc96707cd049e7748fd5036e41b206ac0d50495025e0938221060e01bc11e8247076601bc11082ff049605f40938157000e025c01781ed0526096a0bec12704420c1c17f817d00de0eec122824b048e2bcc1d98097005e07b45d8862518d60c640f78275046509163f9812785c6001c037817d02ae088417f8307024e0924122425ba2ce193483f4249849609540e6826908aa157c28081ca848b01bc0d7412780de06bc11082ff02fa01bc1f382ff00de092c2f9830700de0eec171871304aa46fc4a592850be607341348127048a189405b94d3046508860378cb482af01bc65a85a102fa01bc1dd82e305fe0c1c12582cd047a09a40ab80ed076606bc42c86070e26) (ReplayFast.packedGroup 6 0x23c0c54021811e0eec02a83bb008e001c014802106aa544c1cd839726ce1dd43c080e7030e032c0748624808f0eec00783bb00aa0eec0478111000e0234014835524c647dc1cd95050242013c07083b3008d023e088808d005208ac1e8822880ef01dc088408d81da0eec20b81eb027604f40f4940706fa0152043c111042e056203ac1af07aa2162027c04f03660f440cb406582ea4b7a027c3d707aa06ea01ac1cb016206c2016c7fd10b100ae81188472019008e9e888d9269100568128fc503863b5a009c2250099002e0c197b280030004015861f002a1714009800b00462a5cb1a80290032187427f834d06aa0b9c0378203068a18fc88e82c7056243ba011c00b002a00a400c802b000217142e6861d002613fc3df80230fc600b401a803d1432043c0ca82ed01d60ce413180f105320b8c166804f01ed00d6016801500460f7401580010c3a493c01480190b8a004c00584ff0f7e06e41a6808f04060b8c0c7879b009e06440ae81ce805b0054014801900020d3417d8329005a063c0f4815f05c65fc402e402d802a0064011834d07ba080c000802b0c3e4d34005861d0052004c171804f00de191c03a4023802a006427f8055082e033c1614015804600ac016869500021874261818f002a1714088861f002613fc01a87e90eea46b4147801101ba18fc8964035805600b400080150b9a1efc1f081b9058100b6011800100560614b14818f0b96187427f808d010e0d2c21483470eea0c9413d802d120e019401a8557161d021e00a828f00560004011808d010e1714009824d0c7e44b4200911c811b5af4a1c40878056002c00a861d00a206f2035cee52226398485c8d4b04f101961308906805b008c000819105f200541f040238056000430e924f0056000400985c500162864b32861d022208fc01186471949008e000800b002600ac30e85c5002a0144088802d038e04dc42c4015830e000601581110046019400a80010c3e1874009800b276e00440358095284608fc046406ba8425a04596405183ee1ff45f8814b17d9008e00a84ff037209bc9cb877307c209ea00ac01504f61dcc9cb401580561874009802900161efc00c84ff0372058c176812d004605f4348834d0002187c2f987e307ba014408581e905c617a49cb830d06460054285825d03f60b34081810500d609040e380fd0cfe072a035c5e1010e1ddc68d405183d20c7a011c1112e060142000c02b02221874009800b09fe000401494f3004601ac028c5e900a101be586806f036101ae00c81110816033c31b82dd00d5008e00080190056187c06994210816033c01193dc81a700ac30f94590016000400c801309fe1efc06980712f5e03941978a190f5e068c08f85c10679034e30f861d2bee105a000c487069a06e401587bf019e02540968000819f1a541aa4095805604443df80cf00721f8c08a80d305220f8415f8095056d045615780d386f209f2067c02b0c3a5c0a063c0c70ffa2c4a063c02503ed02367eb8eeb038640ba015c02b048a1dcc08a402b8492002c0098147005602340c380c70b8e1efc1f082bf019e0444300823f012a459a063c3dd0222064c22a8ab700d60a9a046c2450ee653fa015c147249d004e00584ff2e3e16aa005c01300161f8c99c40138026002c3d8877529aa4d8c633401380161ec43b285e5002600ac93f4013801604443d887650f7e1794294818b00260de4008836a8057063c6bf400b801600aa028c8870c8e221c31f802d1d7e070c80d400b80164dda015c08d04e6091430e861f00a217940c085cd03725dfc01580130222056c1bc8296805713fc063834d048a187c1398051030206140c3861d00320bdc1768203050600ac0698343007909e614480788417082c837863f20e1082e323864d229107de284857483e7190c10541818bca069a028c4ff0fd249fc122808d09fe339430f861d04e617949cd855b26f214ac0c38181030a130c1a680c7084e09e40fb81f307c2088c1f481e9066e08ec02e80510c7e3ddc68d8cab184e44b2150d5c1029109ce04684ff04e60ae4b8f82a0857313fc00c803d16ce0bb2150c08d002617941399621152d0a5e0088d5e84fb00445f54273831e49fa046c51906de57e4094808d0a32024c2b085c5048902363df851901260234218418da9521aba046c18d011a0d32130c09305de0c1c188843b04f9042608481aa84b317ec1bd41c586520e7208dc1c3200901063df8041038902f605e83148037046c00d4057802e015c110c0270065015e00b9693004e015a105c64f20e104861e98b4b07a22c0203acebf20b60ac48314051849a014201dc5ed014e1bfc01d91a7087e04841058074819f033c0e3406b876a01ac12041dd850e0a2c0348bbb03a238d20e7d00322ca443486a88d51f0d070677783311d01011e2bd80471fd2073c77e418b8032105a0b2c221008105662fd818a829f3f4481681c31dc9051e30e827e828b1fe400c82ca822309840e0825900521fe40888309057104c637f80a70bda2ddc62684b88223070452e80251485035e0be8b7c80fb061c0e487d100fa0b42063c4b5058502a62bb85aa80af053c07940138bca0a82008c0c90022341c01382cd19ba004c147814500fa0d6a009c0111a0e004ca69827305e60044683802709fe5c7c14b82cd0ffa004c5da80251626)))) (q (q (ReplayFast.packedGroup 6 0x4440288027004a22e400e8003039a0f0c0f18011002a101c17293b7036100962ed81110006203c47496ef016e072c012804a80a304440018027000206fc2ba816b007f073413581988007009c001803f0093006412f403f80064cb43fe8bed0222012401f80570f122fc43b88bb48093009c000806e807f01440248003004e1efc0dc851b05ea00fc04b825f06a6090ca8e866680a30144024d32d00050096aff83df0c42009c27f87bf043606e40b4801d01821b5c1bc8011274a0122001c027000600740128003005214fc01480270002015c00a81110c0a01bc0ed87fd0dd62b32012c003005214f2001c0270002000c0128c1b181e2efc5c881110ffa0a744c28be70f42019a01bc027064100960018025059a303c5df80370221009600180270002306a001c0030f62017c013800100d20094037c7fd17e90096013800105ee0094594406980061ec402f80270ffa01a45f682f7004a2c8a034c0270002000c3d8811100be00dc16687fd053a019c56682ad08fa4a2447a92cf018e0bac0ff8bf880cf044401382f7064246340cc8abc80bf009c27f800117962f0c2fb92f311ea235c0fb801905ee044458693d109ee06e40b14003804e0004156804b00be2f2c1da800317ae1ebc030c6230489017e0138001016a188c3fe81110096009c00082ad00be04ac16683a90636091412487a10776029415a892480bf044402580270b56000415684ff0f7e024c02f8bf5178a0a740bc800323122b348248bfd03921ebc355405fa66e0094037405ba06e3f840e18ef480a707940da81e702ee06ea007c00f022100ae0f7832e802b08d40138053002a00ac06c9504805708d49db801100a6088c015805b15421ff40b9405b80a6009c00a8847031e064c000805b0ffa073202dcaad159607e42ee81052a2e016a015c053004e00540008191108e088c0308111031e064c4ac802b0552017c05780ab00ce3f1472991151eae04cc097822728c6045a033c28b050e0ac472195171c990186711828b1dad00ae1d682cc802b014c0ef8235004e13fca2394c728320de400896290446084c0158067002a13b4030876d038900563fe8015039900ae11a94c72832014c01396290462084c111801106f2077c27f944700be01a40bd81f900e2019c00ac11100560a1c00a402b822200ac76481c31f6901c623f81611892292441689a305160ac47264069859a0ecc566406783721b5a029c235004e0444029941906f20044033847f0346567c0aa8861049e2cb2033c11117d6022c2044053846a009c03f84ff00a61fa202fcaf903aa0ecc5504053a88e08d41c9807f00ce10c4029801106f20e5401384ff0fce017c05c80a880cf014c11a83df072a009c033854b274a2cbc187833480cf08d401384ff288e0de40088053072a017e59681b9092e113a029c23500220de41ef8395072605fc013807f09fe511c02981ad01f2082a029c1112b3e126459681f32b92049a027d3610079003e1ec800e808f06e416f4039801e011c01c805700be00a43e18027009e063c189819b047a01a41648294809f003c205804702de00e402b805f0052014c1898247047a013c12c87a3050e43041988f4a80a7003c205804702de00e402b805f07b200a44ac95050322091c11e804f00d22eec0ee81d10c7a5102023c221004e003c029818f298e015c68f8219033a07ac0cd805f07b21f0c0db804702920c0417d80c12b820e74244843b0195014e00783d928fe00e402b840b00be00a43e18157004e092c123805300ce531c10c8d1f03d606dc02380c1052a331c0e080b10061019e00783d928fe00a402b823d0496102c0ab824700a600e402f95050326019c013834880cf0a5466383b3038202c40e5405381f600e600780290f8600e41ca81870c4e009c14040398072003ca63805700be00a401380331a3e011c31385e90101011e0198359036e086201cc00f298e17cc1ec802900724dc402394d30882534c348800f081605bc02b83d9005208f412a82470496014c63581af076609d2029c7f324c248ac07e4047801e102c0b781e907b200e402f80290b66009c023819d033e013c0b780570f8608f4123824b02ba19246068165147e02c40b48030809f292412340478102097c3134039801e017c01c8027029203bc03d4039801e531c205805f07b201c403982650472009c0dc832280373cbc79081c31cf5003e076841703d602fc00780570322256401380212a260154023816d23ee0e5c0c38193031e336c1be92671366034406f8263043e4da4178400fa7e64994014926d01ce0e641cd80cb0eea1e0419586d5007207a4c0b800f0036013c08386250c4e03a424584530936128c0d585510211013e93680e70072605c007801b0052013c31394cf0c51013e8cf8039000e00840cf93f307320e6c36792650eda039c065804f08425a8c58f80d1157a0674605926d302e003c2468903003607a40f5877507d212f4033848b09ae229c9cd859f017a1a341c0863708e602ec0a8935325fa0fac0298ae4809f0e6c36a86dd24da039c01c9817001e006c1cc8781019610ac01481ed093e13bc313403987361b741cc832b0f02039c065926d00ee013c04681a32b3e00e412884ab085502361cd86d524da11fc0718416809f06a40d3959f0add011e02a8019019e105a010c0210776) (q (ReplayFast.packedGroup 6 0x244078805500460834176400d804e000c00c8033082e00f4011820d05b500260df8001802a1fdc004800100b20032000c0270006006412f80010013005401080090482071c0b581cb0e2204443d28858801b004416640098a3e5d74a668021001a0094001801100122864013803d05d20dd41b9830c8013009c2e68021001a06140ba8111004a147c001801900221f0400a81df27ba06440c782e9039600243ba87a10f660d3c1a584cb23a2102c16b81b08013009c04d81eb05d20064004859b057603348ff97f105410096001804f03d216ca010c0270092000a008c003004e0054088860700320044142832d0052084410a80450f4e0c640f6805d005e09acbb780db096e22ac454929701fa4b3c43c888d12a20b2c04c81d30d6a080411689008023009c19680110016015c9f1802305a601540f482e106f9004601380150222181c19680210f8207e401d828f034a00441e683410049008600a87a710b1005e1eb8021079e2c32003c04327c6005c01180a7000e1afc02a4007814e1764003804b053606b408081a8809707a408e81ac800f010c05385d90096001c0d6804d024a0df401e404d814e17640258007035206b402180f50079012e37f80a70086176462680ff22b601b2021c0030bb2012c0918043067e083c02681eb0079012e0538119057606b2000c00100c50116000807480830004043403f800204e201dc00100f900de00080d4806300040a9402f800200ba016c001006100ae000809e8053000412a40258002094a011c00107cd007e0008c6a803b00043134015800206ba009cf130c9a3b0a008c00107c50036000948c800b1fcc0008003001e00bc3fc820d00060064002829d05da1a4400685e100020cb412a823318d60f1c04e8d32801b000414e83b30f162024bcf893923764e840ba809f17450016002800b800208f2002c00500160032002c7f9065a072417c97bb28b200148e8814506a10036000802707c609c2005c00f00ae050a002c20d0015000e0648001801a0fa40138005005a004c008800100ae0b340e6800301b206c2001c3190006009c13482e50fbe0f040e9832701f9000600683e9000207da009c027001a0fa4000801d03ed00163fe800c800300343fe800d022200b40028027000206fc0418014800b21640068027000a0004088804b010606fa002c111000a00341f48383004e0a4c1f08045007e073437481d2800b00341f48383004e0a4c1f08045039a009c000800d005a000c1f4838305260f8402281bf02f200fc13f85f3063a0efc0f1852b0186087413582110396074c45588a9115a5c643dc88550ea6145407e81d9045e02b400281d705990036013801f001a004c0dc8040803706fc9e381ca802b4cb402540138026000c2f6801f002a009c01e80290032000c27f80010f7e5d240d681a7021a0bb400d81710b6256ac3d885128037000cc038a18802b000c01381290571004e00f80150026009c00c8003006e04c2009c01f03d2009c0f58015063e008c01d8013046e09fc006840b022200a400c80030a560004012805129d20b3402e802b080a16042be823b1f8e42a400d818f09f2066c0a7805b01660da446e8fe306ae43b200dc01b032201ac33d8333051201e473d401b829e0ccc00d405182525fc4483402b803e07a401381eb002a0c7c006840b0052000ca7482cd00ba00ac0cf819b027e156c2518c0c8057007c0f481eb0076004c0138015265a1ec400c800309fe00ac0b185ed01360acc8ff84d08057009c0dc4015802a007a009c02700260052006c00d004e0a4c0254023804e006400087bf05ee0f74bc393370f5e0c2c31180230676052416c82570055007e00f932d00770034025401f8076007c02b80c7008b009c162403b803e015c001803b004e068410482c5034a081c0fa8027000206240ea81e10221007e00f81bc800b000c28b87b1004e1efc28988b1008a035c002403f8006145c2f687992666469c52c80a3025231d200fc027037213fc0008bf517ce2b342ee85f702220a745da801d059a20240b38939162623bc1fd8065281d003600185ed001a159401384ff0002007c03f83031299007e013800d037a00045fa85dd176a007c013800117ea14440de8003060a00ec5f38bf92fee194c3c388f3010a2e2a00fcacd053a0442006c565001a009c00c8003000217b412f843f003e0182012cb9f10b22af414e8b848047009c0008932801b159401381110c02006400184ff00021efc0dc85ed002a097c0b18623048a4cdc9c48089031a1d943b98525001a1184a4e82ab0d46063c31f81410f9e046c81c401f8006007c14f4015804e13fc00c82ec800700540018057004a06f40138001037e008c088802d010615d2012c023004e00542b282fd02d20092011c00302d6008c00a80270002015c0018111005a06fc2ba819904da0b140d840238222009c00a81c90006000442c8057037e06f4025857505fa0a8c996831d09ee06c401181ca802b000c0138001002a00a40df811100a2159499682932f0e0eec0d880530aea05e418e803f11fe044c456847d11c2008c4078a8a80a72af4102814d036a079c029826b03fa143c0bc828d0141014601380150032097c012c003004e00040e38623266e4e2400640158006005401681f0802b000c0138001037e000c0b58003037a) (ReplayFast.packedGroup 3 0x57c12e80a704ed00260138048800f0b341d9800a800300040df80270222000c00c80150372001c1dd8017082e015402384a104b5001e01380010006006412f81b9001a01040888007005e003c01c8057006200f400482ff2c15001e0138015026a203c00c825f02f20e0c00a802d00361c4423e80070b7e01743ac88ae8013009c00480030032000412f85ed003a1a8a004c027000600240068111007200f4bd78019009e003c3e18001008206e412f80c1003a00d400940098222005413380090222004400a400d804e000c01980010222003400a8267037e00460b582a502f215d2006c027000600cc00c800d03d6))) (q (ReplayFast.packedGroup 2 0x1fcc008800d006e00bc9f1800b07560a7400f907f0c9a191c8b391690bca013a008c009005a1814088400d804e044401c81e900120064000800d0022083400287f3005e0b3414e801f008e0bb4015815f031e5fc2008c111007200dc000400d804e044401c8001001a083401b400d804e07a40058317057a) (q (ReplayFast.packedGroup 1 0x340888005059a0b6c01e4007800e00240f6801c800f009c00087f30022003400481110016003c0798057007a5ebc062803f000e3bf2005c1110002) (ReplayFast.packedGroup 0 0x18027000e00240008037041a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35429 : (runProg 6 (evenMask 217) (s35429,get4 s35429 0) p35429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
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
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h48 h60 h64 h78 h79 h91 h94 h100 h102 h112 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35429 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,Z7281,(R u1 Z4 1)⟩,⟨Z882,Z4680,Z882,Z882⟩,⟨(R u64 Z1624 64),(R (R Z5647 u60 60) u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u48 Z2408 48),Z6646,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u65 Z206 65),Z3543,(R Z7451 u94 94),(R u65 Z206 65)⟩,⟨(R u117 Z1069 117),(R Z5035 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1888 53),(R (R Z5867 u60 60) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2635,Z6898,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z418 65),Z3775,Z7607,(R u65 Z418 65)⟩,⟨Z1219,Z5207,Z1219,Z1219⟩,⟨(R u102 Z2059 102),Z6190,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2806,Z7003,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z632 78),Z4252,Z7833,(R u78 Z632 78)⟩,⟨(R Z1446 u124 124),(R (R Z5416 u60 60) u124 124),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2222,Z6418,Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z7158,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,Z7305,(R u65 Z28 65)⟩,⟨Z930,(R (R Z4721 u60 60) u124 124),Z930,Z930⟩,⟨(R u65 Z1689 65),Z5741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2444,Z6719,Z2444,Z2444⟩⟩,⟨⟨(R u102 Z264 102),Z3585,Z7480,(R u102 Z264 102)⟩,⟨(R Z1123 u94 94),Z5060,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u102 Z1962 102),(R Z5989 u94 94),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2691 u60 60),Z6921,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u78 Z473 78),Z3823,(R Z7649 u94 94),(R u78 Z473 78)⟩,⟨(R u57 Z1251 57),Z5273,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2123 121),Z6246,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2844 117),(R Z7043 u94 94),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4350 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1501,(R Z5486 u91 91),Z1501,Z1501⟩,⟨Z2242,Z6482,Z2242,Z2242⟩,⟨Z2999,Z7190,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3422,Z7367,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R Z4924 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1762 u100 100),Z5781,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u48 Z2467 48),Z6790,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z329 u79 79),Z3635,Z7519,(R Z329 u79 79)⟩,⟨Z1157,Z5102,Z1157,Z1157⟩,⟨Z1984,Z6054,Z1984,Z1984⟩,⟨(R u53 Z2731 53),Z6942,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3877,Z7718,(R (R Z540 u79 79) u91 91)⟩,⟨Z1329,(R Z5314 u91 91),Z1329,Z1329⟩,⟨Z2163,Z6302,Z2163,Z2163⟩,⟨Z2901,Z7083,Z2901,Z2901⟩⟩,⟨⟨Z715,(R (R Z4458 u60 60) u124 124),Z715,Z715⟩,⟨Z1558,Z5547,Z1558,Z1558⟩,⟨Z2322,(R Z6536 u94 94),Z2322,Z2322⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7223,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3488,Z7428,(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),(R Z4978 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1816 u100 100),Z5831,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6829 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z3710,Z7579,(R u68 Z365 68)⟩,⟨Z1181,Z5163,Z1181,Z1181⟩,⟨Z2013,Z6126,Z2013,Z2013⟩,⟨(R u53 Z2754 53),Z6979,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4116 u79 79),(R Z7755 u94 94),(R u68 Z577 68)⟩,⟨Z1367,(R (R Z5370 u60 60) u124 124),Z1367,Z1367⟩,⟨Z2187,Z6358,Z2187,Z2187⟩,⟨(R u57 Z2928 57),Z7116,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u48 Z765 48),Z4592,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R (R Z1600 u79 79) u91 91),(R (R Z5585 u60 60) u124 124),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u48 Z2360 48),Z6574,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3237,(R Z7249 u94 94),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3325,Z7287,(R u1 Z13 1)⟩,⟨Z895,Z4696,Z895,Z895⟩,⟨Z1637,(R (R Z5651 u60 60) u124 124),Z1637,Z1637⟩,⟨Z2412,Z6666,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z213 65),Z3548,Z7458,(R u65 Z213 65)⟩,⟨Z1088,(R Z5045 u79 79),Z1088,Z1088⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5871,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2660,Z6904,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z427 65),Z3786,Z7619,(R u65 Z427 65)⟩,⟨Z1224,Z5222,Z1224,Z1224⟩,⟨(R (R Z2081 u100 100) u112 112),Z6202,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u53 Z2810 53),Z7007,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z644,Z4280,Z7843,Z644⟩,⟨Z1470,(R Z5430 u91 91),Z1470,Z1470⟩,⟨Z2226,Z6434,Z2226,Z2226⟩,⟨(R u57 Z2952 57),Z7168,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,Z7337,(R u65 Z32 65)⟩,⟨Z941,(R (R Z4726 u60 60) u124 124),Z941,Z941⟩,⟨(R u65 Z1703 65),Z5748,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6725,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩⟩,⟨⟨Z281,Z3593,(R Z7491 u94 94),Z281⟩,⟨(R Z1127 u94 94),Z5072,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u102 Z1966 102),Z6002,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2705,Z6927,Z2705,Z2705⟩⟩,⟨⟨(R u78 Z485 78),Z3837,(R Z7688 u94 94),(R u78 Z485 78)⟩,⟨(R u121 Z1279 121),(R (R Z5289 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,Z6258,Z2131,Z2131⟩,⟨(R u117 Z2848 117),Z7053,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z4360 u60 60) u91 91) u124 124),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1507,(R (R (R Z5500 u60 60) u91 91) u124 124),Z1507,Z1507⟩,⟨Z2272,Z6498,Z2272,Z2272⟩,⟨(R u57 Z3013 57),Z7194,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3428,Z7389,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R Z4938 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,Z5792,Z1787,Z1787⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6801,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨Z334,Z3642,(R Z7526 u94 94),Z334⟩,⟨Z1163,Z5114,Z1163,Z1163⟩,⟨Z1998,Z6070,Z1998,Z1998⟩,⟨(R u117 Z2737 117),Z6948,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z546,Z3882,Z7723,Z546⟩,⟨(R Z1336 u94 94),(R (R (R Z5324 u60 60) u91 91) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2173,Z6314,Z2173,Z2173⟩,⟨Z2908,Z7091,Z2908,Z2908⟩⟩,⟨⟨Z719,Z4464,Z719,Z719⟩,⟨Z1566,Z5558,Z1566,Z1566⟩,⟨Z2332,(R Z6542 u94 94),Z2332,Z2332⟩,⟨(R u64 Z3171 64),Z7229,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3495,(R Z7434 u94 94),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5009 u60 60) u79 79) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),(R (R Z5835 u60 60) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2582,(R Z6839 u94 94),Z2582,Z2582⟩⟩,⟨⟨(R u68 Z372 68),Z3722,(R Z7588 u94 94),(R u68 Z372 68)⟩,⟨Z1197,(R (R Z5184 u60 60) u124 124),Z1197,Z1197⟩,⟨Z2023,Z6138,Z2023,Z2023⟩,⟨(R u53 Z2760 53),Z6986,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4178 u60 60) u124 124),(R Z7763 u94 94),(R u68 Z586 68)⟩,⟨Z1397,(R (R Z5387 u60 60) u124 124),Z1397,Z1397⟩,⟨Z2196,Z6370,Z2196,Z2196⟩,⟨(R u121 Z2932 121),Z7122,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z796 78),(R (R Z4610 u60 60) u124 124),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6592,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R Z3259 u128 128),(R Z7254 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7296,(R u65 Z20 65)⟩,⟨Z908,Z4706,Z908,Z908⟩,⟨(R Z1653 u94 94),Z5715,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2417,Z6678,Z2417,Z2417⟩⟩,⟨⟨Z225,Z3574,Z7466,Z225⟩,⟨Z1098,(R Z5050 u79 79),Z1098,Z1098⟩,⟨(R u117 Z1914 117),Z5958,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2666,Z6908,Z2666,Z2666⟩⟩,⟨⟨Z436,Z3792,Z7625,Z436⟩,⟨Z1231,Z5234,Z1231,Z1231⟩,⟨(R u57 Z2095 57),Z6214,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2820 53),Z7027,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z680 78),Z4296,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1484,(R (R (R Z5461 u60 60) u91 91) u124 124),Z1484,Z1484⟩,⟨Z2234,(R Z6453 u94 94),Z2234,Z2234⟩,⟨(R u57 Z2956 57),(R Z7178 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3388,Z7350,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u91 91),(R Z4904 u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1734 u38 38),Z5755,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u48 Z2459 48),Z6746,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z301,Z3601,(R Z7502 u94 94),Z301⟩,⟨Z1135,Z5078,Z1135,Z1135⟩,⟨(R u102 Z1971 102),Z6018,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R (R Z2717 u100 100) u124 124),Z6933,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z500,Z3854,(R Z7694 u94 94),Z500⟩,⟨Z1300,(R (R Z5304 u60 60) u124 124),Z1300,Z1300⟩,⟨Z2147,Z6270,Z2147,Z2147⟩,⟨(R u64 Z2877 64),Z7066,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z707,Z4380,Z707,Z707⟩,⟨Z1515,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1515,Z1515⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6514,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨(R u121 Z3037 121),Z7199,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3463,Z7402,(R u4 Z145 4)⟩,⟨(R u68 Z999 68),(R (R Z4952 u79 79) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1791,(R (R Z5808 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u48 Z2476 48),Z6813,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u4 Z341 4),Z3649,Z7535,(R u4 Z341 4)⟩,⟨Z1169,Z5126,Z1169,Z1169⟩,⟨Z2004,Z6086,Z2004,Z2004⟩,⟨(R u117 Z2742 117),Z6962,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3886,(R Z7734 u94 94),(R u4 Z555 4)⟩,⟨(R Z1340 u94 94),Z5330,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2177,Z6326,Z2177,Z2177⟩,⟨(R u57 Z2916 57),Z7098,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z723,Z4540,Z723,Z723⟩,⟨Z1570,Z5575,Z1570,Z1570⟩,⟨Z2344,(R Z6550 u94 94),Z2344,Z2344⟩,⟨Z3183,(R Z7238 u94 94),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3503,Z7440,(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5018 u60 60) u79 79) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),Z5855,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2602,Z6854,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z379 68),Z3735,(R Z7593 u94 94),(R u68 Z379 68)⟩,⟨Z1205,(R (R Z5190 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2027,Z6154,Z2027,Z2027⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6990,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4192,Z7782,(R u68 Z592 68)⟩,⟨(R Z1420 u60 60),(R (R Z5405 u60 60) u124 124),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2212,Z6386,Z2212,Z2212⟩,⟨(R u121 Z2936 121),(R Z7128 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4628,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1615 64),(R (R Z5622 u60 60) u124 124),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u102 (R u78 Z2394 78) 102),Z6610,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨(R u64 Z3266 64),Z7261,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,Z7301,(R u65 Z24 65)⟩,⟨Z915,(R (R Z4711 u60 60) u124 124),Z915,Z915⟩,⟨(R Z1657 u128 128),Z5728,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2421,Z6702,Z2421,Z2421⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3579,Z7475,(R (R Z253 u14 14) u38 38)⟩,⟨Z1108,(R (R (R Z5054 u60 60) u79 79) u124 124),Z1108,Z1108⟩,⟨(R u102 Z1954 102),Z5974,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2672,Z6914,Z2672,Z2672⟩⟩,⟨⟨(R Z465 u14 14),Z3799,(R Z7643 u94 94),(R Z465 u14 14)⟩,⟨(R u57 Z1239 57),Z5262,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),Z6234,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2834 117),Z7038,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z687 78),Z4310,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1496 u94 94),(R (R (R Z5470 u60 60) u91 91) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2238,Z6466,Z2238,Z2238⟩,⟨(R u121 Z2980 121),Z7184,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3415,(R Z7359 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u91 91),(R (R (R Z4918 u60 60) u79 79) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u102 Z1743 102),Z5763,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u48 Z2463 48),Z6761,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z307,Z3618,(R Z7512 u94 94),Z307⟩,⟨Z1153,Z5087,Z1153,Z1153⟩,⟨(R u102 Z1975 102),Z6038,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u53 Z2724 53),Z6937,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z514,Z3873,Z7703,Z514⟩,⟨Z1313,Z5309,Z1313,Z1313⟩,⟨Z2154,Z6284,Z2154,Z2154⟩,⟨Z2892,Z7073,Z2892,Z2892⟩⟩,⟨⟨Z711,(R (R Z4410 u60 60) u124 124),Z711,Z711⟩,⟨(R Z1526 u14 14),Z5520,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2318,Z6528,Z2318,Z2318⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7206,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3469,Z7414,(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R (R Z4965 u79 79) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1808,(R (R Z5815 u60 60) u124 124),Z1808,Z1808⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6823,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),Z3686,(R Z7568 u94 94),(R u4 Z351 4)⟩,⟨Z1177,Z5149,Z1177,Z1177⟩,⟨Z2009,Z6110,Z2009,Z2009⟩,⟨(R u117 Z2748 117),(R Z6972 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4104 u79 79),(R Z7738 u94 94),(R u4 Z563 4)⟩,⟨Z1350,(R (R Z5349 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2183,Z6340,Z2183,Z2183⟩,⟨(R u57 Z2921 57),(R Z7108 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z729,Z4560,Z729,Z729⟩,⟨Z1581,(R (R Z5581 u60 60) u124 124),Z1581,Z1581⟩,⟨Z2348,(R Z6558 u94 94),Z2348,Z2348⟩,⟨(R (R Z3208 u94 94) u128 128),Z7244,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3531,(R Z7447 u94 94),(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),(R Z5030 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,(R (R Z5861 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2609,Z6890,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z392 1),Z3741,Z7599,(R u1 Z392 1)⟩,⟨Z1212,Z5195,Z1212,Z1212⟩,⟨(R u48 Z2035 48),Z6174,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u117 Z2786 117),(R Z6996 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z615,(R (R Z4242 u60 60) u124 124),Z7792,Z615⟩,⟨(R (R Z1442 u91 91) u124 124),(R (R Z5412 u60 60) u124 124),(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩,⟨Z2217,Z6406,Z2217,Z2217⟩,⟨(R u121 Z2940 121),(R Z7133 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4640 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1620,(R (R Z5640 u60 60) u124 124),Z1620,Z1620⟩,⟨(R u48 Z2404 48),Z6630,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7273,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,Z7283,(R u1 Z6 1)⟩,⟨Z885,(R (R Z4682 u60 60) u124 124),Z885,Z885⟩,⟨(R u64 Z1625 64),Z5648,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u48 Z2409 48),Z6654,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u65 Z207 65),Z3545,Z7455,(R u65 Z207 65)⟩,⟨Z1070,(R Z5042 u79 79),Z1070,Z1070⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5868,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2639,Z6899,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z421 65),Z3778,Z7613,(R u65 Z421 65)⟩,⟨Z1221,(R (R (R Z5219 u60 60) u91 91) u124 124),Z1221,Z1221⟩,⟨(R u102 Z2060 102),(R Z6193 u94 94),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u53 Z2807 53),Z7004,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4254 u91 91),Z7834,(R u78 Z633 78)⟩,⟨Z1447,Z5417,Z1447,Z1447⟩,⟨Z2223,Z6422,Z2223,Z2223⟩,⟨(R u121 Z2945 121),Z7159,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,Z7309,(R u65 Z29 65)⟩,⟨Z935,(R (R Z4722 u60 60) u124 124),Z935,Z935⟩,⟨(R u65 Z1692 65),(R (R Z5744 u60 60) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6720,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨(R u78 Z268 78),Z3586,Z7481,(R u78 Z268 78)⟩,⟨(R Z1124 u94 94),Z5065,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u102 Z1963 102),(R Z5990 u94 94),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2692 u60 60),(R Z6922 u94 94),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u78 Z478 78),Z3830,Z7654,(R u78 Z478 78)⟩,⟨(R u121 Z1268 121),(R (R Z5274 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z6250,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2845 117),Z7044,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4352 u91 91),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1502,(R Z5487 u91 91),Z1502,Z1502⟩,⟨(R u48 Z2243 48),Z6486,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u57 Z3010 57),Z7191,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3424,Z7368,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4934 u60 60) u79 79) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,(R (R Z5783 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6795,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨Z330,Z3637,(R Z7522 u94 94),Z330⟩,⟨Z1158,Z5105,Z1158,Z1158⟩,⟨Z1986,Z6058,Z1986,Z1986⟩,⟨(R u53 Z2732 53),Z6943,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3878,Z7719,(R Z543 u91 91)⟩,⟨Z1330,(R Z5316 u91 91),Z1330,Z1330⟩,⟨Z2164,Z6306,Z2164,Z2164⟩,⟨Z2904,(R Z7085 u94 94),Z2904,Z2904⟩⟩,⟨⟨Z716,(R (R Z4460 u60 60) u124 124),Z716,Z716⟩,⟨Z1559,(R (R Z5548 u60 60) u124 124),Z1559,Z1559⟩,⟨Z2323,(R Z6537 u94 94),Z2323,Z2323⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7224,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3489,Z7429,(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z4988 u60 60) u79 79) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1817,(R (R Z5832 u60 60) u124 124),Z1817,Z1817⟩,⟨Z2560,Z6834,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z366 68),Z3718,Z7582,(R u68 Z366 68)⟩,⟨Z1182,(R (R Z5169 u60 60) u124 124),Z1182,Z1182⟩,⟨Z2014,(R Z6129 u94 94),Z2014,Z2014⟩,⟨(R u53 Z2755 53),Z6980,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4118 u79 79),(R Z7757 u94 94),(R u68 Z580 68)⟩,⟨Z1394,Z5371,Z1394,Z1394⟩,⟨Z2188,(R Z6361 u94 94),Z2188,Z2188⟩,⟨(R u57 Z2929 57),(R Z7118 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u48 Z768 48),Z4600,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R Z1602 u79 79) u91 91),Z5586,(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u102 Z2379 102),Z6578,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3256,(R Z7250 u94 94),Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3331,Z7290,(R u1 Z15 1)⟩,⟨Z897,(R (R Z4698 u60 60) u124 124),Z897,Z897⟩,⟨Z1638,Z5652,Z1638,Z1638⟩,⟨Z2414,Z6668,Z2414,Z2414⟩⟩,⟨⟨(R u65 Z214 65),Z3550,Z7459,(R u65 Z214 65)⟩,⟨Z1090,(R Z5046 u79 79),Z1090,Z1090⟩,⟨(R u117 Z1909 117),(R (R Z5872 u60 60) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2661,Z6905,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z428 65),Z3787,Z7621,(R u65 Z428 65)⟩,⟨Z1226,Z5231,Z1226,Z1226⟩,⟨Z2083,Z6206,Z2083,Z2083⟩,⟨(R u53 Z2817 53),Z7022,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z645,Z4290,Z7844,Z645⟩,⟨Z1471,(R (R (R Z5440 u60 60) u91 91) u124 124),Z1471,Z1471⟩,⟨Z2228,Z6438,Z2228,Z2228⟩,⟨(R u57 Z2953 57),Z7173,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,Z7341,(R u65 Z33 65)⟩,⟨Z942,(R (R Z4728 u60 60) u124 124),Z942,Z942⟩,⟨Z1706,(R (R Z5750 u60 60) u124 124),Z1706,Z1706⟩,⟨(R u48 Z2455 48),Z6728,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨Z289,Z3594,Z7492,Z289⟩,⟨(R Z1128 u94 94),Z5074,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u102 Z1968 102),Z6006,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2713 u100 100) u124 124),Z6928,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨Z490,Z3839,(R Z7691 u94 94),Z490⟩,⟨(R u121 Z1280 121),Z5301,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6260,Z2136,Z2136⟩,⟨Z2859,Z7055,Z2859,Z2859⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4361 u91 91),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1509,(R (R (R Z5503 u60 60) u91 91) u124 124),Z1509,Z1509⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6502,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨(R u57 Z3014 57),Z7196,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3430,Z7395,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4949 u60 60) u79 79) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,(R (R Z5793 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u48 Z2472 48),Z6803,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3644,(R Z7527 u94 94),(R u4 Z335 4)⟩,⟨Z1164,Z5119,Z1164,Z1164⟩,⟨Z2001,Z6074,Z2001,Z2001⟩,⟨(R u117 Z2738 117),(R Z6949 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3883,Z7724,(R u4 Z548 4)⟩,⟨(R Z1337 u94 94),(R Z5326 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2174,Z6316,Z2174,Z2174⟩,⟨(R Z2909 u128 128),Z7092,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z720,Z4466,Z720,Z720⟩,⟨Z1567,(R (R Z5563 u60 60) u124 124),Z1567,Z1567⟩,⟨Z2334,(R Z6545 u94 94),Z2334,Z2334⟩,⟨(R u64 Z3172 64),Z7232,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3498,Z7435,(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R Z5011 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),(R (R Z5836 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2585,(R Z6843 u94 94),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z373 68),Z3724,(R Z7589 u94 94),(R u68 Z373 68)⟩,⟨Z1198,Z5186,Z1198,Z1198⟩,⟨Z2024,Z6142,Z2024,Z2024⟩,⟨(R u53 Z2762 53),Z6987,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4184,Z7776,(R u68 Z587 68)⟩,⟨Z1415,(R (R Z5394 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2198,Z6374,Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z7123,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z798 78),(R (R Z4612 u60 60) u124 124),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1608,Z5609,Z1608,Z1608⟩,⟨(R u78 Z2384 78),Z6594,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3260 u128 128),Z7258,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R Z7297 u94 94),(R u65 Z21 65)⟩,⟨Z911,Z4708,Z911,Z911⟩,⟨(R (R Z1654 u94 94) u128 128),Z5717,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2418,Z6682,Z2418,Z2418⟩⟩,⟨⟨Z228,Z3575,Z7469,Z228⟩,⟨Z1100,(R (R (R Z5051 u60 60) u79 79) u124 124),Z1100,Z1100⟩,⟨(R u117 Z1917 117),Z5962,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2667,Z6911,Z2667,Z2667⟩⟩,⟨⟨Z440,Z3793,(R Z7633 u94 94),Z440⟩,⟨Z1233,(R (R Z5244 u60 60) u124 124),Z1233,Z1233⟩,⟨(R u57 Z2099 57),Z6218,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2821 53),Z7028,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4302 u60 60) u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1485,(R Z5462 u91 91),Z1485,Z1485⟩,⟨Z2235,(R Z6454 u94 94),Z2235,Z2235⟩,⟨(R u121 Z2977 121),Z7179,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3390,Z7351,(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,(R Z4905 u79 79),Z966,Z966⟩,⟨(R Z1735 u38 38),Z5757,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6749,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨Z302,Z3602,Z7503,Z302⟩,⟨Z1137,Z5079,Z1137,Z1137⟩,⟨(R u102 Z1972 102),Z6022,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2718 u100 100) u124 124),Z6934,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨Z505,Z3861,(R Z7695 u94 94),Z505⟩,⟨Z1302,Z5306,Z1302,Z1302⟩,⟨Z2149,Z6274,Z2149,Z2149⟩,⟨Z2878,Z7068,Z2878,Z2878⟩⟩,⟨⟨Z708,Z4405,Z708,Z708⟩,⟨Z1518,(R Z5508 u91 91),Z1518,Z1518⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6518,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨(R u121 Z3039 121),Z7200,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3464,Z7411,(R u4 Z149 4)⟩,⟨(R u68 Z1002 68),(R (R Z4960 u79 79) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1802,(R (R Z5811 u60 60) u124 124),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6818,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z3651,Z7555,(R u4 Z345 4)⟩,⟨Z1172,Z5142,Z1172,Z1172⟩,⟨Z2005,Z6090,Z2005,Z2005⟩,⟨(R u117 Z2744 117),Z6966,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3910,(R Z7735 u94 94),(R u4 Z557 4)⟩,⟨Z1346,(R (R Z5337 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2178,Z6330,Z2178,Z2178⟩,⟨(R u57 Z2917 57),Z7103,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z724,(R (R Z4542 u60 60) u124 124),Z724,Z724⟩,⟨Z1571,Z5576,Z1571,Z1571⟩,⟨Z2345,(R Z6553 u94 94),Z2345,Z2345⟩,⟨(R Z3205 u128 128),Z7239,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3505,Z7441,(R u68 Z171 68)⟩,⟨(R u117 Z1056 117),(R Z5019 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),Z5856,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2605,Z6872,Z2605,Z2605⟩⟩,⟨⟨Z384,Z3737,(R Z7594 u94 94),Z384⟩,⟨Z1207,(R (R Z5191 u60 60) u124 124),Z1207,Z1207⟩,⟨Z2028,Z6158,Z2028,Z2028⟩,⟨(R u117 Z2783 117),(R Z6992 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z595,Z4212,Z7785,Z595⟩,⟨Z1431,Z5407,Z1431,Z1431⟩,⟨Z2214,Z6390,Z2214,Z2214⟩,⟨(R u121 Z2937 121),(R Z7129 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4632,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1617,Z5628,Z1617,Z1617⟩,⟨Z2401,Z6614,Z2401,Z2401⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7262,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,Z7302,(R u65 Z25 65)⟩,⟨Z916,(R (R Z4712 u60 60) u124 124),Z916,Z916⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5729 u60 60) u124 124),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2438,Z6716,Z2438,Z2438⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3581,Z7476,(R (R Z254 u14 14) u38 38)⟩,⟨Z1114,(R (R (R Z5055 u60 60) u79 79) u124 124),Z1114,Z1114⟩,⟨(R u102 Z1955 102),Z5978,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2678,Z6915,Z2678,Z2678⟩⟩,⟨⟨(R Z466 u14 14),Z3800,(R Z7646 u94 94),(R Z466 u14 14)⟩,⟨(R u57 Z1242 57),Z5263,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z6236,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2835 117),Z7039,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z689 78),Z4312,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1497 u94 94),(R Z5471 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2239,Z6470,Z2239,Z2239⟩,⟨(R u121 Z2981 121),Z7185,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3417,Z7364,(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R Z4919 u79 79),Z970,Z970⟩,⟨(R u102 Z1744 102),(R (R Z5765 u60 60) u124 124),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6787,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z317,Z3620,Z7513,Z317⟩,⟨Z1154,(R Z5089 u91 91),Z1154,Z1154⟩,⟨(R u102 Z1976 102),Z6042,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u53 Z2725 53),Z6938,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z515,Z3874,Z7707,Z515⟩,⟨Z1316,(R (R Z5310 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2156,Z6286,Z2156,Z2156⟩,⟨Z2895,Z7079,Z2895,Z2895⟩⟩,⟨⟨Z712,(R (R Z4412 u60 60) u124 124),Z712,Z712⟩,⟨Z1553,Z5536,Z1553,Z1553⟩,⟨Z2319,(R Z6533 u94 94),Z2319,Z2319⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7217 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3470,Z7418,(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),(R Z4975 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1813 u100 100),(R (R Z5825 u60 60) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6824,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z3689,Z7574,(R u4 Z352 4)⟩,⟨Z1178,(R (R Z5154 u60 60) u124 124),Z1178,Z1178⟩,⟨Z2010,Z6114,Z2010,Z2010⟩,⟨(R u117 Z2750 117),Z6973,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4108 u79 79),(R Z7743 u94 94),(R u4 Z564 4)⟩,⟨Z1358,Z5350,Z1358,Z1358⟩,⟨Z2184,Z6342,Z2184,Z2184⟩,⟨(R u57 Z2922 57),Z7112,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z730,(R (R Z4578 u60 60) u124 124),Z730,Z730⟩,⟨Z1583,Z5582,Z1583,Z1583⟩,⟨(R u48 Z2349 48),(R Z6561 u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3209 u94 94),Z7245,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3538,(R Z7448 u94 94),(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),(R Z5032 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1883 53),(R (R Z5863 u60 60) u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2611,(R Z6891 u94 94),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z398 1),Z3756,Z7600,(R u1 Z398 1)⟩,⟨Z1213,Z5204,Z1213,Z1213⟩,⟨(R u48 Z2038 48),Z6178,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6997 u94 94),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨Z619,(R (R Z4244 u60 60) u124 124),Z7799,Z619⟩,⟨(R (R Z1443 u91 91) u124 124),Z5413,(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩,⟨Z2219,(R Z6409 u94 94),Z2219,Z2219⟩,⟨(R u121 Z2941 121),(R Z7134 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4644,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1621 64),Z5641,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u48 Z2405 48),Z6634,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u64 Z3279 64),Z7274,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,Z7284,(R u1 Z9 1)⟩,⟨Z887,(R (R Z4684 u60 60) u124 124),Z887,Z887⟩,⟨(R u64 Z1626 64),Z5649,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u48 Z2410 48),Z6658,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u65 Z208 65),Z3546,Z7456,(R u65 Z208 65)⟩,⟨Z1076,(R Z5043 u79 79),Z1076,Z1076⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z5869 u60 60) u124 124),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2648,Z6901,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z422 65),Z3780,Z7616,(R u65 Z422 65)⟩,⟨Z1222,(R Z5220 u91 91),Z1222,Z1222⟩,⟨Z2066,(R Z6194 u94 94),Z2066,Z2066⟩,⟨(R u53 Z2808 53),Z7005,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z634 78),Z4272,Z7838,(R u78 Z634 78)⟩,⟨Z1450,(R (R (R Z5428 u60 60) u91 91) u124 124),Z1450,Z1450⟩,⟨Z2224,Z6426,Z2224,Z2224⟩,⟨Z2946,Z7161,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,Z7332,(R u65 Z30 65)⟩,⟨Z938,(R (R Z4723 u60 60) u124 124),Z938,Z938⟩,⟨(R u65 Z1698 65),Z5745,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6721 u94 94),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3589,Z7483,(R u102 (R u78 Z269 78) 102)⟩,⟨Z1125,(R (R Z5070 u60 60) u124 124),Z1125,Z1125⟩,⟨(R u102 Z1964 102),Z5994,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2693,Z6923,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z479 78),Z3833,Z7656,(R u78 Z479 78)⟩,⟨(R u121 Z1270 121),(R (R Z5282 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),(R Z6253 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2846 117),Z7048,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4356 u91 91),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1504,(R Z5494 u91 91),Z1504,Z1504⟩,⟨(R u48 Z2249 48),(R Z6493 u94 94),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 Z3011 57),(R Z7192 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3425,Z7383,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R Z4936 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1777,(R (R Z5786 u60 60) u124 124),Z1777,Z1777⟩,⟨(R u48 Z2469 48),(R Z6796 u94 94),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z332 u79 79),Z3639,(R Z7523 u94 94),(R Z332 u79 79)⟩,⟨Z1160,(R (R Z5112 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1990,(R Z6061 u94 94),Z1990,Z1990⟩,⟨(R u53 Z2735 53),Z6944,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3879,Z7720,(R (R Z544 u79 79) u91 91)⟩,⟨Z1334,(R Z5317 u91 91),Z1334,Z1334⟩,⟨Z2166,(R Z6309 u94 94),Z2166,Z2166⟩,⟨(R Z2906 u128 128),Z7086,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z717,Z4461,Z717,Z717⟩,⟨Z1564,Z5549,Z1564,Z1564⟩,⟨Z2325,(R Z6538 u94 94),Z2325,Z2325⟩,⟨Z3158,Z7227,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3491,Z7431,(R u68 Z161 68)⟩,⟨Z1018,(R Z4990 u79 79),Z1018,Z1018⟩,⟨(R u4 Z1822 4),Z5833,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,Z6835,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z367 68),Z3719,Z7584,(R u68 Z367 68)⟩,⟨Z1184,Z5170,Z1184,Z1184⟩,⟨Z2018,(R Z6130 u94 94),Z2018,Z2018⟩,⟨(R u53 Z2757 53),(R Z6982 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4127,(R Z7759 u94 94),(R u68 Z581 68)⟩,⟨Z1395,Z5376,Z1395,Z1395⟩,⟨Z2189,(R Z6362 u94 94),Z2189,Z2189⟩,⟨(R u121 Z2930 121),Z7119,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u48 Z778 48),Z4604,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R (R Z1604 u79 79) u91 91),Z5604,(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨(R u78 Z2381 78),Z6582,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3257,(R Z7252 u94 94),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3335,Z7293,(R u1 Z17 1)⟩,⟨Z899,(R (R Z4700 u60 60) u124 124),Z899,Z899⟩,⟨Z1640,Z5713,Z1640,Z1640⟩,⟨Z2415,Z6673,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z218 65),Z3566,Z7461,(R u65 Z218 65)⟩,⟨Z1091,(R (R (R Z5048 u60 60) u79 79) u124 124),Z1091,Z1091⟩,⟨(R u117 Z1911 117),(R Z5914 u94 94),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2663,Z6906,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z430 65),Z3789,Z7623,(R u65 Z430 65)⟩,⟨Z1228,(R (R Z5232 u60 60) u124 124),Z1228,Z1228⟩,⟨(R u57 Z2086 57),Z6210,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2818 53),Z7023,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z651 u79 79),Z4292,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1472,(R Z5441 u91 91),Z1472,Z1472⟩,⟨Z2232,Z6442,Z2232,Z2232⟩,⟨(R u57 Z2954 57),Z7176,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,(R Z7343 u94 94),(R u65 Z34 65)⟩,⟨Z944,Z4730,Z944,Z944⟩,⟨Z1712,(R (R Z5751 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u64 (R u48 Z2457 48) 64),(R Z6738 u94 94),(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨Z290,Z3595,Z7496,Z290⟩,⟨Z1129,Z5075,Z1129,Z1129⟩,⟨(R u102 Z1969 102),Z6010,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2715 u100 100),Z6929,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨Z493,Z3840,(R Z7692 u94 94),Z493⟩,⟨Z1288,Z5302,Z1288,Z1288⟩,⟨Z2140,Z6262,Z2140,Z2140⟩,⟨(R u64 Z2870 64),Z7057,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4364 u91 91),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1511,(R Z5504 u91 91),Z1511,Z1511⟩,⟨(R (R Z2290 u100 100) u112 112),Z6506,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨(R u57 Z3015 57),Z7197,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3441,Z7400,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R Z4950 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,Z5802,Z1789,Z1789⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6807,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3645,(R Z7528 u94 94),(R u4 Z339 4)⟩,⟨Z1165,(R (R Z5124 u60 60) u124 124),Z1165,Z1165⟩,⟨Z2002,Z6078,Z2002,Z2002⟩,⟨(R u117 Z2740 117),Z6950,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3884,Z7728,(R u4 Z551 4)⟩,⟨Z1338,Z5327,Z1338,Z1338⟩,⟨Z2175,Z6318,Z2175,Z2175⟩,⟨(R Z2910 u128 128),Z7096,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z721,Z4468,Z721,Z721⟩,⟨Z1568,Z5564,Z1568,Z1568⟩,⟨Z2336,(R Z6546 u94 94),Z2336,Z2336⟩,⟨(R u64 Z3173 64),Z7235,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3500,Z7438,(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R Z5013 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),Z5837,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2599,(R Z6845 u94 94),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z377 68),Z3726,(R Z7590 u94 94),(R u68 Z377 68)⟩,⟨Z1202,(R (R Z5187 u60 60) u124 124),Z1202,Z1202⟩,⟨Z2025,Z6146,Z2025,Z2025⟩,⟨(R u117 Z2780 117),Z6988,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4186,Z7777,(R u68 Z589 68)⟩,⟨(R Z1418 u60 60),Z5396,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2207,Z6378,Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z7124,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u112 112),Z4616,(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1611,(R (R Z5614 u60 60) u124 124),Z1611,Z1611⟩,⟨(R u102 (R u78 Z2392 78) 102),Z6602,(R u102 (R u78 Z2392 78) 102),(R u102 (R u78 Z2392 78) 102)⟩,⟨(R Z3261 u128 128),Z7259,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,Z7298,(R u65 Z22 65)⟩,⟨Z913,(R (R Z4709 u60 60) u124 124),Z913,Z913⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5722 u60 60) u124 124),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2419,Z6690,Z2419,Z2419⟩⟩,⟨⟨(R Z249 u14 14),Z3577,Z7472,(R Z249 u14 14)⟩,⟨Z1101,(R Z5052 u79 79),Z1101,Z1101⟩,⟨(R u102 Z1951 102),Z5966,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2669,Z6912,Z2669,Z2669⟩⟩,⟨⟨(R Z461 u14 14),Z3794,Z7639,(R Z461 u14 14)⟩,⟨Z1234,Z5245,Z1234,Z1234⟩,⟨(R u57 Z2102 57),Z6222,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2822 53),Z7031,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4304 u60 60) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1487,(R Z5467 u91 91),Z1487,Z1487⟩,⟨Z2236,Z6458,Z2236,Z2236⟩,⟨(R u121 Z2978 121),Z7182,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3412,(R Z7353 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u91 91),(R Z4907 u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1736,(R (R Z5758 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u48 Z2461 48),Z6750,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z303,Z3603,Z7507,Z303⟩,⟨Z1146,(R (R Z5085 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u102 Z1973 102),Z6030,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2721 53),Z6935,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z506,Z3866,Z7699,Z506⟩,⟨Z1305,(R (R Z5307 u60 60) u124 124),Z1305,Z1305⟩,⟨Z2151,Z6278,Z2151,Z2151⟩,⟨(R u64 Z2879 64),Z7071,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z709,Z4407,Z709,Z709⟩,⟨(R Z1521 u14 14),(R (R Z5518 u60 60) u124 124),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2295,Z6522,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7204,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3465,Z7412,(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z4963 u60 60) u79 79) u91 91) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1803,Z5812,Z1803,Z1803⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6819 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z3683,Z7557,(R u4 Z346 4)⟩,⟨Z1175,Z5143,Z1175,Z1175⟩,⟨Z2007,Z6094,Z2007,Z2007⟩,⟨(R u117 Z2745 117),Z6967,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4060 u79 79),(R Z7736 u94 94),(R u4 Z560 4)⟩,⟨Z1347,Z5338,Z1347,Z1347⟩,⟨Z2180,Z6334,Z2180,Z2180⟩,⟨(R u57 Z2918 57),Z7105,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z725,(R (R Z4544 u60 60) u124 124),Z725,Z725⟩,⟨Z1572,Z5577,Z1572,Z1572⟩,⟨Z2346,(R Z6554 u94 94),Z2346,Z2346⟩,⟨(R (R Z3206 u94 94) u128 128),Z7242,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3506,Z7442,(R (R u68 Z174 68) u100 100)⟩,⟨(R u117 Z1058 117),(R Z5021 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),(R (R Z5857 u60 60) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2607,Z6884,Z2607,Z2607⟩⟩,⟨⟨Z387,Z3738,(R Z7595 u94 94),Z387⟩,⟨Z1208,Z5192,Z1208,Z1208⟩,⟨Z2029,Z6162,Z2029,Z2029⟩,⟨(R u117 Z2784 117),(R Z6993 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z599,Z4224,Z7787,Z599⟩,⟨Z1432,(R (R Z5409 u60 60) u124 124),Z1432,Z1432⟩,⟨Z2215,Z6394,Z2215,Z2215⟩,⟨(R u121 Z2938 121),(R Z7131 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4636,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1618,(R (R Z5629 u60 60) u124 124),Z1618,Z1618⟩,⟨(R u48 Z2402 48),Z6618,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7263,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,Z7303,(R u65 Z26 65)⟩,⟨Z917,Z4716,Z917,Z917⟩,⟨(R u1 Z1663 1),Z5731,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,Z6717,Z2439,Z2439⟩⟩,⟨⟨(R u78 Z262 78),Z3582,Z7477,(R u78 Z262 78)⟩,⟨Z1115,(R Z5056 u79 79),Z1115,Z1115⟩,⟨(R u102 Z1959 102),Z5982,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2689,Z6917,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z467 78),Z3806,(R Z7647 u94 94),(R u78 Z467 78)⟩,⟨(R u57 Z1248 57),Z5264,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z6238,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2836 117),Z7040,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4328 u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1498 u94 94),(R (R (R Z5478 u60 60) u91 91) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2240,Z6474,Z2240,Z2240⟩,⟨(R u121 Z2982 121),Z7186,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3418,Z7365,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R Z4920 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1746,(R (R Z5776 u60 60) u124 124),Z1746,Z1746⟩,⟨(R u48 Z2465 48),Z6788,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z323,Z3632,Z7516,Z323⟩,⟨Z1155,(R (R (R Z5099 u60 60) u91 91) u124 124),Z1155,Z1155⟩,⟨Z1977,Z6046,Z1977,Z1977⟩,⟨(R u53 Z2728 53),Z6940,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z517,Z3875,Z7708,Z517⟩,⟨Z1317,(R (R Z5311 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2157,Z6294,Z2157,Z2157⟩,⟨Z2897,Z7080,Z2897,Z2897⟩⟩,⟨⟨Z713,Z4420,Z713,Z713⟩,⟨Z1554,Z5538,Z1554,Z1554⟩,⟨Z2320,(R Z6534 u94 94),Z2320,Z2320⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7218,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3471,Z7420,(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z4976 u60 60) u79 79) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1814 u100 100),(R (R Z5829 u60 60) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6826,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z3691,Z7576,(R u4 Z353 4)⟩,⟨Z1179,Z5155,Z1179,Z1179⟩,⟨Z2011,Z6118,Z2011,Z2011⟩,⟨(R u117 Z2751 117),Z6976,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4110 u60 60) u79 79) u124 124),(R Z7744 u94 94),(R u4 Z566 4)⟩,⟨Z1363,Z5351,Z1363,Z1363⟩,⟨Z2185,Z6350,Z2185,Z2185⟩,⟨(R u57 Z2926 57),Z7113,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z731,(R (R Z4580 u60 60) u124 124),Z731,Z731⟩,⟨Z1588,Z5583,Z1588,Z1588⟩,⟨(R u48 Z2351 48),(R Z6562 u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3211,Z7246,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3539,(R Z7449 u94 94),(R u1 Z186 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z5033 u60 60) u79 79) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),Z5864,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2623,Z6892,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z404 1),Z3760,Z7601,(R u1 Z404 1)⟩,⟨Z1216,(R (R Z5205 u60 60) u124 124),Z1216,Z1216⟩,⟨(R u48 Z2039 48),Z6182,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u117 Z2788 117),(R Z6998 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z620 u14 14),Z4248,Z7823,(R Z620 u14 14)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5414,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2220,(R Z6410 u94 94),Z2220,Z2220⟩,⟨(R u121 Z2942 121),(R Z7135 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z859,Z4674,Z859,Z859⟩,⟨(R u64 Z1622 64),(R (R Z5644 u60 60) u124 124),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u48 Z2406 48),Z6638,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u64 (R u48 Z3280 48) 64),Z7278,(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3323,Z7285,(R u1 Z12 1)⟩,⟨Z888,Z4688,Z888,Z888⟩,⟨Z1627,(R (R Z5650 u60 60) u124 124),Z1627,Z1627⟩,⟨(R u48 Z2411 48),Z6662,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u65 Z212 65),Z3547,Z7457,(R u65 Z212 65)⟩,⟨Z1087,(R (R (R Z5044 u60 60) u79 79) u124 124),Z1087,Z1087⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z5870 u60 60) u124 124),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2649,Z6902,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z424 65),Z3782,Z7618,(R u65 Z424 65)⟩,⟨Z1223,(R Z5221 u91 91),Z1223,Z1223⟩,⟨(R u102 Z2072 102),Z6198,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u53 Z2809 53),Z7006,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z635 78),Z4276,Z7840,(R u78 Z635 78)⟩,⟨Z1469,(R Z5429 u91 91),Z1469,Z1469⟩,⟨Z2225,Z6430,Z2225,Z2225⟩,⟨(R u57 Z2951 57),Z7163,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3376,Z7334,(R u65 Z31 65)⟩,⟨Z940,(R (R Z4724 u60 60) u124 124),Z940,Z940⟩,⟨(R u65 Z1700 65),(R (R Z5747 u60 60) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6722,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3591,Z7486,(R u102 (R u78 Z274 78) 102)⟩,⟨(R Z1126 u94 94),Z5071,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u102 Z1965 102),Z5998,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2699,Z6926,Z2699,Z2699⟩⟩,⟨⟨Z482,Z3835,Z7674,Z482⟩,⟨(R u121 Z1271 121),Z5288,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),(R Z6254 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2847 117),Z7051,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R (R Z4358 u60 60) u91 91) u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1505,(R (R (R Z5496 u60 60) u91 91) u124 124),Z1505,Z1505⟩,⟨(R Z2266 u60 60),(R Z6494 u94 94),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3012 57),Z7193,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3427,Z7386,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4937 u79 79) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,(R (R Z5787 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6797,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R Z333 u79 79),Z3641,(R Z7525 u94 94),(R Z333 u79 79)⟩,⟨Z1161,Z5113,Z1161,Z1161⟩,⟨Z1995,(R Z6062 u94 94),Z1995,Z1995⟩,⟨(R u53 Z2736 53),Z6947,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3881,Z7721,(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1335 u94 94),(R Z5322 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2171,(R Z6310 u94 94),Z2171,Z2171⟩,⟨(R Z2907 u128 128),Z7089,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z718,Z4463,Z718,Z718⟩,⟨Z1565,(R (R Z5556 u60 60) u124 124),Z1565,Z1565⟩,⟨Z2330,(R Z6541 u94 94),Z2330,Z2330⟩,⟨(R u64 Z3170 64),(R Z7228 u94 94),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3493,Z7432,(R u68 Z162 68)⟩,⟨Z1023,(R Z5004 u79 79),Z1023,Z1023⟩,⟨(R u4 Z1825 4),Z5834,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2581,Z6837,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z371 68),Z3721,Z7586,(R u68 Z371 68)⟩,⟨Z1186,(R (R Z5180 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2021,Z6134,Z2021,Z2021⟩,⟨(R u53 Z2758 53),Z6983,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4156,(R Z7760 u94 94),(R u68 Z583 68)⟩,⟨Z1396,(R (R Z5379 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2194,Z6366,Z2194,Z2194⟩,⟨(R u121 Z2931 121),Z7120,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z779 u14 14),Z4608,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5605 u60 60) u124 124),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u102 Z2382 102),Z6590,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3258 u128 128),(R Z7253 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,Z7295,(R u1 Z18 1)⟩,⟨Z901,Z4704,Z901,Z901⟩,⟨Z1649,(R (R Z5714 u60 60) u124 124),Z1649,Z1649⟩,⟨Z2416,Z6674,Z2416,Z2416⟩⟩,⟨⟨(R u65 Z219 65),Z3568,Z7465,(R u65 Z219 65)⟩,⟨Z1093,(R Z5049 u79 79),Z1093,Z1093⟩,⟨(R u117 Z1913 117),Z5954,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2665,(R Z6907 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),Z3791,Z7624,(R u65 Z431 65)⟩,⟨Z1229,Z5233,Z1229,Z1229⟩,⟨(R u57 Z2089 57),Z6213,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2819 53),Z7025,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z679 78),Z4294,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1473,(R Z5455 u91 91),Z1473,Z1473⟩,⟨Z2233,Z6450,Z2233,Z2233⟩,⟨(R u57 Z2955 57),Z7177,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3385,Z7348,(R u4 (R u1 Z36 1) 4)⟩,⟨Z950,Z4732,Z950,Z950⟩,⟨Z1726,Z5753,Z1726,Z1726⟩,⟨(R u48 Z2458 48),Z6740,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z295,Z3596,Z7501,Z295⟩,⟨Z1134,Z5077,Z1134,Z1134⟩,⟨(R u102 Z1970 102),Z6014,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2716 u100 100) u124 124),Z6930,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨Z499,Z3841,(R Z7693 u94 94),Z499⟩,⟨Z1299,Z5303,Z1299,Z1299⟩,⟨Z2145,Z6266,Z2145,Z2145⟩,⟨(R u64 Z2876 64),(R Z7058 u94 94),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z706,(R Z4368 u91 91),Z706,Z706⟩,⟨Z1513,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1513,Z1513⟩,⟨(R (R Z2292 u100 100) u124 124),Z6510,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u121 Z3036 121),Z7198,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3462,(R Z7401 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R Z4951 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1790,(R (R Z5804 u60 60) u124 124),Z1790,Z1790⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6809,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u4 Z340 4),Z3647,Z7534,(R u4 Z340 4)⟩,⟨Z1167,Z5125,Z1167,Z1167⟩,⟨Z2003,Z6082,Z2003,Z2003⟩,⟨(R u117 Z2741 117),(R Z6961 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3885,Z7730,(R u4 Z554 4)⟩,⟨(R Z1339 u94 94),Z5329,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2176,Z6322,Z2176,Z2176⟩,⟨(R Z2911 u128 128),(R Z7097 u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z722,Z4538,Z722,Z722⟩,⟨Z1569,(R (R Z5574 u60 60) u124 124),Z1569,Z1569⟩,⟨Z2342,(R Z6549 u94 94),Z2342,Z2342⟩,⟨(R u64 Z3174 64),Z7236,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3501,Z7439,(R u68 Z168 68)⟩,⟨(R u53 Z1039 53),(R Z5015 u79 79),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1833 4),(R (R Z5854 u60 60) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2601,(R Z6846 u94 94),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z378 68),Z3733,(R Z7592 u94 94),(R u68 Z378 68)⟩,⟨Z1203,Z5188,Z1203,Z1203⟩,⟨Z2026,Z6150,Z2026,Z2026⟩,⟨(R u117 Z2781 117),Z6989,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4188,Z7780,(R u68 Z590 68)⟩,⟨(R Z1419 u60 60),Z5403,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2210,Z6382,Z2210,Z2210⟩,⟨(R u121 Z2935 121),Z7126,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4626,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1612,Z5615,Z1612,Z1612⟩,⟨(R u78 Z2393 78),Z6606,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3263,Z7260,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z7299,(R u65 Z23 65)⟩,⟨Z914,(R (R Z4710 u60 60) u124 124),Z914,Z914⟩,⟨(R (R Z1656 u94 94) u128 128),Z5724,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2420,Z6694,Z2420,Z2420⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3578,Z7474,(R (R Z250 u14 14) u38 38)⟩,⟨Z1103,(R Z5053 u79 79),Z1103,Z1103⟩,⟨(R u102 Z1952 102),Z5970,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2670,Z6913,Z2670,Z2670⟩⟩,⟨⟨(R Z462 u14 14),Z3797,Z7641,(R Z462 u14 14)⟩,⟨Z1235,Z5246,Z1235,Z1235⟩,⟨(R u121 Z2112 121),Z6226,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2833 117),Z7034,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z685 78),Z4308,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1495 u94 94),(R Z5468 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2237,Z6462,Z2237,Z2237⟩,⟨(R u121 Z2979 121),Z7183,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3413,(R Z7354 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u91 91),(R Z4917 u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1738 u38 38),Z5759,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6759,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨Z304,Z3613,Z7509,Z304⟩,⟨Z1151,Z5086,Z1151,Z1151⟩,⟨(R u102 Z1974 102),Z6034,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u53 Z2722 53),(R Z6936 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z512,Z3868,Z7701,Z512⟩,⟨Z1310,Z5308,Z1310,Z1310⟩,⟨Z2152,Z6282,Z2152,Z2152⟩,⟨Z2891,(R Z7072 u94 94),Z2891,Z2891⟩⟩,⟨⟨Z710,Z4408,Z710,Z710⟩,⟨(R Z1523 u14 14),Z5519,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2316,Z6526,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7205 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3467,(R Z7413 u94 94),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R (R Z4964 u79 79) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1805,(R (R Z5814 u60 60) u124 124),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6820,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z3684,Z7567,(R u4 Z347 4)⟩,⟨Z1176,(R (R Z5145 u60 60) u124 124),Z1176,Z1176⟩,⟨Z2008,Z6102,Z2008,Z2008⟩,⟨(R u117 Z2747 117),Z6971,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4080 u79 79),(R Z7737 u94 94),(R u4 Z561 4)⟩,⟨Z1349,Z5339,Z1349,Z1349⟩,⟨Z2182,Z6338,Z2182,Z2182⟩,⟨(R u57 Z2920 57),Z7107,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z728,Z4548,Z728,Z728⟩,⟨Z1573,(R (R Z5578 u60 60) u124 124),Z1573,Z1573⟩,⟨Z2347,(R Z6557 u94 94),Z2347,Z2347⟩,⟨(R (R Z3207 u94 94) u128 128),Z7243,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z175,Z3530,(R Z7444 u94 94),Z175⟩,⟨(R u117 Z1059 117),(R (R (R Z5026 u60 60) u79 79) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),(R (R Z5860 u60 60) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2608,Z6886,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z389 1),Z3739,Z7598,(R u1 Z389 1)⟩,⟨Z1210,(R Z5193 u91 91),Z1210,Z1210⟩,⟨Z2030,Z6170,Z2030,Z2030⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z6994 u94 94),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z614,Z4240,Z7788,Z614⟩,⟨(R Z1441 u91 91),Z5411,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2216,Z6402,Z2216,Z2216⟩,⟨(R u121 Z2939 121),(R Z7132 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4638 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1619 64),Z5630,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u48 Z2403 48),Z6622,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u64 (R u48 Z3274 48) 64),Z7267,(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,Z7304,(R u65 Z27 65)⟩,⟨Z928,Z4720,Z928,Z928⟩,⟨(R u1 Z1674 1),(R (R Z5740 u60 60) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2441,Z6718,Z2441,Z2441⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3583,Z7479,(R u102 (R u78 Z263 78) 102)⟩,⟨Z1121,Z5057,Z1121,Z1121⟩,⟨(R u102 Z1961 102),Z5986,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2690 u60 60),Z6920,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u78 Z472 78),Z3809,(R Z7648 u94 94),(R u78 Z472 78)⟩,⟨(R u57 Z1250 57),(R (R Z5265 u60 60) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2121 121),Z6242,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2843 117),Z7042,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4346 u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1499,(R (R (R Z5485 u60 60) u91 91) u124 124),Z1499,Z1499⟩,⟨Z2241,Z6478,Z2241,Z2241⟩,⟨(R Z2998 u124 124),Z7189,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3420,Z7366,Z88⟩,⟨(R u4 Z976 4),(R Z4921 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1755 102),(R (R Z5780 u60 60) u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6789,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R Z328 u79 79),Z3633,Z7518,(R Z328 u79 79)⟩,⟨Z1156,(R Z5100 u91 91),Z1156,Z1156⟩,⟨Z1982,Z6050,Z1982,Z1982⟩,⟨(R u53 Z2729 53),Z6941,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z523,Z3876,Z7714,Z523⟩,⟨Z1328,Z5312,Z1328,Z1328⟩,⟨Z2159,Z6298,Z2159,Z2159⟩,⟨Z2898,Z7082,Z2898,Z2898⟩⟩,⟨⟨Z714,Z4456,Z714,Z714⟩,⟨Z1556,(R (R Z5539 u60 60) u124 124),Z1556,Z1556⟩,⟨Z2321,(R Z6535 u94 94),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7221,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3472,Z7421,(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),(R Z4977 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1815 u100 100),Z5830,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6827,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3708,(R Z7578 u94 94),(R u68 Z361 68)⟩,⟨Z1180,(R (R Z5162 u60 60) u124 124),Z1180,Z1180⟩,⟨Z2012,Z6122,Z2012,Z2012⟩,⟨(R u117 Z2752 117),Z6978,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4112 u60 60) u79 79) u124 124),(R Z7754 u94 94),(R u68 Z574 68)⟩,⟨Z1364,Z5368,Z1364,Z1364⟩,⟨Z2186,Z6354,Z2186,Z2186⟩,⟨(R u57 Z2927 57),Z7114,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z758,Z4584,Z758,Z758⟩,⟨Z1594,(R (R Z5584 u60 60) u124 124),Z1594,Z1594⟩,⟨Z2354,Z6570,Z2354,Z2354⟩,⟨(R u64 Z3221 64),(R Z7248 u94 94),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3540,(R Z7450 u94 94),(R u65 Z202 65)⟩,⟨(R u117 Z1067 117),(R Z5034 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1887 53),(R (R Z5866 u60 60) u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2634,Z6897,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z415 65),Z3763,Z7603,(R u65 Z415 65)⟩,⟨Z1217,Z5206,Z1217,Z1217⟩,⟨(R Z2053 u38 38),Z6186,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z6999 u94 94),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4250,Z7827,(R u78 Z631 78)⟩,⟨(R (R Z1445 u91 91) u124 124),(R (R Z5415 u60 60) u124 124),(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩,⟨Z2221,Z6414,Z2221,Z2221⟩,⟨(R u121 Z2943 121),Z7143,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z864,Z4676,Z864,Z864⟩,⟨Z1623,Z5646,Z1623,Z1623⟩,⟨(R u48 Z2407 48),Z6642,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u64 (R u48 Z3284 48) 64),Z7279,(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35429 ok35429)
