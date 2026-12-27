import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s35751 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162383) (lf 8560136008302017871892) (lf 155653)) (node (lf 11208532131) (lf 1144016568389681157) (lf 11208532131) (lf 11208532131)) (node (lf 12617973936) (lf 9150593962542034059310) (lf 12617973936) (lf 12617973936)) (node (lf 107598678076773038304280644) (lf 124803965501452) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1006739467) (lf 3375437) (lf 108862389141536) (lf 1006739467)) (node (lf 11611234443) (lf 16912523388) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 8043708259921224646714) (lf 1663051) (lf 1663051)) (node (lf 1007725) (lf 1130506871300915232) (lf 1007725) (lf 1007725))) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914660876304) (lf 6862999530218191224862) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595533) (lf 9298276018015710412876) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040714415) (lf 16846094424) (lf 16040714415) (lf 16040714415))) (node (node (lf 981886983952621714) (lf 918829990555516974) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 135252279607446) (lf 8486421102795223040044) (lf 135252279607446) (lf 135252279607446)) (node (lf 1117012018962432152) (lf 139654889193596) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114800375) (lf 7969687072256372719630) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1204363) (lf 3408159) (lf 7969714098252183502870) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1080976069681348684) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 112162266251316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 1022431474152505358) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 774698310208405636) (lf 3277145) (lf 118758262374436) (lf 774698310208405636)) (node (lf 90673421238057828838834188) (lf 1008926172224684122) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 9150566947541339553850) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 1044959919126413348) (lf 1958059) (lf 1958059))) (node (node (lf 10256524826167014998022) (lf 810734803405406238) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959840803) (lf 113260301500446) (lf 3959840803) (lf 3959840803)) (node (lf 8855446076609906933904) (lf 8412697195586731589710) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367650955440) (lf 7674512144379207122956) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 4093911053) (lf 1116988373152940039) (lf 4093911053) (lf 4093911053)) (node (lf 16711622825) (lf 9298140892434703007788) (lf 16711622825) (lf 16711622825)) (node (lf 794701) (lf 9298276023513268551766) (lf 794701) (lf 794701)) (node (lf 136905775325369) (lf 7674638246268285353998) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 122887) (lf 3359023) (lf 8560009910810986151962) (lf 122887)) (node (lf 127005338427555) (lf 1080977167783411717) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486189767) (lf 8855401024664405458996) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 16845537300) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842263877932630150) (lf 3457381) (lf 118759067680816) (lf 7600842263877932630150)) (node (lf 8707709976289488486564) (lf 1080989263820882020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027648652) (lf 9298086866831360507980) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8389500973) (lf 15235153968) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972893717) (lf 783720902088310828) (lf 5972893717) (lf 5972893717)) (node (lf 33538661720085) (lf 8855446048566051340318) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713690646) (lf 126458199326806) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056439) (lf 7231862344203410636812) (lf 2056439) (lf 2056439))) (node (node (lf 34636696870927) (lf 981883683739484212) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548349) (lf 102266258800686) (lf 1548349) (lf 1548349)) (node (lf 17114554575) (lf 8855464099248444571744) (lf 17114554575) (lf 17114554575)) (node (lf 2072827) (lf 107761669537806) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1106053) (lf 3522875) (lf 972862187813453850) (lf 1106053)) (node (lf 11879653543) (lf 15033171975) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 9150666023434607001652) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915945) (lf 1022408385213284378) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11879456911) (lf 3457393) (lf 13288128574) (lf 11879456911)) (node (lf 97318524477583) (lf 1144046255808168048) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714439) (lf 8855419052257054507084) (lf 16040714439) (lf 16040714439)) (node (lf 7584210991) (lf 124809065988158) (lf 7584210991) (lf 7584210991))) (node (node (lf 3959676955) (lf 1026915281966759980) (lf 3959676955) (lf 3959676955)) (node (lf 9002857885867424759972) (lf 8412526040109193527340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 138553498501216) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566517) (lf 5682263785514463297550) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546511) (lf 918836587491065914) (lf 10671546511) (lf 10671546511)) (node (lf 12685058221) (lf 123156980039726) (lf 12685058221) (lf 12685058221)) (node (lf 6510223393) (lf 9298240003512342544486) (lf 6510223393) (lf 6510223393)) (node (lf 14093884496544902529086) (lf 8559982885914686996500) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 548875) (lf 3326223) (lf 972858889278570516) (lf 548875)) (node (lf 1351717) (lf 13690830853) (lf 1351717) (lf 1351717)) (node (lf 103366442483872) (lf 9372026949020989390894) (lf 103366442483872) (lf 103366442483872)) (node (lf 130307766132933) (lf 1044959917515800588) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476770955) (lf 3490127) (lf 127554087092256) (lf 11476770955)) (node (lf 12550758563) (lf 17046741118) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 123157785346106) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 1022435873407041568) (lf 909355) (lf 909355))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 11879702673) (lf 9371756724247253647390) (lf 11879702673) (lf 11879702673)) (node (lf 132505178595473) (lf 119860592590926) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992432) (lf 6493893502061884063756) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214813709) (lf 11678048302) (lf 2214813709) (lf 2214813709)) (node (lf 1405154423310975000) (lf 117659287601196) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6107586587) (lf 8855419057754612645974) (lf 6107586587) (lf 6107586587)) (node (lf 17114783975) (lf 720654009865863182) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597587) (lf 3178789) (lf 96767089967126) (lf 1597587)) (node (lf 8412526040113757855876) (lf 1144026463994478597) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840344261) (lf 8043708256622689763380) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 1022399588717477908) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1171471) (lf 3440987) (lf 103365233573926) (lf 1171471)) (node (lf 95119232770189) (lf 1117012563415990362) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 9150593969139103825978) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 1022418281623388198) (lf 2056363) (lf 2056363))) (node (node (lf 14429659287) (lf 10603446277) (lf 14429659287) (lf 14429659287)) (node (lf 12148170915) (lf 119857371365406) (lf 12148170915) (lf 12148170915)) (node (lf 12470404365078690807826) (lf 9298140911126400680014) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 974947) (lf 82472767504396) (lf 974947) (lf 974947))) (node (node (lf 172045) (lf 1144009971319816197) (lf 172045) (lf 172045)) (node (lf 94905178124558541550665770) (lf 9371981911925203976236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101288655) (lf 8486529214475047567450) (lf 15101288655) (lf 15101288655)) (node (lf 136904835801273) (lf 101164599672846) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1171591) (lf 3375413) (lf 8560036932408750424090) (lf 1171591)) (node (lf 1384489) (lf 1117005966346223694) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 9371927873127721943092) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227529) (lf 1130491477466808342) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1140973581) (lf 3424615) (lf 114361557975096) (lf 1140973581)) (node (lf 8707709976289488437388) (lf 1144039658134208517) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551566) (lf 123158993305676) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175177933) (lf 1022435875017654328) (lf 16175177933) (lf 16175177933))) (node (node (lf 10268893333) (lf 810742499986800684) (lf 10268893333) (lf 10268893333)) (node (lf 101716973740181) (lf 9150611968144450551838) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384967) (lf 139652339056726) (lf 14564384967) (lf 14564384967)) (node (lf 2056419) (lf 96766418878476) (lf 2056419) (lf 2056419))) (node (node (lf 10551816850933027127310) (lf 1026919680147488820) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4094124077) (lf 112161863598126) (lf 4094124077) (lf 4094124077)) (node (lf 14430101663) (lf 9298194964217533874272) (lf 14430101663) (lf 14430101663)) (node (lf 2072701) (lf 127552879132686) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646727) (lf 3547567) (lf 114359544709146) (lf 1646727)) (node (lf 12416524453) (lf 15301927012) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 9372062981116543303732) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 1130506870898262042) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940557) (lf 3473779) (lf 15570108478) (lf 14026940557)) (node (lf 792729753094504590) (lf 1135043454599921784) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1712209) (lf 9298167931624653324364) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 16845930564) (lf 8523735119) (lf 8523735119))) (node (node (lf 50031738740763) (lf 1116987274514333740) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424645268) (lf 7527109346167288709164) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584074776) (lf 136354743648356) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712114357) (lf 7969660050658608447502) (lf 16712114357) (lf 16712114357))) (node (node (lf 53328528793625) (lf 12483338298) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135011022429913260) (lf 138550143057966) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101272225) (lf 9372081023002843512934) (lf 15101272225) (lf 15101272225)) (node (lf 3195139) (lf 7674566191972782178324) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 7969930269934786052116) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 981896874993221637) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 7600896326860307644468) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1022399588314824718) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624270987) (lf 3342673) (lf 101166076067876) (lf 13624270987)) (node (lf 26941055131685) (lf 981902375571374166) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 136351925076026) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 1022408385884373028) (lf 1958125) (lf 1958125))) (node (node (lf 99516071190675) (lf 3506559) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686289) (lf 8412553054010376405022) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 131955220676686) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 7674485122781442850828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4093861909) (lf 981880385338818606) (lf 4093861909) (lf 4093861909)) (node (lf 1515689) (lf 131952938975276) (lf 1515689) (lf 1515689)) (node (lf 1126020317460381850) (lf 8412724221582542372950) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2023655) (lf 738668408375377934) (lf 2023655) (lf 2023655)))) (node (node (node (lf 106501) (lf 3227943) (lf 108861718052886) (lf 106501)) (node (lf 10846892702916925472774) (lf 13825515598) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026932878448541828) (lf 123157382692916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 1022413882368851988) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 127554489745446) (lf 81604190059559036492267526)) (node (lf 130304007577765) (lf 1080987064931844192) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 9298276008120105762874) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 15235072038) (lf 7584194661) (lf 7584194661))) (node (node (lf 7895918115861830975622) (lf 1026907583170199557) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 131951999451166) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 9298167932724164952142) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 8559982881516640485388) (lf 811059) (lf 811059))) (node (node (lf 18144022454295) (lf 918833285130780677) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124557991190806554) (lf 9372080991117006307372) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114603735) (lf 9150621008329054142554) (lf 17114603735) (lf 17114603735)) (node (lf 9187586568371679461560) (lf 8560136005003482988558) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 139271) (lf 3227961) (lf 101165404979226) (lf 139271)) (node (lf 7046766631) (lf 14362001413) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 8486529193584326639668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 1022425977131155478) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2214731789) (lf 3342697) (lf 1044938474622795836) (lf 2214731789)) (node (lf 34637904994319) (lf 1117019160485757030) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 136353133035596) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906676909) (lf 124807186726972) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805780629) (lf 918828887084204037) (lf 10805780629) (lf 10805780629)) (node (lf 103916265447573) (lf 9372026940224896368670) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134423) (lf 131956025983066) (lf 14430134423) (lf 14430134423)) (node (lf 1859763) (lf 972854491232059404) (lf 1859763) (lf 1859763))) (node (node (lf 88521357615247) (lf 1116991671687872517) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810925) (lf 8855355985369596788782) (lf 68723570810925) (lf 68723570810925)) (node (lf 1008926177661403294) (lf 9150621013826612281444) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 139105000128700) (lf 7969669061156398088212) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1646725) (lf 3260741) (lf 7674638256163890004000) (lf 1646725)) (node (lf 15637881001) (lf 16107044869) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 7896125300132025040954) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063176) (lf 1044959918455324698) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1204243) (lf 3408249) (lf 8560226107782356140102) (lf 1204243)) (node (lf 1071953480082833550) (lf 6641602572536254922782) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62128917192783) (lf 9150611993433217990732) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114734831) (lf 15235334214) (lf 17114734831) (lf 17114734831))) (node (node (lf 120407194820755) (lf 1144008871808172037) (lf 120407194820755) (lf 120407194820755)) (node (lf 16577405095) (lf 9150422824656682041388) (lf 16577405095) (lf 16577405095)) (node (lf 123709622509721) (lf 136354877866086) (lf 123709622509721) (lf 123709622509721)) (node (lf 1135043461982748852) (lf 5903633721598635327502) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10805829777) (lf 1026922978682372154) (lf 10805829777) (lf 10805829777)) (node (lf 69823216607263) (lf 8855401021365870575662) (lf 69823216607263) (lf 69823216607263)) (node (lf 827491) (lf 1022395190134030348) (lf 827491) (lf 827491)) (node (lf 3514795) (lf 6936714443421567451156) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 693636810148102166) (lf 1138823)) (node (lf 99517413531813) (lf 1026932874287022156) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 8412553066105004310580) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 1022405085873045518) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5167521805) (lf 3490135) (lf 1044925280483262500) (lf 5167521805)) (node (lf 33538124849165) (lf 1080981567239487574) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698537163) (lf 8265105217603160948794) (lf 14698537163) (lf 14698537163)) (node (lf 1941675) (lf 124805576114212) (lf 1941675) (lf 1941675))) (node (node (lf 98966046916740) (lf 139647037456389) (lf 98966046916740) (lf 98966046916740)) (node (lf 16174686353) (lf 7600977379558972555294) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966728) (lf 8043744299713359953998) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587536) (lf 5903624713299868942348) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 499739) (lf 1035923580867362862) (lf 499739) (lf 499739)) (node (lf 12416622761) (lf 8043744281021662281772) (lf 12416622761) (lf 12416622761)) (node (lf 8389353549) (lf 9371954913417183887446) (lf 8389353549) (lf 8389353549)) (node (lf 13872496543863466164312) (lf 8560036925811680657422) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1155205) (lf 3375405) (lf 6493974574551758274586) (lf 1155205)) (node (lf 11745435815) (lf 1026933971449659397) (lf 11745435815) (lf 11745435815)) (node (lf 98530627489893313900199942) (lf 138550545711156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1022431474555158548) (lf 1908841) (lf 1908841))) (node (node (lf 113811198697611) (lf 3514795) (lf 11811668016) (lf 113811198697611)) (node (lf 130304812884133) (lf 1144037459715145824) (lf 130304812884133) (lf 130304812884133)) (node (lf 936861435992506508) (lf 8043708269816829296716) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389501029) (lf 1022425978875985968) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825410071) (lf 1116979578067157022) (lf 3825410071) (lf 3825410071)) (node (lf 31339638579237) (lf 8412697169198452523038) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 9372081009808703979598) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056437) (lf 6936696424625011425292) (lf 2056437) (lf 2056437))) (node (node (lf 34636831121431) (lf 12080685108) (lf 34636831121431) (lf 34636831121431)) (node (lf 1126003273486450842) (lf 8264952088618760306734) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17114603679) (lf 9298276025712291807322) (lf 17114603679) (lf 17114603679)) (node (lf 1024123) (lf 936826793187852302) (lf 1024123) (lf 1024123)))) (node (node (node (lf 204817) (lf 3391803) (lf 7969840201240773361690) (lf 204817)) (node (lf 3825606697) (lf 14630821978) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 9371972909123995729972) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803303) (lf 16845553686) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5436088337) (lf 3285391) (lf 114361826410556) (lf 5436088337)) (node (lf 91277957943850287122169870) (lf 1135039056419192944) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448463) (lf 8265105227498765598796) (lf 14027448463) (lf 14027448463)) (node (lf 1957999) (lf 1022435875286089788) (lf 1957999) (lf 1957999))) (node (node (lf 14563942553) (lf 11543814188) (lf 14563942553) (lf 14563942553)) (node (lf 134702591025301) (lf 8412499018511429255212) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 125359358771296) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389599349) (lf 114358605185036) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805829775) (lf 1144013269854748677) (lf 10805829775) (lf 10805829775)) (node (lf 12685107373) (lf 9298086850338686091310) (lf 12685107373) (lf 12685107373)) (node (lf 1144034166482518174) (lf 9372026978707803340900) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 1720444884832141422) (lf 6789095454835348815892) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1384601) (lf 3227975) (lf 10737926176) (lf 1384601)) (node (lf 3959808043) (lf 16644087928) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 8855355991966666555450) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579047833768) (lf 1022408385615937568) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10134659219) (lf 3219847) (lf 8560262142076933308496) (lf 10134659219)) (node (lf 62125695688745) (lf 6641611579735509680158) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901350691461298454544) (lf 9150621000632472748108) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911055) (lf 15235416144) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868947) (lf 810743599498428462) (lf 120409073868947) (lf 120409073868947)) (node (lf 101167016493206) (lf 112161729380396) (lf 101167016493206) (lf 101167016493206)) (node (lf 136904298930329) (lf 138554572243056) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121147479) (lf 82472901722126) (lf 8121147479) (lf 8121147479))) (node (node (lf 1008894837821472912) (lf 1116994971095728186) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12685090977) (lf 9150566940944269787182) (lf 12685090977) (lf 12685090977)) (node (lf 1859779) (lf 1022405085738827788) (lf 1859779) (lf 1859779)) (node (lf 3227913) (lf 6936804515414115024916) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 103364025614356) (lf 548869)) (node (lf 11476967587) (lf 1144016568860000314) (lf 11476967587) (lf 11476967587)) (node (lf 12617973920) (lf 9298167915131978907694) (lf 12617973920) (lf 12617973920)) (node (lf 107598678076773038304280612) (lf 1022425976460066828) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812062219) (lf 3408207) (lf 7969930276531855818784) (lf 1812062219)) (node (lf 11745452195) (lf 16912449543) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 9298086856935755857978) (lf 5302231115) (lf 5302231115)) (node (lf 893003) (lf 1022424878290599968) (lf 893003) (lf 893003))) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 98966650126366) (lf 11879702701) (lf 11879702701)) (node (lf 114912858316945) (lf 9372062994310682837068) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 15571116136) (lf 1974385) (lf 1974385))) (node (node (lf 981886983952621706) (lf 927837189676056622) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 135251876954262) (lf 8855355984270085161004) (lf 135251876954262) (lf 135251876954262)) (node (lf 9150593986187843141784) (lf 8265123247394833252438) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130791) (lf 8559982882616152113166) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335435) (lf 3490079) (lf 87970996813846) (lf 1335435)) (node (lf 8412490009117514285188) (lf 1080976069815566412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 8043699249423435006004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 1044959917650018318) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918813498284261508) (lf 3342681) (lf 127554355527716) (lf 918813498284261508)) (node (lf 97318390292645) (lf 1026940568519524357) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996997) (lf 9298140900131284402234) (lf 5167996997) (lf 5167996997)) (node (lf 1859787) (lf 15235055652) (lf 1859787) (lf 1859787))) (node (node (lf 84023517438318590189256710) (lf 837756401035460638) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840787) (lf 8265069173412979130398) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609772716176) (lf 8486484171881704013902) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085497268139327664) (lf 7969660049559096819724) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 270349) (lf 1116988374160179246) (lf 270349) (lf 270349)) (node (lf 16711622809) (lf 9371927868729675431980) (lf 16711622809) (lf 16711622809)) (node (lf 1024097) (lf 9372081014206750490710) (lf 1024097) (lf 1024097)) (node (lf 136905641238745) (lf 8560081961807954444302) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 188423) (lf 3457327) (lf 87971265249306) (lf 188423)) (node (lf 15503515811) (lf 1080977169192976462) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 8855419039062914973748) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 1022401787874983958) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7600842271574581174406) (lf 3539301) (lf 127555160834096) (lf 7600842271574581174406)) (node (lf 8707655931444491223180) (lf 1117018060839911524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 9371873843126332932172) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 16845766704) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825475609) (lf 783720902222528556) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025198314593337380) (lf 9298167906335885885470) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419007622332438) (lf 131955757547606) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023651) (lf 7674584201973245181964) (lf 2023651) (lf 2023651))) (node (node (lf 34636696838159) (lf 1008905281503756340) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064504365) (lf 8855274920576303972398) (lf 33539064504365) (lf 33539064504365)) (node (lf 14698537119) (lf 9298185957018279116896) (lf 14698537119) (lf 14698537119)) (node (lf 2089211) (lf 108861181181966) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1187975) (lf 3162431) (lf 10335272986) (lf 1187975)) (node (lf 12416524455) (lf 15033491552) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 9298239976024551850036) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803301) (lf 1022413882771505178) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14026940559) (lf 3482023) (lf 13959299134) (lf 14026940559)) (node (lf 131403519221927) (lf 1135043453861691397) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 9371927886321861476428) (lf 13893165199) (lf 13893165199)) (node (lf 8523735143) (lf 127558583386174) (lf 8523735143) (lf 8523735143))) (node (node (lf 6107160603) (lf 1035922481221517356) (lf 6107160603) (lf 6107160603)) (node (lf 9002857885867424759956) (lf 8855247897879028072492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769417) (lf 139653010145376) (lf 66526963769417) (lf 66526963769417)) (node (lf 7852564533) (lf 5903624714399380570126) (lf 7852564533) (lf 7852564533))) (node (node (lf 720663361889681550) (lf 918836587625283642) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 16980091061) (lf 125356003328046) (lf 16980091061) (lf 16980091061)) (node (lf 53332287299617) (lf 9372026979807314968678) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114783983) (lf 84672327663636) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 286739) (lf 3178773) (lf 9932619796) (lf 286739)) (node (lf 29140078338083) (lf 13691297868) (lf 29140078338083) (lf 29140078338083)) (node (lf 1597507) (lf 9298276001523035996206) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 9396051980) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624254603) (lf 3178833) (lf 7674593222366639472676) (lf 13624254603)) (node (lf 12550758539) (lf 17046683655) (lf 12550758539) (lf 12550758539)) (node (lf 5302214667) (lf 125356808634426) (lf 5302214667) (lf 5302214667)) (node (lf 811051) (lf 1044959918857977888) (lf 811051) (lf 811051))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 7527109338470707314718) (lf 16174686383) (lf 16174686383)) (node (lf 123709085556937) (lf 123159127523406) (lf 123709085556937) (lf 123709085556937)) (node (lf 111225344864161882050265136) (lf 6936615359831718608908) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 4093911067) (lf 963865983540641797) (lf 4093911067) (lf 4093911067)) (node (lf 1405189058262794264) (lf 119858310889516) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12765696388194831515674) (lf 9150566962934502342742) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114783959) (lf 7305631307199385174030) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597603) (lf 3195173) (lf 101165136543766) (lf 1597603)) (node (lf 1368103) (lf 1144026464464650316) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 9298086853637220974644) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777063) (lf 1022401787740766228) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 25840603766799) (lf 3473755) (lf 11140579366) (lf 25840603766799)) (node (lf 103915460059277) (lf 1135026961791287386) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436448781) (lf 9298167921729048674362) (lf 5436448781) (lf 5436448781)) (node (lf 1663147) (lf 1022420480646676518) (lf 1663147) (lf 1663147))) (node (node (lf 10671546515) (lf 10604290078) (lf 10671546515) (lf 10671546515)) (node (lf 12148170899) (lf 123155906297886) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 8486511193479468286030) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 5903651734897633214476) (lf 974931) (lf 974931))) (node (node (lf 499733) (lf 1144009971790233646) (lf 499733) (lf 499733)) (node (lf 94905178124558541550665754) (lf 9372026947921477763116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114603739) (lf 9298185953719744233562) (lf 17114603739) (lf 17114603739)) (node (lf 1121531563521933528) (lf 846754799432466446) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1237127) (lf 3424565) (lf 8560081968405024210970) (lf 1237127)) (node (lf 2751782949) (lf 1135020364855738446) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 8412724202890844700724) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 1022407285433204758) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731791) (lf 3457383) (lf 118759604551736) (lf 2214731791)) (node (lf 1433647) (lf 1144039658604183652) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758518798) (lf 125358016593996) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175177901) (lf 1044959920468590648) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805780631) (lf 837764092583575557) (lf 10805780631) (lf 10805780631)) (node (lf 103915996995749) (lf 9298185920734395400222) (lf 103915996995749) (lf 103915996995749)) (node (lf 16577667287) (lf 123159932829786) (lf 16577667287) (lf 16577667287)) (node (lf 2056403) (lf 101164465455116) (lf 2056403) (lf 2056403))) (node (node (lf 10551816850933027094542) (lf 1035926879268028468) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 68723570860077) (lf 7896125293534955274286) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114521759) (lf 9298240000213807661152) (lf 17114521759) (lf 17114521759)) (node (lf 14020088513050675347516) (lf 5682272796012252938260) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1187973) (lf 3178821) (lf 118757591285786) (lf 1187973)) (node (lf 15637749925) (lf 15435874309) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 9372080995515052818484) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899561) (lf 1022425977399590938) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879587985) (lf 3539315) (lf 114362363281476) (lf 11879587985)) (node (lf 1071953480082866342) (lf 1144050653250650119) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 53331750412365) (lf 9371954907919625748556) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735087) (lf 1022431477910601798) (lf 8523735087) (lf 8523735087))) (node (node (lf 50031738707979) (lf 1116987274648551468) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416606375) (lf 102266124582956) (lf 12416606375) (lf 12416606375)) (node (lf 12691900407449987383320) (lf 138553766936676) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16980549861) (lf 8559955861018387841038) (lf 16980549861) (lf 16980549861))) (node (node (lf 53328528793617) (lf 963872580610506757) (lf 53328528793617) (lf 53328528793617)) (node (lf 34638576082975) (lf 139649654702126) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101206689) (lf 9298276037806919712880) (lf 15101206689) (lf 15101206689)) (node (lf 3260675) (lf 7969714097152671875092) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 114359142055956) (lf 1204357)) (node (lf 95119098552483) (lf 1008918475777507404) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624713411) (lf 102266661453876) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 1130485979371716622) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476885643) (lf 3342675) (lf 846766894060372004) (lf 11476885643)) (node (lf 33538393350181) (lf 1026938369496236037) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980291) (lf 138550948364346) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 1022413883442593828) (lf 1941731) (lf 1941731))) (node (node (lf 810731505810817156) (lf 3539327) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16174686381) (lf 8855274911780210950174) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579089) (lf 136353267253326) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 7969633027961332547596) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 221205) (lf 1008901982968873006) (lf 221205) (lf 221205)) (node (lf 1515673) (lf 136350985551916) (lf 1515673) (lf 1515673)) (node (lf 6510305357) (lf 8486511197877514797142) (lf 6510305357) (lf 6510305357)) (node (lf 2023639) (lf 7674584203072756809742) (lf 2023639) (lf 2023639)))) (node (node (node (lf 172037) (lf 3260711) (lf 114359276273686) (lf 172037)) (node (lf 88859811084653856798556166) (lf 13825531982) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878649892996) (lf 125356405981236) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394310) (lf 1022418280415428628) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370651179753903570950) (lf 3375457) (lf 101166881374256) (lf 81605370651179753903570950)) (node (lf 103915728511117) (lf 1135030259721961477) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 9372062984415078187066) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389533805) (lf 16845684774) (lf 8389533805) (lf 8389533805))) (node (node (lf 1253401) (lf 1080950779503951877) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 136350046027806) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 9371981930616901648462) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 84671790792716) (lf 679987) (lf 679987))) (node (node (lf 18144022454287) (lf 918833288956182580) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399648923) (lf 6862999539014284247086) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101255839) (lf 9298194960918998990938) (lf 15101255839) (lf 15101255839)) (node (lf 1121531562716496056) (lf 103363622961166) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 204807) (lf 3277113) (lf 846761396502233114) (lf 204807)) (node (lf 3288670245) (lf 14362386518) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 8855464075059188760628) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404901) (lf 1022431474689376278) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288473613) (lf 3359083) (lf 12616974396) (lf 3288473613)) (node (lf 34637770743823) (lf 1135033558995271782) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027448519) (lf 138552156323916) (lf 14027448519) (lf 14027448519)) (node (lf 16980484301) (lf 1022425979681292348) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393365) (lf 918828890909671468) (lf 12416393365) (lf 12416393365)) (node (lf 134702859493557) (lf 7527055302971760164908) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 136354072559706) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 9395748876) (lf 1728691) (lf 1728691))) (node (node (lf 10805829787) (lf 1116991672560844852) (lf 10805829787) (lf 10805829787)) (node (lf 8389107765) (lf 9298077843139431333934) (lf 8389107765) (lf 8389107765)) (node (lf 1144037465285902494) (lf 9298194966416557129828) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 139105000063164) (lf 82473304375316) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1253521) (lf 3342661) (lf 96767761055776) (lf 1253521)) (node (lf 1400875) (lf 16107217008) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 8043699252721969889338) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063144) (lf 15234973722) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1543675923) (lf 3424633) (lf 114362497499206) (lf 1543675923)) (node (lf 1071952929991475342) (lf 7527046288075924013086) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434513) (lf 9298185946023162839116) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 16845946950) (lf 16175194319) (lf 16175194319))) (node (node (lf 102815008776331) (lf 1144008872278605868) (lf 102815008776331) (lf 102815008776331)) (node (lf 16577405079) (lf 9297996777246626889772) (lf 16577405079) (lf 16577405079)) (node (lf 136903762043081) (lf 138553901154406) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023543) (lf 6936651389728249266190) (lf 2023543) (lf 2023543))) (node (node (lf 15100813471) (lf 1035930177802911802) (lf 15100813471) (lf 15100813471)) (node (lf 1432179320012783646) (lf 9150548926545760272430) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 843875) (lf 1022398488668962828) (lf 843875) (lf 843875)) (node (lf 3383707) (lf 8560027921910960783380) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3293463) (lf 7305604289999667413014) (lf 1204359)) (node (lf 125905692598437) (lf 1035940073407561804) (lf 125905692598437) (lf 125905692598437)) (node (lf 8338874188302428700867) (lf 8855274923874838855732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 1130491476929937422) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5167751181) (lf 3178841) (lf 11006361636) (lf 5167751181)) (node (lf 90673421238059478307651620) (lf 1117010364392734806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 8855401027962940342330) (lf 13893197963) (lf 13893197963)) (node (lf 1958115) (lf 1022424878559035428) (lf 1958115) (lf 1958115))) (node (node (lf 98966248267908) (lf 774706006252159006) (lf 98966248267908) (lf 98966248267908)) (node (lf 8855234388183685070992) (lf 112160789856286) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8265082710607389065360) (lf 8265105228598277226574) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919587504) (lf 6051198665889813790732) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214764557) (lf 1080959577006932014) (lf 2214764557) (lf 2214764557)) (node (lf 12416622745) (lf 8265105209906579554348) (lf 12416622745) (lf 12416622745)) (node (lf 745549) (lf 8855473100950141190230) (lf 745549) (lf 745549)) (node (lf 13872496543863466164280) (lf 91268994875406) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1220741) (lf 3440941) (lf 6936696432321592819738) (lf 1220741)) (node (lf 127005338443943) (lf 1026933973664432206) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 139650057355316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 1022435872601735188) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113811198828687) (lf 3375461) (lf 107763951239216) (lf 113811198828687)) (node (lf 130303739076749) (lf 1035953267547095140) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 8265069198701746569292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 1022431476434206768) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893719) (lf 1134993976576671774) (lf 5972893719) (lf 5972893719)) (node (lf 33538930286629) (lf 8855419026968287068190) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 119861129461846) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 7674566187574735667212) (lf 2007267) (lf 2007267))) (node (node (lf 34636831121423) (lf 12080021511) (lf 34636831121423) (lf 34636831121423)) (node (lf 1126003273486385306) (lf 9297969756748374245422) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14698602703) (lf 9372063002007264231514) (lf 14698602703) (lf 14698602703)) (node (lf 1040507) (lf 972855590743687182) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335889) (lf 3440955) (lf 103364428267546) (lf 335889)) (node (lf 7046832169) (lf 14630838362) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 8855473082258443518004) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404873) (lf 1022405086678351898) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436219409) (lf 3375473) (lf 118759872987196) (lf 5436219409)) (node (lf 91277957943849737030778894) (lf 1144046255204073477) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967695) (lf 8855401037858544992332) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211047) (lf 1044959920737026108) (lf 7584211047) (lf 7584211047))) (node (node (lf 14564139161) (lf 963864887183458348) (lf 14564139161) (lf 14564139161)) (node (lf 103915996881045) (lf 6862999537914772619308) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 126458870415456) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131109) (lf 118756651761676) (lf 8121131109) (lf 8121131109))) (node (node (lf 87421577519247) (lf 1144013270325116980) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091067) (lf 9371873826633658515502) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 9298276031209849946212) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 6936669407425293664276) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1646745) (lf 3260743) (lf 107762877497376) (lf 1646745)) (node (lf 11745468587) (lf 16643981319) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 9298077849736501100602) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052578913616040) (lf 1022413883174158368) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403094675) (lf 3375485) (lf 118761215164496) (lf 10403094675)) (node (lf 62125695688721) (lf 95668115193886) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461164236816) (lf 9298194953222417596492) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911023) (lf 16846028880) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073868939) (lf 837765197128482862) (lf 120409073868939) (lf 120409073868939)) (node (lf 135252279705766) (lf 7896125292435443646508) (lf 135252279705766) (lf 135252279705766)) (node (lf 1117015867454570696) (lf 139654083887216) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523800679) (lf 6936669404126758780942) (lf 8523800679) (lf 8523800679))) (node (node (lf 1335331) (lf 1116994971229945914) (lf 1335331) (lf 1335331)) (node (lf 12685025441) (lf 9298140893534214635566) (lf 12685025441) (lf 12685025441)) (node (lf 1859747) (lf 1022407284762116108) (lf 1859747) (lf 1859747)) (node (lf 3260681) (lf 101165002326036) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155659) (lf 3244303) (lf 891794094777942036) (lf 155659)) (node (lf 12013838499) (lf 1144016568994218042) (lf 12013838499) (lf 12013838499)) (node (lf 12617908384) (lf 9371954891426951331886) (lf 12617908384) (lf 12617908384)) (node (lf 107598382910851810972958756) (lf 1022431474018287628) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 9597722763) (lf 3440975) (lf 114359947362336) (lf 9597722763)) (node (lf 12550791339) (lf 16912539772) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 117660227125306) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 1022425977802244128) (lf 892971) (lf 892971))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 8043591150937750011934) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595529) (lf 9372081008709192351820) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 5460875833932270125068) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 981886983751221386) (lf 11677319173) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515577) (lf 9371864818334892130348) (lf 1515577) (lf 1515577)) (node (lf 1117015867454455960) (lf 8412697199984778100822) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712130775) (lf 84671925010446) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597579) (lf 3178785) (lf 90170020102166) (lf 1597579)) (node (lf 8412526037914533249156) (lf 1117004866834595916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755716) (lf 9371864822732938641460) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214755541699262988326) (lf 15234875406) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 918828891447050372) (lf 3359067) (lf 96768163708966) (lf 918828891447050372)) (node (lf 97318390292621) (lf 1080983764853276677) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 9371927876426256826426) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 16845668388) (lf 1859755) (lf 1859755))) (node (node (lf 10256777027746147745798) (lf 837756401169678366) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1482931) (lf 8855364983772758523934) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 8855419053356566134862) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 81373255860236) (lf 974965) (lf 974965))) (node (node (lf 499745) (lf 1135002772535476270) (lf 499745) (lf 499745)) (node (lf 1531963) (lf 9298167914032467279916) (lf 1531963) (lf 1531963)) (node (lf 1024077) (lf 8855446081551400173658) (lf 1024077) (lf 1024077)) (node (lf 136905641238713) (lf 96766553096206) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 319495) (lf 3506479) (lf 6936714446720102334490) (lf 319495)) (node (lf 15503581351) (lf 1080977169327194190) (lf 15503581351) (lf 15503581351)) (node (lf 118211393151171) (lf 9150566944242804670516) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500754985) (lf 1130488178931875862) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7600842271574514024582) (lf 3359079) (lf 103366441533496) (lf 7600842271574514024582)) (node (lf 8707709976289488486540) (lf 1135032459349426276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 117661435084876) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177957) (lf 1022420481854636088) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972959257) (lf 810742494416699397) (lf 5972959257) (lf 5972959257)) (node (lf 93091568025196665124454420) (lf 9371954882630858309662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384979) (lf 136353804124246) (lf 14564384979) (lf 14564384979)) (node (lf 2023635) (lf 90169349013516) (lf 2023635) (lf 2023635))) (node (node (lf 10551681742394114621454) (lf 1026919680013271092) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 4094124085) (lf 9150422825756193669166) (lf 4094124085) (lf 4094124085)) (node (lf 17114554527) (lf 8855473106447699329120) (lf 17114554527) (lf 17114554527)) (node (lf 2056411) (lf 114358739402766) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253511) (lf 3309887) (lf 108861986488346) (lf 1253511)) (node (lf 15637749927) (lf 15301640197) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 9372026952319524274228) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 1022418280818081818) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10805715085) (lf 3391859) (lf 1044953867785797694) (lf 10805715085)) (node (lf 131403519221903) (lf 1135043454465704056) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 8412724216084984234060) (lf 16040714383) (lf 16040714383)) (node (lf 7449927759) (lf 2056254) (lf 7449927759) (lf 7449927759))) (node (node (lf 6107389979) (lf 1080958477495304236) (lf 6107389979) (lf 6107389979)) (node (lf 9002839869819446395028) (lf 9297969755648862617644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438467608) (lf 126459138850916) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980582645) (lf 666610814337318926) (lf 16980582645) (lf 16980582645))) (node (node (lf 1318945) (lf 927843786880041018) (lf 1318945) (lf 1318945)) (node (lf 16980091053) (lf 131953073193006) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401054597152) (lf 9298276032309361573990) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140204511772910) (lf 6493974571253223391252) (lf 140204511772910) (lf 140204511772910))))) (node (node (node (node (lf 548883) (lf 3195157) (lf 107762072190996) (lf 548883)) (node (lf 29140078370853) (lf 13690830855) (lf 29140078370853) (lf 29140078370853)) (node (lf 4765294659) (lf 9372062977818008420398) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644037) (lf 15234859020) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10403045515) (lf 3244369) (lf 8560081973902582349860) (lf 10403045515)) (node (lf 6862972516324592599178) (lf 17046757502) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107521091) (lf 126456320278586) (lf 6107521091) (lf 6107521091)) (node (lf 614443) (lf 15235022880) (lf 614443) (lf 614443))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 11879686313) (lf 102265185058846) (lf 11879686313) (lf 11879686313)) (node (lf 132505178579145) (lf 125358150811726) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 639588117061419020) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 270363) (lf 963865986829303854) (lf 270363) (lf 270363)) (node (lf 1515701) (lf 123156845821996) (lf 1515701) (lf 1515701)) (node (lf 14698569883) (lf 9298140915524447191126) (lf 14698569883) (lf 14698569883)) (node (lf 2089207) (lf 7674566188674247294990) (lf 2089207) (lf 2089207)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 103364159832086) (lf 7158066364012550996100)) (node (lf 56628003282983) (lf 1144026464598868044) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412634141899923931268) (lf 117659824472116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 1022405086275698708) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 43433863553039) (lf 3490139) (lf 108862791794726) (lf 43433863553039)) (node (lf 103915728511141) (lf 1035951068523839584) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167947789) (lf 9298239979323086733370) (lf 5167947789) (lf 5167947789)) (node (lf 9224444023323630321834) (lf 124805710331942) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14429642899) (lf 10604306462) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 125354929586206) (lf 1532083) (lf 1532083)) (node (lf 14430134467) (lf 8855446074954330406990) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 6051225687487578062860) (lf 974899) (lf 974899))) (node (node (lf 499725) (lf 1144009971924451374) (lf 499725) (lf 499725)) (node (lf 94905178124558541550600218) (lf 9298276000423524368428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101288607) (lf 9371972930014716657754) (lf 15101288607) (lf 15101288607)) (node (lf 1121531563521933496) (lf 7305757407988951777294) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1368199) (lf 3473717) (lf 96767358402586) (lf 1368199)) (node (lf 3288670247) (lf 1144027563506122757) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 8855446060660679245876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 1022408384944848918) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288473615) (lf 3506535) (lf 882808885621538876) (lf 3288473615)) (node (lf 34637904994343) (lf 1080990363332509798) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920480632667160590) (lf 126457528238156) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980484325) (lf 15235219512) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416393367) (lf 837764097616855084) (lf 12416393367) (lf 12416393367)) (node (lf 103915996995733) (lf 9150620975343705309214) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384919) (lf 125358956118106) (lf 14564384919) (lf 14564384919)) (node (lf 2056371) (lf 7969840193544191967244) (lf 2056371) (lf 2056371))) (node (node (lf 10551816850382935736334) (lf 1080962874132037637) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107771) (lf 8043699246124900122670) (lf 8389107771) (lf 8389107771)) (node (lf 17114456223) (lf 9372026976508780085344) (lf 17114456223) (lf 17114456223)) (node (lf 139105000128748) (lf 5903633724897170210836) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1253509) (lf 3195205) (lf 127553684439066) (lf 1253509)) (node (lf 12416589993) (lf 15436128358) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 7600977394952135344186) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803273) (lf 1022431474957811738) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14027071633) (lf 3252619) (lf 127556503011396) (lf 14027071633)) (node (lf 8781442908838841073806) (lf 1144050653854679160) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 8486529206778466173004) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 1022435875957178438) (lf 7449731119) (lf 7449731119))) (node (node (lf 85232590957989897410068490) (lf 1135001673023848492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416606359) (lf 8412553061706957799468) (lf 12416606359) (lf 12416606359)) (node (lf 123709622509769) (lf 139653278580836) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549813) (lf 81373390077966) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625756950164884619280) (lf 981886982408585274) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216705583) (lf 8043744282121173909550) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 9372081028500401651824) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326211) (lf 8560009907512451268628) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 118757188632596) (lf 1335429)) (node (lf 99517413499043) (lf 1026932871938015237) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 8043618184630142189620) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 1022401787338113038) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624369291) (lf 3424599) (lf 103365099356196) (lf 13624369291)) (node (lf 26941055082509) (lf 1026938371845161046) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 139650460008506) (lf 14698520779) (lf 14698520779)) (node (lf 2056429) (lf 1022418281489170468) (lf 2056429) (lf 2056429))) (node (node (lf 83572884127876) (lf 1105925) (lf 83572884127876) (lf 83572884127876)) (node (lf 132503030833297) (lf 9297996769550045495326) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353737) (lf 138552290541646) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 78074720927756) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4093861901) (lf 1026916381478387758) (lf 4093861901) (lf 4093861901)) (node (lf 2039993) (lf 138550008840236) (lf 2039993) (lf 2039993)) (node (lf 8389402715) (lf 8855446079352376918102) (lf 8389402715) (lf 8389402715)) (node (lf 2039929) (lf 8560027918612425900046) (lf 2039929) (lf 2039929)))) (node (node (node (lf 303109) (lf 3309863) (lf 118757322850326) (lf 303109)) (node (lf 10847144904496058220550) (lf 963883579015348302) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 131953475846196) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1022420479438716948) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723245044522893318) (lf 3408225) (lf 8560136023695180660784) (lf 81605370723245044522893318)) (node (lf 130304007577741) (lf 1135030259721961479) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 9372080998813587701818) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 1022418282294476848) (lf 7584194637) (lf 7584194637))) (node (node (lf 1677910037) (lf 1080950780913909790) (lf 1677910037) (lf 1677910037)) (node (lf 12550824083) (lf 138549069316126) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 9298239990318203011150) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111830139851395718072385586) (lf 6051252709085342334988) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 34636831121435) (lf 927840488210939956) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916399583387) (lf 98967723868206) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114603727) (lf 9298239996915272777818) (lf 17114603727) (lf 17114603727)) (node (lf 1121530463204868280) (lf 882783596854099982) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 335879) (lf 3309881) (lf 7231970438291049119770) (lf 335879)) (node (lf 3825541157) (lf 14362402902) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 9150611980239078457396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835916005) (lf 1044959918186889238) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5435957261) (lf 3391851) (lf 107764756545596) (lf 5435957261)) (node (lf 34637770711055) (lf 1144040758115811430) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 139651667968076) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484269) (lf 1022431477239513148) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563877013) (lf 918828891043889196) (lf 14563877013) (lf 14563877013)) (node (lf 101716973625493) (lf 95669054717996) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430036119) (lf 138553095848026) (lf 14430036119) (lf 14430036119)) (node (lf 9224480056518695862450) (lf 107761535320076) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357582479) (lf 1135006071070359604) (lf 88521357582479) (lf 88521357582479)) (node (lf 8389107757) (lf 113261375242286) (lf 8389107757) (lf 8389107757)) (node (lf 1144037465285836958) (lf 9371981942711529554020) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 1139548161054703804) (lf 5903651739295679725588) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1384593) (lf 3162439) (lf 101165807632416) (lf 1384593)) (node (lf 3154485291) (lf 16107233392) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 8265060181606887161914) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 16845586458) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812127763) (lf 3449251) (lf 8560262136579375169606) (lf 1812127763)) (node (lf 1450033) (lf 94568603549726) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 9371972922318135263308) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 1022435876628267088) (lf 16175194287) (lf 16175194287))) (node (node (lf 120407194820747) (lf 1144008872412823596) (lf 120407194820747) (lf 120407194820747)) (node (lf 12013854871) (lf 9371783753541599313964) (lf 12013854871) (lf 12013854871)) (node (lf 136903762043033) (lf 139653412798566) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523817079) (lf 675618013592076302) (lf 8523817079) (lf 8523817079))) (node (node (lf 15100813465) (lf 1080966174076698682) (lf 15100813465) (lf 15100813465)) (node (lf 1432213954964701214) (lf 9298122879135705120814) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1876195) (lf 1022399588180606988) (lf 1876195) (lf 1876195)) (node (lf 3178761) (lf 90169885884436) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3326231) (lf 84672461881366) (lf 1335431)) (node (lf 125906229469349) (lf 1035940073541779532) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 9297996781644673400884) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1022413881966198798) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3211609) (lf 107763145932836) (lf 112711552835723)) (node (lf 90673421184014633310388236) (lf 1135024762902249558) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504387) (lf 9150548933142830039098) (lf 14698504387) (lf 14698504387)) (node (lf 2056431) (lf 936838889090973732) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 783713205641134110) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 8265060166213724373022) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 9298122896727891165262) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8892402629997261095088) (lf 6493920523659648335884) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 4093911061) (lf 1116988373152940037) (lf 4093911061) (lf 4093911061)) (node (lf 16711622837) (lf 8486484153190006341676) (lf 16711622837) (lf 16711622837)) (node (lf 1024091) (lf 9150621006130030886998) (lf 1024091) (lf 1024091)) (node (lf 13872496543863466033208) (lf 792711603903922190) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1351813) (lf 3457325) (lf 720660606935629850) (lf 1351813)) (node (lf 15503532199) (lf 1026933973798649934) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821732469624815622) (lf 8043744285419708792884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1044959918052671508) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 6420178585566483398790) (lf 3391845) (lf 108863462883376) (lf 6420178585566483398790)) (node (lf 130304812884109) (lf 1035953267681312868) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697804) (lf 8412643151291691417676) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315693613) (lf 1022435874480783408) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797333) (lf 1144001175697211422) (lf 2214797333) (lf 2214797333)) (node (lf 33538930286613) (lf 9298140884738121613342) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426915254295) (lf 123159664394326) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007251) (lf 87970325725196) (lf 2007251) (lf 2007251))) (node (node (lf 17044242358287) (lf 12080701492) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224218816401005428890) (lf 9371756733043346669614) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114554583) (lf 9372081016405773746266) (lf 17114554583) (lf 17114554583)) (node (lf 1007707) (lf 1044913185855356942) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598033) (lf 3473723) (lf 891797393312825370) (lf 598033)) (node (lf 7046897705) (lf 15033171973) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 9150620987438333214772) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404841) (lf 1130491477735243802) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956877) (lf 3408241) (lf 127555966140476) (lf 9731956877)) (node (lf 97318524510375) (lf 1144046255673950320) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893198023) (lf 9371909871923351961676) (lf 13893198023) (lf 13893198023)) (node (lf 8523751535) (lf 15235252284) (lf 8523751535) (lf 8523751535))) (node (node (lf 7969822190145161576596) (lf 981879285692973100) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 134702322458773) (lf 98967589650476) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 131956428636256) (lf 1777753) (lf 1777753)) (node (lf 8121131061) (lf 127552744914956) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671579287) (lf 1144013270459334708) (lf 10671579287) (lf 10671579287)) (node (lf 139100906021045) (lf 117659421818926) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510288977) (lf 9372063007504822370404) (lf 6510288977) (lf 6510288977)) (node (lf 1720444884832141374) (lf 7674539170375017906196) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1646761) (lf 3293511) (lf 7674737335355692335136) (lf 1646761)) (node (lf 11611234467) (lf 16644104312) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 9371864826031473524794) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 1022418281220735008) (lf 909421) (lf 909421))) (node (node (lf 12013707411) (lf 3391869) (lf 127557308317776) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 8855220868584682405918) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858317001) (lf 9371981929517390020684) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718415) (lf 1044959922616074328) (lf 17114718415) (lf 17114718415))) (node (node (lf 837756402512576650) (lf 837765197262700590) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 135252279705750) (lf 8043699245025388494892) (lf 135252279705750) (lf 135252279705750)) (node (lf 1008925627905540248) (lf 138555109113976) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800663) (lf 693632412101591054) (lf 8523800663) (lf 8523800663))) (node (node (lf 2617548835) (lf 1135009369605242938) (lf 2617548835) (lf 2617548835)) (node (lf 12416589985) (lf 9371927869829187059758) (lf 12416589985) (lf 12416589985)) (node (lf 1876069) (lf 1022408384273760268) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 846758097967349780) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 286731) (lf 3260687) (lf 936830091722735636) (lf 286731)) (node (lf 11476983971) (lf 927853682484691020) (lf 11476983971) (lf 11476983971)) (node (lf 12349472928) (lf 9298239972726016966702) (lf 12349472928) (lf 12349472928)) (node (lf 107598678076771388835266596) (lf 1022435872064864268) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403029131) (lf 3457359) (lf 118757993938976) (lf 10403029131)) (node (lf 11745452171) (lf 17046683653) (lf 11745452171) (lf 11745452171)) (node (lf 5302214723) (lf 119859250413626) (lf 5302214723) (lf 5302214723)) (node (lf 909387) (lf 1022431475360464928) (lf 909387) (lf 909387))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 11879702697) (lf 9297969747952281223198) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353743) (lf 117661569302606) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 5903597691702104670220) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214813717) (lf 11678031918) (lf 2214813717) (lf 2214813717)) (node (lf 66524279119897) (lf 113261241024556) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 8486484176279750525014) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 6493974567954688507918) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335443) (lf 3244321) (lf 91269531746326) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1135019265209892940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 113261777895476) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563297027211302) (lf 16845488142) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918828891648401540) (lf 3391835) (lf 101166210285606) (lf 918828891648401540)) (node (lf 103915460059301) (lf 1080983766262743130) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448837) (lf 8855446063959214129210) (lf 5436448837) (lf 5436448837)) (node (lf 2056395) (lf 1022413883576811558) (lf 2056395) (lf 2056395))) (node (node (lf 10671562903) (lf 918821194462494750) (lf 10671562903) (lf 10671562903)) (node (lf 12550840499) (lf 117658348077086) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 9150566958536455831630) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 6936651388628737638412) (lf 958515) (lf 958515))) (node (node (lf 4093812749) (lf 1135002772669693998) (lf 4093812749) (lf 4093812749)) (node (lf 34638710399003) (lf 9371972904725949218860) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101288663) (lf 9298167939321234718810) (lf 15101288663) (lf 15101288663)) (node (lf 136905641107641) (lf 8560117990604973473806) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 581639) (lf 3309873) (lf 90170288537626) (lf 581639)) (node (lf 8486285992611741450374) (lf 1117005966212005966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486173379) (lf 9298140896832749518900) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642341) (lf 1022405086409916438) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 3408231) (lf 12348538936) (lf 1187857)) (node (lf 8707709974640019669132) (lf 1135032459483644004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920481182758551622) (lf 119860458373196) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980517101) (lf 1022425979412856888) (lf 16980517101) (lf 16980517101))) (node (node (lf 5973155865) (lf 810742499852582956) (lf 5973155865) (lf 5973155865)) (node (lf 101716973740197) (lf 8486529181489698734110) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 138552827412566) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 8560081960708442816524) (lf 2023603) (lf 2023603))) (node (node (lf 10551816850933027127318) (lf 1026919677798285319) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723570860085) (lf 9297996778346138517550) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114521807) (lf 9150621011627589025888) (lf 17114521807) (lf 17114521807)) (node (lf 2056379) (lf 118756785979406) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384583) (lf 3350935) (lf 7969930273233320935450) (lf 1384583)) (node (lf 11879653541) (lf 15301910628) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 9298276004821570879540) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388457) (lf 1022420479841370138) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456909) (lf 3424627) (lf 14496235582) (lf 11879456909)) (node (lf 96218744414351) (lf 1135043453861691399) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781587041621250719886) (lf 8855446073854818779212) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 15235317828) (lf 7449927727) (lf 7449927727))) (node (node (lf 32437673615371) (lf 1116987273641295877) (lf 32437673615371) (lf 32437673615371)) (node (lf 9002857884217955877012) (lf 9371756731943835041836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691900403601495359512) (lf 131956697071716) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712114405) (lf 7305577264003856629774) (lf 16712114405) (lf 16712114405))) (node (node (lf 6509830175) (lf 12482723845) (lf 6509830175) (lf 6509830175)) (node (lf 139100905971885) (lf 136351119769646) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101272273) (lf 9372063008604333998182) (lf 15101272273) (lf 15101272273)) (node (lf 3162371) (lf 6936696429023057936404) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 8560181044298291658772) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 13691314252) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570617411) (lf 9372080992216517935150) (lf 5570617411) (lf 5570617411)) (node (lf 134705812644005) (lf 16845471756) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476787339) (lf 3260753) (lf 96768029491236) (lf 11476787339)) (node (lf 1417261) (lf 981902372551442437) (lf 1417261) (lf 1417261)) (node (lf 6107521035) (lf 131953878499386) (lf 6107521035) (lf 6107521035)) (node (lf 109412288176133264657432618) (lf 16845635616) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 132503030833321) (lf 8043618172535514284062) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353741) (lf 126457662455886) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 7305550241306580729868) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1812111373) (lf 981880382318559237) (lf 1812111373) (lf 1812111373)) (node (lf 16711622837) (lf 125355869110316) (lf 16711622837) (lf 16711622837)) (node (lf 14698504347) (lf 9371927891819419615318) (lf 14698504347) (lf 14698504347)) (node (lf 16577781975) (lf 87970459942926) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1089541) (lf 3211559) (lf 10066837526) (lf 1089541)) (node (lf 56628003266595) (lf 13825064965) (lf 56628003266595) (lf 56628003266595)) (node (lf 1026930679425286276) (lf 119858847760436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 1022407285298987028) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 43433863667727) (lf 3539291) (lf 118758396592166) (lf 43433863667727)) (node (lf 97318390243469) (lf 1080987064797626464) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 9372026955618059157562) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 1044959919260631078) (lf 1941613) (lf 1941613))) (node (node (lf 14429708439) (lf 963857190736281630) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 126454441230366) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 9150593980134220103758) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 6936669403027247153164) (lf 811091) (lf 811091))) (node (node (lf 1302559) (lf 837768495663366196) (lf 1302559) (lf 1302559)) (node (lf 94905178115550791936065562) (lf 9372062976718496792620) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101255887) (lf 8855473103149164445786) (lf 15101255887) (lf 15101255887)) (node (lf 1121531563521802424) (lf 7969840194643703595022) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1630343) (lf 3522869) (lf 6936804518712649908250) (lf 1630343)) (node (lf 3825541159) (lf 1144027564110495822) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 9298167918430513791028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 1022413882503069718) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957263) (lf 3309929) (lf 891816085010497596) (lf 5435957263)) (node (lf 26941189316623) (lf 1117019160351539302) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448523) (lf 131955086458956) (lf 14027448523) (lf 14027448523)) (node (lf 15906676941) (lf 16845832248) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563877015) (lf 837764097751072812) (lf 14563877015) (lf 14563877015)) (node (lf 99517816152213) (lf 9298239963929923944478) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 126458467762266) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 103363488743436) (lf 1859795) (lf 1859795))) (node (node (lf 88521357615255) (lf 1080962875541815348) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094074925) (lf 8486421103894734667822) (lf 4094074925) (lf 4094074925)) (node (lf 1144037465285902542) (lf 9372081019704308629600) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 1139548161054703804) (lf 6936651393026784149524) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1384581) (lf 3227973) (lf 90170691190816) (lf 1384581)) (node (lf 15637815465) (lf 15436144742) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 112162668904506) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803241) (lf 1022435873004388378) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14027202705) (lf 3375481) (lf 7969930297422576746566) (lf 14027202705)) (node (lf 1071953480082866318) (lf 1144052852877934716) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 53331750412361) (lf 8855464088253328293964) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 1044959921408114758) (lf 16175194343) (lf 16175194343))) (node (node (lf 102815008776339) (lf 1135001673158066220) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416508055) (lf 8855274919476792344620) (lf 12416508055) (lf 12416508055)) (node (lf 136904298930391) (lf 131956831289446) (lf 136904298930391) (lf 136904298930391)) (node (lf 16443547829) (lf 5682272792713718054926) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805829785) (lf 1026922978548154426) (lf 10805829785) (lf 10805829785)) (node (lf 69823216705567) (lf 8265105211006091182126) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709555343520) (lf 9372081032898448162936) (lf 123709555343520) (lf 123709555343520)) (node (lf 3416479) (lf 87970862596116) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 3227927) (lf 127553281785876) (lf 1597573)) (node (lf 125906229436579) (lf 1026932874152804428) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 8264979113515059462196) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 1130488178395004942) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7453250302387237781643) (lf 3473751) (lf 936838887815757860) (lf 7453250302387237781643)) (node (lf 33538393350157) (lf 1080981565829988357) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 8043744288718243676218) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 1022420480512458788) (lf 1941707) (lf 1941707))) (node (node (lf 810731505810817156) (lf 1089543) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16174686377) (lf 9371783745845017919518) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353681) (lf 139651802185806) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 5682263784414951669772) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 221197) (lf 1035923580733145134) (lf 221197) (lf 221197)) (node (lf 16711622809) (lf 139649520484396) (lf 16711622809) (lf 16711622809)) (node (lf 794715) (lf 9298167937122211463254) (lf 794715) (lf 794715)) (node (lf 66527500640313) (lf 90169483231246) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 565253) (lf 3326247) (lf 127553416003606) (lf 565253)) (node (lf 10847144907794660253702) (lf 981897974504865797) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 56630687948871) (lf 136351522422836) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 1022425976996937748) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96217938927759) (lf 3490145) (lf 103365904662576) (lf 96217938927759)) (node (lf 103915460010125) (lf 1135030260460388448) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697860) (lf 113263388508236) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584194605) (lf 1022420481317765168) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214797335) (lf 1080950781048127518) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 139648580960286) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9298276019115222040654) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 6493974566855176880140) (lf 2023669) (lf 2023669))) (node (node (lf 18144022421519) (lf 12080021509) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126003273486450858) (lf 8043591159733843034158) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101190303) (lf 9372026973210245202010) (lf 15101190303) (lf 15101190303)) (node (lf 2056315) (lf 891790796243058702) (lf 2056315) (lf 2056315)))) (node (node (node (lf 139269) (lf 3359035) (lf 7674692296060883664922) (lf 139269)) (node (lf 7046766629) (lf 14630469637) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 9298185932829023305780) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 15234940950) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288604689) (lf 3457387) (lf 108864268189756) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 1144040758250029158) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730831) (lf 8043744298613848326220) (lf 16040730831) (lf 16040730831)) (node (lf 15906480301) (lf 972880880249536572) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416458905) (lf 11543085061) (lf 12416458905) (lf 12416458905)) (node (lf 134702591025317) (lf 8043564137036567134252) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650839) (lf 139652607492186) (lf 16577650839) (lf 16577650839)) (node (lf 2007157) (lf 8560181039900245147660) (lf 2007157) (lf 2007157))) (node (node (lf 10805829783) (lf 1135006071204577332) (lf 10805829783) (lf 10805829783)) (node (lf 12685107381) (lf 8265069182209072152622) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465017401502) (lf 9298240002412830916708) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 2089087) (lf 6493947549655459119124) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646737) (lf 3211591) (lf 103364830920736) (lf 1646737)) (node (lf 3959791659) (lf 16643981317) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 8412634134196832010298) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 1022407286104293408) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5570256915) (lf 3187075) (lf 127556637229126) (lf 5570256915)) (node (lf 62125695688749) (lf 9297933719155262193694) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553310987325458780586000) (lf 8855473095452583051340) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718439) (lf 1044959922079203408) (lf 17114718439) (lf 17114718439))) (node (node (lf 120409073901723) (lf 810743599364210734) (lf 120409073901723) (lf 120409073901723)) (node (lf 16577257623) (lf 7600977387255553949740) (lf 16577257623) (lf 16577257623)) (node (lf 136904298930377) (lf 136355548954736) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121147495) (lf 7305586271203111387150) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813457) (lf 1116994970222804997) (lf 15100813457) (lf 15100813457)) (node (lf 12685090993) (lf 8855419035764380090414) (lf 12685090993) (lf 12685090993)) (node (lf 1892579) (lf 1022401787203895308) (lf 1892579) (lf 1892579)) (node (lf 3211529) (lf 96766955749396) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597575) (lf 3195163) (lf 720658407912374294) (lf 1597575)) (node (lf 125906229502117) (lf 1080976068271767557) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953832472922519257092) (lf 9371783757939645825076) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 1022420479036063758) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552868493) (lf 3227993) (lf 114360215797796) (lf 112711552868493)) (node (lf 90673421238059478307651596) (lf 1144031962157006934) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504331) (lf 8855419042361449857082) (lf 14698504331) (lf 14698504331)) (node (lf 1958091) (lf 936838890701586468) (lf 1958091) (lf 1958091))) (node (node (lf 47830836387863) (lf 810734803271188510) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959857203) (lf 8855355976573503766558) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966672) (lf 8265123242996786741326) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919390896) (lf 6936642381429482881036) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 270357) (lf 1116988374025961518) (lf 270357) (lf 270357)) (node (lf 136901614280873) (lf 8855419034664868462636) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389402701) (lf 9298239994716249522262) (lf 8389402701) (lf 8389402701)) (node (lf 136905775456473) (lf 7305703364793423233038) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1613957) (lf 3522861) (lf 7674566195271317061658) (lf 1613957)) (node (lf 11745419427) (lf 1035941172919189582) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848774) (lf 8265105214304626065460) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498665) (lf 15234924564) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7600770206283894702214) (lf 3424613) (lf 114361021104176) (lf 7600770206283894702214)) (node (lf 6936768500368374268044) (lf 1080989262411497477) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 8855365009061525962828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389501005) (lf 1044959919931719728) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410069) (lf 1144001175831429150) (lf 3825410069) (lf 3825410069)) (node (lf 31339638464533) (lf 9371927861033094037534) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788998) (lf 125358687682646) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007219) (lf 6936714439023520940044) (lf 2007219) (lf 2007219))) (node (node (lf 34636696870935) (lf 963869285229969460) (lf 34636696870935) (lf 34636696870935)) (node (lf 1126002723126591642) (lf 7527109347266800336942) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14698602655) (lf 8486529217773582450784) (lf 14698602655) (lf 14698602655)) (node (lf 1007675) (lf 9529966606) (lf 1007675) (lf 1007675)))) (node (node (node (lf 79791760605869320014184452) (lf 3506491) (lf 936833390257618970) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 15033475168) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 9371981916323250487348) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 1022407285701640218) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715087) (lf 3441009) (lf 936857579513495614) (lf 10805715087)) (node (lf 97318524510351) (lf 1144046255204073479) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893197967) (lf 8412697194487219961932) (lf 13893197967) (lf 13893197967)) (node (lf 7584211023) (lf 16845865020) (lf 7584211023) (lf 7584211023))) (node (node (lf 1269787) (lf 1026915279751708677) (lf 1269787) (lf 1269787)) (node (lf 6936804533563976614036) (lf 8043591158634331406380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 136354475212896) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566565) (lf 5534689832924518449166) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671579279) (lf 918836583665713157) (lf 10671579279) (lf 10671579279)) (node (lf 139100906021037) (lf 119858445107246) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510288929) (lf 9372081021903331885156) (lf 6510288929) (lf 6510288929)) (node (lf 1720444884832075838) (lf 7969687075554907602964) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 7379454317793767374980) (lf 3342663) (lf 7969885240535582031904) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 16912449541) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 113262180548666) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 1022420480244023328) (lf 893027) (lf 893027))) (node (node (lf 14161191059) (lf 3416479) (lf 127557845188696) (lf 14161191059)) (node (lf 11216124826914795094032) (lf 9297942726354516951070) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573325) (lf 9372026965513663807564) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718383) (lf 15235481688) (lf 17114718383) (lf 17114718383))) (node (node (lf 981871590588432522) (lf 918829990421299246) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1107986675349635222) (lf 8265060173910305767468) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1117015867454570648) (lf 139654620758136) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7986798679) (lf 7305604285601620901902) (lf 7986798679) (lf 7986798679))) (node (node (lf 2885984291) (lf 1135009369739460666) (lf 2885984291) (lf 2885984291)) (node (lf 103366442483872) (lf 8855446057362144362542) (lf 103366442483872) (lf 103366442483872)) (node (lf 57731139018789) (lf 1022420478901846028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326217) (lf 7969840197942238478356) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p35751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ac3fdc05f0ff6228293fcd4d1ab216642878ccaa4f749ec3fc527d913e49ee476888ca4f33bec353803f007212ec7748e0f0952285a93bc04905e549d63a0869d0e72198c38d83f70f5949ce071807ea4e308ac1bf418382b601fa0c0c183004206028b4c7c51b5645a42cb8dc2a2d31f146d58ac7158a45a42cd8cf2a2d31d04353869d0e72143c38f8719097a09bc33680e700fe15e40fa9168a4df0c6418b807ea4db09dc1e583aca4d70c14934c6f505dd497e1d6925f0b15499e2958419089949961c1837b020205340985263a49a164435685330a620a0413e802ca4c30cd419991fea2eb1f0c8ba525f90c221a4457523b8f861e2437b87e4912b48ec3f2488391ea2252347c6df09da1a3c44184c6a4bb22e444451118dba1df4888525b82b609b492cc0ef00fd495e43488609197238c46551cb8d1e472c42e4907920e215c3edc7bb0fb61cb41d45255a2b623ea929c70905ea0baa3e8c3db0fa1473e2f991cea4a31dec37187d8a49f038405f524d8d461d3c2c8524b850a47ca924c4370c41491e14291298f8e0f6c89452458d8e1f3a921c32d2391490628084e6a407124425b514d88f201fa882c7c722060ef48828333066a480a3e8c7c70fa21f4c39f914ca47f1fec02f51038f8e1aac144828b22052146476885091ab1f1c1ed87d29107235447f888290ab22c442a523d8c5e19da3f9c7f3107148ee3a383b6a4731b743ec52378dea1c7a91ac8d70d1d486624c9218a4671bd417548fd8dea1ab23f7c7ef11f948c6276870ca45f0cb48ec522d8fe623ec3e5522b850a1ab290bd2171129229648488a48fbf1eec3ef52298f8e0a2c0bd83bca44f01dc912c07b03f1488e225907ea4431ba43ef48b78de6465a3f8c7f1116d44763e3911ca43f04040bf5113851605cc8f9457f8f8e444a2bdc57b00f615fa90ec7c7077d486e3c9812f0705486637986aca42f23d44865215a3ae484e3dd877b0dc61f6a313c5f30c4d48462fb86f908961e3c31b520f892247aa906c26504be1852905c5f70bf6091a888d1110fb1234e3f988d30d1d48261858404915b1fc4456520791fe229a901c49f2405481604a817924071274016520184fe44aa8ffc497092600b228fc51f114d47f6014817ea3f71f1c1ed91eea3f318ec31151f7a3aa24328fac5f90bf600b28f9c7c7065a0efa8f8c77d0fb147be36987d2a3db23f447f88dca3a7442446d48418d6e474c38488411212236a8f5c6d7232d47a636e91e78f761f6a8f2c5f50ed61b3430a51e3a0f2402c0cd8f52a3c302ec8efc28505dd477617b870ca3b707cc20351d98f2604bc1be51d7a386241a8eac8f51191474e13a82f705ad443e887868ea3a30f948b751cf886e189a8e6c8cb11c6225a8dec7e1237a0b5a8e5c8e311ad4726350869d076d471e18982c0a2a345443f051c582ca454a3ecc7bb0fb1470e48488faa383238c42151bf8f7609e41f682db0fc246f642188e3121d46ee06280c3004201cc09851b98f0e0e543d851b78716017c42987fb91b21fea8dac3310eaa04141be51b38822113a8d8c04d0c560b8c1234369807a097c100822486bf0d7c39f8368814300e415980a0a35f03fc07e8754a35b0c9c1db51ab8f2604c28d4c32506f9440601d8769023541fe3c89100a0fb41f483f845b210541f622e846720f9469e01d815300fd4696100822304421dbc1b151a38402088a8d0c04f082e1244226519f809a09ec13e8246a33b1b3c364867489bb137420b844ca33346648cd845308a2134c20884b6a33711b423784b6a333137433951978f8e09fc35651958df2464e24886ac822703ec089519184b20e228c7c0fb02a6044a8c6c7c522fa028c8c5c27b0dae462624a86aca30f11bc2698520a30b013c239807ea30742243829084a3030adc8be517fa2fa028c36b82c0a2fb00e4050482b91f220aa43ac8f710e945ee3e1878122e945e6285807ea2ef0ec40e6885990b223fc41051758dfe1f928b9c3eb015e07228b8c0e7014545be3e086cd0ed61f3a8b6c3a122d70e8c03f51698bde1ebc3d580e907420e8c8b3c47d00fd45960bb9158a2c703e408c51618f760fbc89f91270fc1457e039857ca2bb05c40ba802ca2b7242442b451f8fde242a28cc51900ee147a8acc7c704fe0f641dd51218d8644828abc3e107fd455636a83e50589454e3dd83ed0dd609e43ef9151a24e0eb288dc5f10ec61af488d514f865a1f1c1ed87cf229b1a641db514b864e0d9a8a4c5f50c25451e40b88ed100945163c98754a2871f1424a8590a283120c34747d58f821b4c24a87d50e7a164289fc7bb07de05841e48277075944f61ce8362a27711dc3d5513982d20ec289bc32d0ea944d688488b2a2671d94898c7c10fa144be213802ca25b1d8436083d10f9544ae3e39129865a0eda891c7bb225144663dd91230fe623ec88c88590fde242c894c7dd0fbe1c9433e87caa2330eac3939118a24f242c892c8ff10b1448e3dd8857120e0eac39687dca243026c150511f863e0ea288ec32d050a0eda88dc20f0c0d44661d686850f95445e23c8678a22b200447b888aa2270cb41dc51118d1e242c887c8ff11a94436208846d0ece10ba885c7bd02d20eb2884c909120d441e3f88910a20b16443a983bca20716442988533005944062fb86fb048a18da339c41708a919c6338807d0ce5) (ReplayFast.packedGroup 6 0x141c22652ad8f023bca426c84d107b238c41e52ab8e7e1eb2954c03b007a4a9e84a9003067e4312952c039007e143c260511f84f2447a951c6590f063912421c6eb007e1edc13c831f0752217443088e310d2210c48992131576196472292a1a38608ac17a82d6a53f3fbc79e818f2085472e37985070e3d470e32c90d18dde1c6a483c7cb2386241a866d0cd21a1221e4718886a19b17fc8664a2b93563ce40c7903a9357061c0cd8f2e89471ae42f887610f7200e401f8a03239626ac13c831f0752120442b89091176180425184bf145548b69168856a42b1ee490a87caa397280c4d58279063e0ea437391caa53b244c909529b86163aca94cc34311832304471884ca52300e401e830504f60b0a93dc8bf11ea20ea4e4c769139145c61898eb2a2d71a8438f49c9807600f419289c8a2d3092c75743bf85be0efa780c6f30a0e1c6277dc6f5050a0bca779c6f10fc93b3e1ca837a9d670e542034ea5807200f438d86a10585391637786349c831e142b787aa9c2f1bd4185871a952b0e543c387ac8f6f17d43db48c9919223d444249f1872a0cb41bd47b78ece198c30946a78f6e00e401f86a7097e2a043e289f0946b238c46049f19416166452c49c9872a0d92400c04111ee2004059489f8dc618823fcc8ed0ff2017a27cc4f924f6017a3dbce170e721d044f88a950cde1a74759871f139245a451a8e490cb218e42fe87b70e9a1c0c3ca8efb1d1e036444f87a91d9e050c18c807f0aea053c0aa8e591c82010c0198e451de6116c780831304523a9412a91b69057017c41582109e031d7c35c85f106ca0d8c10483c10c061f2c774c8bf11ea2402722c45100560c2c3a68741048e0dfa44fcefb0e721d047248e8f01b21e547808467028a178c27c888d11da227c2b54e178e721d044f88a950cde1a74759871f146a392432c87030f2a130c77d8e8f01b2385c3d78f01028a178c7228453252203848b54e459df63c0423384c30e961d0429b8569113e23b444684fb1c8a4a442ad80e1029a01fa722c4a1089e46cc0128ee9095245c47074e179c2e15d403f80e10a924a4270bc4c30f8a1f0c229929101c201fc2bc85ce9c27391470b85550362384a722c1b7036615547224e4999e630643d74e1b9cba386c2aa81bd1c914a3e44d881391ee204a62bc57900fd30660ab8c56946b1a743538049009e139c60c87a9251e4a4451a48e591fe239439a52919df63bcc2628e26946b1d2c025804f0e82156c51a8f010a763bca947c04b1cb13ace4e48a9513e24a443a08739251e1ebc38b866f22d63c04761874b0e821aa434e804b009201340278e591c4e3acc1768ef30ab60b3c29d898ca52f2274406c8f910194a464f889c9152a4a3c07480ed0a2e144c948529596ce4a4e1e38b74a52317f47808e8f1c1e10cc77484ad0bbe3322947c7170bfa1e543d4928f018e03b428b85090a264a4421992930a923bca949c0471d9e3b0c7748e8f04b200dc22c8143236d4a362ca928ca5231f143e185cea51f1ea43378c1900fe05640aa8e8f033e3902946c599199149e60798122a2d32a5433789f10d3a45a438f839524f1164e6aa8d610b26334a945c5792513145c03f52798e821ce43d7874d0e824a24945927900fd4a2e0768406a5131d343a09287809601341c152858ec6239e47a88e70e694a0e476889ea4ff23dc4005169a2d21d0439c9271872a1eba8e6c77f0a7e473431051698f86360454a87a90cde27c48b4857924e230660268c18a4e333cc03f80e71d1e068c7075169952a1ea432c89f122d2372493f814f0ef61b8c3e38cab05ea1edc3a6874106260c2c5d28c0304ee0fb493891bca4ff2adc9375169952a1d043a687a916da45a293cc14f06f945a64f88a950e2e19bc6798efb0bc23a3a679c15918af03ac03f4c198e9a1d041bd4b6d809601341bf4b6187960f1c4a34a958e721d0451ec3950f5927264f887490e821a7439c8b611392198c38d87190c261eb430a826d01de00fc03f801d04da0e741898220939327c434e8c57139209b4337871a93e31d0434e87390cda1c6423d87aa9393315c5b08a3d13e245a43e38edf063227224f8cc5716c228f4354869d0f8e1c7c6798edf139203a4162839d13e22a5460c49f1878e2db24e4c39d139245b44f783c7138927264f883c7139133ce3e28dab158a2b1c03f85170a26370c2c98cf2a4eb03b403f4c5796c228f43a087390f5a19bc3368c56a2d32b14563926e98af3b7c62b83c522d1315e34e87c713e227bc9418c5700fd45a63a6869d0e722db41b1803b079a2b1c03f926f18af1c7c076840896db0f3462b4b61947a1d343a087c70e722db43318edf07461ebc767815902aa0d8c720833d18ae306420483cb06262d825b6c7410e721eac0ad87ac952b0f445b64a3d8e821ce41ca87af152a28f40ac8e8e947b2a5439c8741072a1eb4336866f24ea45a4747927f0d4e1a7438f8efb24f203ac03f918500923bcc2738e27098a28f254ac7390e820e543d686590cda19bc3d7927522d21a74943927f0e3e3bec54a856f25092a5693c86a70d3a4a2403f918500922af454a8ef309ce10dc51e528981ce383c77d86a7097a12ac665527f8f8a49fa943c7390e820e543d7927522d21f142bc928724ff49fc2ca8d4ca50f3bec942c5e11ab14a0e4f889ef24dd20ae41587f6a503)) (q (ReplayFast.packedGroup 6 0x1f0c44a48ff8dd646fa47cc04f233123de3df913891eb1eec96548898be62222479c7bb25390e5e3c28396877f1f1c1df48ed833a26aa475c7bf223d23a60219278913f17cc44f48e38d962b2a470c6cb256123661368c1891a31e148a048c58f7e49b245ec04b2375046e01c811a8c4b17cc31243ad8f7e0eb2300c5f10c0118862f98620842300d41084421806e108220fc037083d108e01b8422824b010c09241238086048a090c0430241043e019810e8163010405840b3808202ca05ac041016908ce0228232846b011411a4231808a08c2212c037084908de02282368877011c21d443d808e10f221cc047087110fe023843e8fbb1eec3ee46238be6188a45cc8ff1179223e48488c48fd723643f5487191b221c2419c8d91065201e46c880690f72364447487991b221ea437c8ed10dd20c64768830902f23b440b486991da21e2427c869109d20fe434883e913322e444c48239172208a467c8e3246922fe47188e0916323d4479484b91ea212a433c8f5117d14a6433852890e7219c43948a390ce2342449c86711452246433889090ff219c43f486d9162233a432c8b110c9211e4588846906b22c441a47e991f21fa2431c8f910d9207e47c881e8fcf23dc3f3482d91ee218a3ffc8f710591cd647587348ffb23a439a4529912614a202fc7ff00bd1fde3fe805e8feb1fdc02f47ed8fea017a007c7ed001d1fae3f5800e8fd31fa4007515187da1bac3dd816504f24542430c86110d2244c8f351f98db617cc8fc52d187de05a41d587330f760eb4346872d0d12479c453c90b11fe229c2c552218f7648821d4c7bf07510ec63df83b087571efc1d543af8f7e0eba2c5c7bd0b15180e2f886028c0b17c430246078be2181a95dc049257542ae36590aaa36f17e48db52ad8f864ab2779c7c31de5493e024924e9c8b17dc7224ad58d922b52952c6c925491a9e3e086a6a4cf013c933526b84f649aa922c7c1248946ae02591aaa36309848d840a181ce0282906c5f5241946ce02791b2a3c31c048f051ef8f8247ba967c6e923e146b63e391ac89bb013c26e51a384be468a8c7c03b231d044e01d8112a59b021c8c04247809a091a228c04f08a111560278454889f013c227444d809e1132229c04f08a519ce02786728fcb1f0c3f24223807a088a2c8c7c50b21029601c80a4814700e4051441b8bf2106a08cc03b0231045601d81148183012406040c58092031231bc5f70c6d458e01d91628263012c09840c38092030a05ec049017902fe02480be814f00e405341178076045a95fc03b023518562fa86148c3317d430c46358bee18d2319c5f70c65088601e8220845300f41144225807a0892113c03d044d10b601f842c885700fc2154431807e10c2217c03f085d10ce01f8432876f1f1c1db43b98f8e0ee21ddc7c707750ef63e383bca25b1ee489646178bea185a30dc5f50c351f4e3e087d28f9f1f043e747cd8f821f32948c049257d1ede36287b6a49b1b2c948520b8f8a4932886c04d24150a5e01f910c85270a5c1498f44a5970fc494e52c9815e10dc7e14f9f886e3e7a3f3c7e7001d024605e808f01221ab2963c4510bf210643aa52c58d4a0a2c1448755258714b4297802ca58341dc883d0d90bc6436a444c6e30c451f863dd86e909921f848838888a57f038c26892baa57b1cec3a187aaa577024405f52a38bee091495152b98ece198c3d552af8d7a083c14d52a9865a486a94ec6e70ef61f8289dc5f10be6374a855c31515591ed67df82cf21550e5e1cb812906fd184e3b3913b0c251ece3d987370f6948b662b85eea36f11c423b841a98af15dc62b4b6196c2334a8cfc14f029a1eba8a0c5750ab5401e94380270202091c1c150059eca401c26290049d9f074c2f74ea58032006c0bf4b618b36355256ac6f30a021c7a556c6f30a121c7a4c9c787072e049c1be406193920182251c86110d24a72030c061002201ac03684a306161bd438f8aad25220e544c94aad86161bd414282ef065a1e1c1ca91f306fa101c0e781f90a0e02fa251c9c90d4e2a04957803f0f6e2b5495684a312ee27144d789db0d721d7c501c279124527ce3c38ece92470fb455644a38d4e2a049578ad51246128a4c9c3e90801248e1ca828f07d24aa2421c20f2135128e01c803d00de128c4a0831305861e1c1ca91c30d42467c203871f06f61cfc3d785ed0b46264a251d2ad255e00e401e806f0946248c1f683eb12e624f43c3839506260b0c75991c3233e210a491d2ad007200f4037894d14060c4c1618787072a0fc48e1919f080e248c421c1d70701128e95692af0946210c4f94ad5807200f41e08acb16c226bc1e8894c95970c4c1644aad8dd6241e3dc890690af04fc8db47f38fe6215a4f9c7610f7200fc3db8941129a258488f86b92459210e9578039007a0c4c16191c304e61a84352871f1086168c4c9850f11af16944bf48438f0e1ee401f87b711ae210c4f748d78dd61ee42f886b9159627cc88f85a310ba2ab4471850f0a0e235c50d9141147d2b2e35c87612429128e01f87b7159625cc1898ea5238618e42518ad4a55f0184037801500e2005c03692aea56f17c445d88490c060d0c31c83850f594ad63af86b90f971ee43e552b38bee4a8a958c31304fe0b0a957c787072a0cb4767837d2416091c32c86ef0e321ecc319854f0afa) (q (ReplayFast.packedGroup 6 0x5186337806100fd517e08181050f3f1e8c3cf8754a8bb46bca26545b820a040c3aa5459810a03748be80a3280e02f4a2bc4910e0250ca404c87f1011515637d82eaa8a703cc08754518d221a7c25d44c189821a5c25c544f86660a241de544d82a20452a25c61f0465464e217842b0d9e464aa24c8130ffe048411881af059602f2a23c6990d5612f2a22c355022d182623c86c90c11510e3628676a8831dbc30d519d88e618bc8ce9193089d207643f881ca87f103420f543d81de148aa1dc0730b0550e60748520a86f04840058230a86b1a4434f84bca8671b5c9b5543190e62042210c63b084120060418800a85f0c949fc542d8f221bec1228634a8571a5c35582c0a8531b549c15427896212d4356438184aa00d40218139247d0de61c0874706f1509626a80c08c1318242165423820e1d52a10c6f90f2218d2a0fc3250ea95076102822486bb09ac01391af06ba506e3078224a83303ec08a436d86e60db43aa541786ea1d52a0ac611085d504e26985550899504604380a2a81f024c0bf540d866200b2a05c78b0fc94fae9f58804a81318342175407810a037405f47dba212456c3ed47298f7e1ca4a02c8cf10ba243c3ed47298e521cc4a01d1e72803449c1d453ff811203a405153fd84ce08929fdc26904454fe63c3837aa29b00fc8a6400da47e017c40c887f024a003421c44f988ce178c06c84f8a7ef22c43cd53f58a4e35529f9c7790ac214fa9f8c72d07514fbe07a8120a0e303340659070a7db020c0594f8781b2033c7c353eb902e04829f4c7910c6d21b63758279120d19463fb886d0ca14f9e2938d56a7cb35fc3ae8c3a913f1dec90991f7113d469623691a4a7c722c448653e183fa08429efc2af04454f7671e83411d414f6e21784b6a7b300fc01c84baa7af0fac13c917310b20eb29eac7c7065a45129e9c155257d4f460ac857d00ee07e292fd25f05dd4f3e07280a6a79b037c06153cb810e05fa9e4c08d02fd4f1e37591e6a78b09144f84f89837a3e229e1c76d07ba0c9c3e7869907794f06196837ca77f095c91f53bd87b615fa9ddc28522ea1d1c90e53a3865a4e8c9d253b98d421f929d9d23f27654ede3758bfea76b1dd43ee53b39142159a9d8c6d507be1f3a9d7c78726b54eb61228382a757040409853a9a00e091c011817ea74f09d416c52df871e4b7a9d2c78d0fc94e8e350921ca21709e488553a18daa1f3a9acc78726b14e7e0398114a73b1b549cdc3e50f9d45de3759176a7331be43c7844b0c654e5e23f867aa72b083c3b18602a7270fc43ee539187de1f7c3ee86890e5a0ec29c6c3f127194e3e1e388eaa71b1bac3ef52df864a4b7a9c5c38d27130f5c201538787b24cd29c2c39508054e0e3b687cea39318e4301489587b6472444a87cea7031e741c2837ca6ff1e348ba537d872a1d943d7537b8eee239a9bcc1e722e54dde3b6937587c61f3a9b9c32f048d23de1f5827911ed4dc61e692b4a6df0c941c78360a6db09ec177536b84f61ab29b4c4890dda1332971c76f25c54d7e2b7935ea6cf1e3c3aa53658d9e4d8e3b79148a6c30214016535f8f0a4d6a9aec78126b71da49acc39d0f5d4d5e10f8614a6ab1b045c853538f1e18d28ddc6ed23754d4614583baa69f18e431a534d850a4caa16cc0af0dda0b629a5c7591aed4d2603e80790b0944f63b4913c8993122405786ed0991318e9a48c63078a32b29a4c3d3079a306a9a3c07500f207e244ac6910d3222528e4c7370e7e47243f2534580e6148a9a1c16107554d0615c86aca67f087c99ec6d10c354cee367842ea6730c7c1d753378e021ab299ac27f076d4cce1938754818b023c062533184fe4caa997c08922f94cb610a82c0a6570f5c8d653298eaa4c9e20a842aa64b449c3ee53238c724c8621a8632a63f475c3e5531d8eca1e0c32a86cd22de49b430a83e507c60e8498dc20504414c66208844ca62f1f2c92a83aaa62b1bdc3c4847108fe18ca989c6f70f1218dc31982650cf54c460d8902ea61f421484084c51f1d4c3608091aaa617107c439805ea6131b34983c76b0f994c1604884e6a60724243cc9301911e23ba97fd087210214ec81146138cd2184a97ec6cf08524522472c7bb07de0c7c8f388e512154bee1c28360a5f3023405e52f78eca49b423f87aea5eb1fbc47852f384e219d2978c75b0c7a1e6a466c2710cf122662448527118e2334903925d1132162c26681bd0a85211e42387f6a5df054c08b52ed850a0eda975c3ef10c24b42974c20f23314b9e04680c4a5cb46bc08b42ff8fee211c17f52e3843e0d82970c25d049e2222401c7e910054b7e3b48362a5bb204c3f652db811a02fa96cc309060e01fa96bc31f07614b5636987cca5a70f6c8b752cb81c6030a95bc88711554ac636987cea53b03b40fc528b8a92160a93ccf8f03723de2936c7650f5949961378674a4c70c44186807e86031fdc4238300a4bf037c03f524984de48d63b38674a39b15843cc51bf84f20ec2442c885110614fa8dec0e1018546ee13a88cea34b104422851998ec64ada8c6c7c524c545fe3df925ea2231eec888468f89061a3a8bbc7bb237945063df91768123012404850078662401a70dc5f32399384e7098e1aa2731454945511fa50e4992420c2f71081306601e91a4959700e48c649ab807245fa309c5f50c2524263bf9248912b) (ReplayFast.packedGroup 6 0x1cec026836923ea0d8c1b7810aaa5f037404280bcaa5b399c0c48dfeaa5700f401c82c6aa471a943a885f50bf61cec16282c1138e548aa94c02102294ff62fa85fb27f9549e08a8362aa4b11dc2175521aa420d8aa91c363044954861be8c61829203e408a4c5d98c2317271ad5211c6a0cec7175521867a0cfc74b551f84ae09447484e9b806e00d474d551daa3a06740c58e2aaa3b38d40c38e66aa37034406c8e04aa27544c6ff819b1c69544e0ce9512aa33006403180a2aa2f0d547e35515810a0302a89c1a11be53abea898ebf049a3abaa89c25b04a23a9aa76c47129d9544674381871cd938a671b853b1c51543e467885d075d4bee35892faaa1b054495f550b9ad218ec6b8550999a2333431e8ccaa51f048c9478564aa0f03ec08c4c618c763182a82c0c9247d540e0898065138d3f1e2fa85fb1f8d3716a818dbf0c8e3712a81c63d0c823702424d15b1091540601080a29d0717fc74154ff826e048aa7ec0d7060153ee02380431ca153e60518021022d53de2fa85f71a8218f469f54f58e861d3c2fb85f90ab6134c22754f39e063bfc3cb8ecca9e317d42fd826b044953be2fa85f9085d53b62fb85f90a921142a75c47508592db63a1875116d9271e01d89c6a9d3054c95f541780be21cc212541388ea03a42598522a6af242c89283aa89470fb425188eaa58f3a2c0c6819f108e39c471e806502252bae0cf81a31be5211e0c68aea904f1fe441342fd908e0bf291ec0e90a3505c60ba817123e93f1e13482249f8339f473b833f1c59389e182871a95d739c40cf81a31c7a38244e3c0fb010e47d24ddc5f50bee268603d80790ce921c6077852090a31b743ba91e68ff71dbc9ab455988e61562022c043008a3de2318c7fb0ac9153e3fb885523210a5e348869905dd015619f8f6c80a70f5c2bf4045808a3e6c0238fc300a60dbc7d480550ed20a5c7e3854f08e618c22a7c76f0ed201147cd80471f8615643184297829e153c238858080ab01147cd836f1f52014c0238fc322c63db44288fc7029e153c2388581052e1d9c3d18fc106d201547e44851a2c63db40228f9b06de3ea402980451f3626ec19f8f9706d2183c3b386319f921e5c53d455984ca48f22a9c411085d0dd643888a080ab3e5c19f85ff138d014e0228f9b008e3f0c7138053029e153c238858100960ddc1ba836f0f5a18bc9634053808a3e6c029836f1f51014e1c280531f1e052c0228f9b008e3f0c7138e2506ee0dd48da80550262014c0eb8f8e80ab154c2ac875480a701147cd80471f86389c71280530aa61564a0b40539f8e504c0228f9b008e3f0c028805300aa2984a74862f0c623f241b782451f7e48ec7d4879707162684575885107e2209e41381eca9d301147cd80471f86389c71294e906ee0dd41b791b50eaa04c420c85b708a953a603d845108320ddca0b46318c5e18c43d55413808a3e6c0238fc31c4e38942f18fc508de134ca09855508a610643189416a9cf080411054e581ce45f29f9c52727e5538e19694e18f220df2a6fc22506d209ac31a54dd86660a241db54db8c3609ac8a454d98dae0b1a9a8c17b26a1535e0aa8112a8ef1d6ca3b54d58f021f92a69c6c90a26534607284bca99f1b24a66c50109ce516425e54cb81be4be2a64c7150e221ab2a63c72107fa1ecaa62d16d00fe19bc3d9546ba8d623ba9d8c7652761530e37786590e31472639082092391530635c863d245152fe363938387ba4e0aa5ec78706f952ee36387d2a9734c7c3ec54b7a96e1ecc2bb85790e4749bc390c7230d221c82a5bc5170bce14548b687b2a96b1b242878718921317cc48448d58d8e2352a59c6f1274952c60a58130a95f1d4c2c69103243944de8fa9136a95b1d9496a53038dbe17cc3209302a957191c3cc54a98eca453aa53c177077146562fb9194a94b0f0489554a38cb22a5289bc7c7226d528613f83d92255087e3b7821f293f0f841b0549d848e0dea478c8f10c05526e3cc93010c4152663cd94979162237aa4ac6c70f99524e32986ef0e311ff646787fca9230ff43d7548f84d608a2a46c4790865522e21b92cf121e221c26354898dfa1f92a43c7c30f1a507aa42c6dd0d6a13d4383548384ee0ea2a40c6d326ed51be31c946385ea1c229acc7910ea94bee36e87750c8e518c8f3520385820b1c18880a296b313fc901498993124ad41e083d5079a2d62914c90f121a28d445886030f36082497d4b5996aa48045e049898b461acc36e8b590b3a16945f18be117822f7c5e483cd28d21f2c5da87570e4a1d645f387870d9e12544c38989073a4d642bc94710f5a19ac8a68511097a027c2d68b5522c22bea897d46f121d2d663598b5907821f2c3b083d717692d66359859d0b4a2d643e587570ec22ed41938be31312261c5ef8bc9220a05e491486cf28fe087c10b912f290151fe193947ea903125491484bf096e03a48be4b598b3a0f541e98bb5290248045ac5481864e1dbc4c4898716aa2f7c10f910502f251fe8a5836102a60452a3ec21f0da20b02a3dc39d0f654fde9fb890ca8f3191c30188f10f3551de323860091e322e447854758e0e17743cc54738c7246e2a38c6cf096e12fc8a480e90cd619a403f546f917e1c22a36c787071e46a2a35d1090fb151a63b083c70f95519e8e987d8a8cb05542be53578da24d5aa31d1d30e0d)))) (q (q (ReplayFast.packedGroup 6 0x22cea2e8d811c3635542d08cd3092a417c2c8815f04262cd40f285d71a2a23f46bc84f10bca22d4459912522124e3491c925127222fa43b987751ae6324c9e28d7c91fb345470d8d55092a1f141098b3529a61b240fc807b02b205440a58acb010e024c04684bd1e2653d447e8be89597345459a80bf1e262fa418586f505de1a945654f13815e0fc47dd4acb8f8a1ab478980af17d22b2c1428c9307de40240d48f509e273da47dd81a907e23c4c5658be8a8bb386c6aa82130b7a17049e8945d296634541098d79244a13c487d55d781ca5756043917ca8bb386c6aa85c11a2a1684669849520be16f46a3859104262cd42ee85611afa45ec95692e717d24894833c0af1f89417e70d8d55150a084c59a8a810e8a14ac6a393d128ba36042e08ef31a2a35e4278858d295e324c0b0922520be419c1f5856117d245ec6be522581da4894290545d950a2a04a578213166a324c0b083ef0b1a418a109c1f30426386e2cb95d4842707cc70d8d4b03e607bcaef95e1092a576caeb945d03e6084c2e28d62842707cc24a95db14c6297ca578c89079a14c4299802d0b7e34f439e81ef03e2579c6af87592bd2243c486890b119622fc45887ef2bd64ad43e58d590d824bf45c6807f04261abc30a55eb9abe1d643be8a630c721e6c1c295eb2bda2b54af786e91a1557be31c840115aa0f0468592b5121235643298d5aabdb1b241378717229a12daaf5cd5f0eb2357435986dd0e121f2c17a83c1080157a62df8d3d259e170c68555e7892a576c3a2873d24e157761ca837ca8e31acca34545d8f8a07ccaf084952bb61d3c3a2873d28ba07bcaeb87530b7e004400c817503b217142e194af1a7a32246858d630efa0f3437495e3171a1b04af28d5f2bba52e43b0875f186235641ce83650c2251c2af2c7592971578e04e8281012d575eaf084952bad57862d28cc8abaf16fc2be807100d21cf42e285c3295e358c2be847700e201a42bd8d3d1a161df42d286e91992575ca3886af1ab21d7ca5c83cd1911577e0f98d609c3716842d18d551c36334a9c0c6d722fa130270dc4952bb61d143a985250b7e351c5428a8103e607bc0f881d70b8a170c6c08d150dd2386c9c0807f24ce577c138837cabbf1df43a2852503ca57746be8561259e243448888830fe214fc2f2843709e235cc6bc86ef0c654e063be87450ea62a140f781f100fa577c6bc86c90a1a12dc214914d1ad657746be85610eb64b3c48688b12701577e374877d03ca48e4278890f1222232c3f885e50ac235f4aee86390cbe24246b955dd8e8a1cf43d54e1b9a8e15742be95d708e211fc34886c90d9e18cc6bc8d6b1ae610dc31d8e1aabb7074c2c855d9886e18f470d55d78afa11ec23b84b6abab16746b051aba35604143aa48a18aaa04c22b4d23f114215a2a11c6c50c2904260849422aba71e542c255d18d9e1852ae7c2a90d59573640c8124ab9707f411855c9a84e028aae3c03708c248faae2c47100fd570e0419562ab831e843d391aeab7f0704ab155bd83ae07e2addc4e303b2501aadcc4b30145551619f9544ab6f05642c242c99032048215fc2bf0d320b22adac1252b67207421e55b180525052ad7c7910ced56b619b810eab574faca9655a982b2136a9acc027048e0cc49ac55a78c2219daad2c1d128b1568e010917cab430dd42b2559f88f210baacec15b0f5211fc2c0559b81ca028aaccc0e522f9565e208846d08555656259851aab2711dc2be559184e201faac7c13904ba04841c5958d90aa206aac5c1cf2755562604080c90165561e33186c50e355616a2d8130ab07077ca2c5581894e107a49fc08501ba028a49ec93f127a01faabfc47b0bda160aabec0871355550e07d9542aaf7004c00d807eaaf3004400c807ea203440408a4357a35e04521a3c357068e1d52aadc1dd2ab555de03980770b0955d623d80ed0a3555ce209842ca20344048d75571808e1034985556f868e08921acc2710ced0d2608b834906b21d52ab6c35125dd55ae1a8918eaad3022404586acaab71534aad55678c2210b2a0ac4792829559616a80b0a9cf097ca735563898a02caab0c1bd059e02c2aafc1bd27d95576206861f0875556e0a793aaaab303748be44db8072039403f44d189a2136c356555788b2103421c9429883e218c43b528d8eb21f2a1f3c3e72851164e94685929e031b1478045938b26352c2cf8cc6a51b4a342c94b6196c255562ce85a5198d0b7e16f82e50d59554e0ee93aaaaa314ec091554f80f201ec31786788c1f183c1b4554d829e153409847f78fee21541c4554b906a08d2aa4c07700ea10bc0158224a77f00d409d804308d64efa082c551020a04c2aa3c4df2575551612a8388aa87055408a515f80ee457aaa0c247004602f2a9fc27104d21852a9ec4e325b5000e43c923f000610e2413c0d7104d54ee290851b0d9212faa9cc46d09c64c628b3c0ef22cd54de170824700460302a99c03708c648faa96c08301613c5e1ac94e891db23b478b818b1e3d3b16a9681a1031637da463c53b1ca922e645c88c69d2b02348fa4e358d4a54ca719ce351d2a3b141a08e32aa6b032c710539b8daa1cec9cd5533858e4ff4162551f8c82359267cc13501e6048262ac63b19f1314e31e8d6e98a317d42fb8c5118aa19046295169aa3e45a475055318d4a54ac3a787510bea) (ReplayFast.packedGroup 6 0x528464445898b123584af58b8d0d7a1a069848d588b131acc6ae85890cff52cc6b145898d7235643608b8d0d663574115867d29423224af88d5f0eea1d6410f8c31063e0f1caf983ef07da2cac5f0824524d6356c05d8d0b0fb21a0433f867d0d0a243c486890b1196239c8928627075e10dc2c48d3d0b7e352aaf9c67d0d0a500a10fc325071a087aaf8c6632bdf1d9c54a55eb8d5e1a361f287d2899b02bc37683f123ce243c8e0888705b61a3426655e988fe16120c1c26d0305579e133822086eb04ec206853b08460dd42b34f1782a63c5aae8c42b2ba210baaefc46701b61fb2aeec0e9014d573623784d308a5569e23c95a69e2f3c5c1ab400d810a501c38080bc80071e5c1c54001808e14ec006800300025732adcc04302761fe29b1c22126c6088aad0c7670c29534e317844ea99f038c26c949f83be4b6aa2ec70109cd50ee07395d4a7d7038497c5115a22a13da9ebc6910d420b02209c41308554cce07180c0a2cf09bc8b35313812a024c356527581de09bc38b831aa44b03b4291519781d256e28c9c32900593ebe071851a9f5b1bcc2488fab8d921ab27cfc17900593e060a592749eff568420f4f738f8e4cca7b4c0e101213d9e192949e9ecb1cf43a287ae9e1b11bc2274acbaabe03d49f542f180ee50ea174c2f10d420ba252fc655285922d624a86d32bb61cf43e74427a35a1db434c87ce838f09ec18182970589071610981e51c36071c6a58b2b1ac2578424a8ee1084e358c0e28be107e222d46858f0b25ce02bc0af8f65035206ac78693d71f5603940438c8907b245f245ac213038e386c6a58d61038a2f842138d630dd62cac1f895e1092a3b843e285bb1a7a417c565877d1aba1acc80581930356454caf28c891abe12e619681c98f0e57720e2c213038e386c6a58d61038a578424a8a5f14c63da40a581c71ac2084c70d8d4b084e358caf0849514c607140e488b50bae3d9c25c4f69a44e4d1c0fc84db25b203b414b84bc9ecf489c9a383fd02ae0a5c0fc84db01da12f225cc793092a489c1bc837d048a0cb445984b9089e05642ad48b5892a298c3a987450a5614c482f84b902ae0df20e4c701092a1f142dd8d3d27a2417c565877d1aba1b7491c890f1196072417883fd06f1072611582451ab6188c8fc86390c8235646af8767237107162138d632bc212543e28b2b244e079405480df03f205640a581571ece1c0405c8f6902be54f42dd8d3d15961df46ae86dd2472243c48888cb104641fc0e481c51ab60de41f7822b1912189c29d88b49ed312543e2920b0b22516426c85312702511c8c94f67a5b63c2e2c8852b0bad109eaf08495084e1644785937f17c13c2e2e08d0b092a16f482f93d11a7a3b845959227059602bc9738f691e163d7c29d8f672476114a785cb2b092a3b842de93d120be170468582cb25ce3da4057815f0f8a297c53181e5035206ac9eb8c8902f605e48fa8f7329a61b2437886ad232e0ed48be8f0a9ee72cac68580af1a7a297c53192271aba48947bf8f0b1ee65374072853b005a4e042088fac9eff342c69e83fb07b248ec5c68d5b08a60bdc7cf4f69815e057c0f28f6903564f5c7d7878d19120fe41d9837c884f57842e08d0b092a16f49e88d3d1dc2297c5318b2b0a62163425c80731efe10dc9898d5b084e2f8406180af1ed2064c7c04f7fabc212545318531097201cc91385c124ce16343a28d0b1dc22cac7bf917517c13dfe16580af01863dfc0c98f66a62712545318531097201cc2c685c11a1616f482f8d3d1dc2297c595853b086e356c2138be1018602bc9894427a44e499c3a2849522f63bcc9128426a6273d7c0c98f6e9ecb0fc40578f64884f1bdc3c485f70f8a18dc98986330d9e12dc25e86ad084e1834072808922fa081c8c68109005912d63e284b5010e482cab454338cb21eca9c0d381096d12e6913934703f2136c07684b895971404565533b8f26156a25cc4b9267612f29e2c32d2bb93e767ce81c89597534c3648acb03f212dc9c8c5f90bea01ec2175135a47244d42f2506781be4b6a82fc14b20130414aa98590838f168c0e34f9d904624427a8c74506f93c4e1c691a89dc3054408a941901fe1642459c025005214c40be8590875713c483341c79c3635542d08cd3092a084c82f859102be51746c088b30aba17741d585bb1b0234543748b3503ca1e4c7708d7d0eea1f644858911224a208c7898d7929a607e40a5815706fa071c19683ef19253c4e68a8d81166a1c0c9128f5121c607e41f7814b02ae4f046494ee19a2a2cd41ca8f131af248947708f5181be03940759447097a50d417786d717d22e5405783f105ee3e72789c39529a63b860fc87af029623f639f837c87572cd46a3877d0ac235f41d5938d247249445f48d79254635ca1d5c15f166a07944858911224a208c3c38395038e0fbc6498179065a52c41be41c7838e04741be91a9063a0cb461c8c93078a0eaa459d45d1b02386c6aa8213166a22cc2dd93d111fa2fa41f890e695971b243798501299e12dc208919b08a2524c2a948fd8426386c6aa85a119a6125482f88b30b764f446a3945d1b02164438088fd1af21b24280830b0e3d23f63be85a119a612543e28213166a48e44859125116a324c1f7913f1dc250cc5ca48b582f20cb49c3817b25da0a14a2683fb202a0bbc0d495591eb5)) (q (ReplayFast.packedGroup 6 0x5ba637985010e3954ee905953b0b2139163c88e44ad771404b5d96d8adcf097c12356e18dd65b82b72c6dd0d664c7ab71c7c50dea462a980c63d25e24c0444456e18dd22f5a915c6f52455586637a9618adbf11dc2c256dd8f861bfc91556db82f605e48fa569b8ed6186aa9dc5310a665a6c35653d980e200fc01c806b2a764f62b6cc6c90a0259e2b6bc501092212eab6ac47508655b4e11596a4ada3069c7955687abd211fcb4356cf8dee18ca9b5c6d527364daab66c03f007a186a048c0df01214816b24823f24095b2e10082c2ad93143cb63c6c92d8b125425e452f825a14bc08556c38ca650b29bdc5f326f55b063a5874f1f595afe3a1832d23e605cc943816f23e95af63c992c4ad77556427356b9aad20292285c4bd0a1612fab3bd677075d51be37c863284830904a3756b7a3460d92b5ac13106f95ace3b39638ad631cf42c8513782f2163489b456988c615a2b57c7830c655ab624188cead571bb446756a9809a013c31b56a38d560b0a419d6a3132908c61188833103137ae36d8deaad4f080412356a58db619043bb8622ad471b4430b56a18c821ddc3cd569f80e65402b4ed1af02315a6e143828300595a6624f849d232600b410a8360a6df1da49b756978ede4742b4ac22b0c45306660c835ead2714ac3aa5691a9ce0cbc90d568f8e021264356568d810e0612b45c24506f558d6a16963520fd5a2603d968780f219eab42c5ad11655a0e432881a967f059459f534fa38222fc16b870904564d3ab40c22b070a0deab3fc43711322422b3dc6970d560b1aa20c03d00720afa30ad4412cf61852b3ec025005205f2285c50b085d59ee23c842aacf3124425e56778e62233a8c4c6c9231159d63c78e44ace7026c361829eace31b0c467566f82a65062b36c4890b1548c636f92309bd719043844dd79bd6375c31e8de0acd7191c6f254798d6251e2b34d5690145599e2d3817ea407480c04382c6accb0f7c900566381ce029a81cc6910d3e12da7ebcfd7033e40e2b30c6e10e1147f601291fcacbf00a408c565daad25392448c05f112213da81ccfd7032640e27ebcfd7031a3f92b2dc155022d596602784490059595e19691d9255259561318246aca703a4aea53058d421a943559304a8ab0914a2a53ad8f224eb26eac6411ba9594604a80870979593e084817eac9b0b1449f936cac97556496d80e328695926175924f05e5591e199961324395916a7282e8a9b710aca6d8679229148369068246ac87091c1bc56418eee1b6c320862326021e6ab1fc6b7053d58f637284371132189ab1dc615222e186ab1cc61b29b60882b1bc7750efa3512a93c28524394fee04380a4a2970c9ca9380fb22964fec1b15527864e51fc111807904d2549ab1ac27108e619eab19c3132c631b2c38f532d84fa4cb2b17c14d026158b61228791285a0dec31c83850f3551be37d82eb28de18d2b15c6390e1158a614291acac4f03e40985625a85a41fc2399267a4ce13742c8562385ea1c82b10c6b90ebe180a8f5c49523d545e62fb8a6f23e914462889178ac3f09fc160544fac26513ab0ec6472c374fdc428550f8f7e543a897c6dd0d622144323912ea487490c9d252538df650b4122863924a54bf647d868925f94a8695092b2ac3309ec36586aca2ff05a43ef87dd0d121a1c395917eac2f41fca16961588e611328ebd12d23ae4e3245bc6cb093222da7cec6eb015e3e748f356138046009c0bf56118dc21bac6bd560f8fa644c4b06c6910e6e1f92b05c6bb0d7a2de2b04c6bb0d62333aa4cd4990e11581e011827d2405581604d83cf1e7d580e9f18850ac030f4413a82f7225a4abc482c83f12094c7e98f91e6a51314549445343863e0f149a155ff83e61012a41c31f0786520aa8fc6472a3d51863369460a33b09948ce400188ba00027bfc4631efd55c622c95708693054c1a455238d26548aa98c6932a614c0e3bf930289f3051427c52c58f8e4b12347c6b50d1d57f6039941886eb11741ba4003828e000a565c1bd159556fe06795bea6b344349ac55e58eea5792ab0c0832ac1522e374948a90831b844204c1984be30627c0c04b1f013d9e1c68f66ab87033cae15563819e558aaaec4652ab9554609d9550abf7168caf048b3893a22caa9bc0e12a6d50fe22e943eabf304eca29544b84a2512a978c77725e1578e23b8580ab4f09acad354d388e6534a213c3dd084d506e135941aaaff0564abf5575892e578aab7c2692add559e23c9566aa7b17b4aba53e184964f82a3bc6b128ed38d63498e34a927077ca9e544582a65112a17c38f285d24263728908a8131b14a4953df88f25022970c26727bd41c606790709f0f036c7c349f18ef64b82444c77b111123a609a88e882371e1c4f840dd82a2046a006c0dd001955660429558abef0544a0c4045808201122a9c46d0aa5545606e9514a67f11dca7753198ede4cfa353c46d26311a5634a86a6a36711b48d951a3807a468a983c70101760bca8c9c32b23254bf68ad83a8a3a3199497e468dab2e18ca2c4c6af0d1a35642c48b8d0d824c1c6b04589a3a235843598d5d0b1219faafac5c5165516268e88d610d663574189868d1ab21624a508c89079a57d4afb95f30eea57c46af55f787da2f8437a827b05d557d618f821f1861474634691d11ab11a3635786bd0d722e343468d60abd7) (q (ReplayFast.packedGroup 6 0x1b249154353af060d4cbce580584565c92c01c38d23b160063b7876d1ad55ffe06f80bca7ef1dd49fb975297b71b7c3708bdaaa3f036cb804c539ace314c6bb550baa3e542abfecd791afa191c6b557fb9a22344c3238d0caff3190431d8dda8c271d9c37887810c25561e2b7937ca57311c4228525b8d221f92309c6c50cc6561c95c86130e32496c3d657f7898a40cabfac50f0981564623e9590afe71df491c57f1872a1e1c3d7468d8d1a0deabf7c12707260df2bf6c7750fb15fae31c9394afd30f9492257e78eaa1e9c2c257e58046009c0c25437902e20c4a1b57e3810202c2bf0c2b328755f7e3b287ccafbb054408957db901e043abecc0a5014e4fecb3193cf004201cc08b8fd6afaf124428084b6afab02949fd828b07795f4e0108073022d4cde142933691531b2445457d1a3ca539c31a517f87de45fab83c6bd2e0d5d1e2fa9746a4571f1c915518b8f8a462ab23c2892c8d5a3e3e2968ea3131f148c4400384ba000aadfc0832b7d55860669560a8fb0f84a3e53d98efa5e3a952d2a527b14d9e3e293668c4f1dec31356d78d925b5ab5fc6a52d7d4e5635e9394a6fb1e1c9be556f8d8e4dda102c2052add53063af94c0a4531d6c91457cf80ea19ea94cc6bd272a083c94c57cd8d921c6abe5c3c507922d9abd0c4090e3e0e64bd057c98f1e1bbc9cc871b0e3218cc18c84430a355b3e23d851a8ffb17cc3fe48e78f125b3a249c50f097a1304a1a84932b3e52d2454c50f0e3d1a2e45488af11ce495c34583aeabdb1b2438c95ed0e3d5eee03d97baaf8f17dc377871d2ad20c4ca7257c58d9a5b32be1c6530c2d1fce3f99120af8301cc28d57bf8d625ef632394ab292e5ee2bddc0730a395ee636f84f10e0d5ede92b83aeaf6b09e41d452318d6a48c2bd9cba307ce3122bd8cd4b0ac234eabd7c6390ff636aa83ad0c90bc241d2713c6cb0dea389abd6c6f309cd5eae36e8706ace31ba4b3857a98f8a17dc37d918aa51f04ec94756ad8d7e5ab2294c529001d5e9e34f84beaf4b1efc3758279119d52ae3ad94aaa6d71f049b557a38eb61aec30157a187364a229ffc6cb27fd2d8e1e483c516c54ffe18982bf27ae0b049ff9632af3f02ec18192d18e024db28bfd2d1224e45fabcec30b23b55e6e13d86f5060a0baabccd2571226217c456852723ce1a1e343858aaf1b143cbc6579789da3452bcac64112115e4e36391caaf231b1c70b578f8dd2479abc5c6eb2f15062e8018fef031606847f194111e492eee1e28bbaaf1b1b2491b42b185460ac4356578b8dd22f62bc4c6390e4157fe18195feaf0f143c39057858cb61e3c37784430c655e0e18595fea74f0bdc9d35781879e09d417b9672aeff02bc9b4563f84f20f2404d82f707521fccb1f577dabe64c7ab5dc4912d755dee1f197798eda44c29b5c70126d55dde13a82f705394d9e2fb9366aedb006cbb657758d961c6ab91c6ef2e455dce36a87d2a7b31b2401f80392dae4f62bb8d6590c6d5dbe348976ea793077c9e4576fa86a12fc23a8520aedb019408b576b84da469abb4c073063551fe193836701f651fa696c6dd0dd234b2bb3c15703f15d9601f8039097d5d8e2c2855aadc35b843ec547d860651f2412c82510a14d9e2959366aec324348f3575f804e05f2baec3c52e694c8e24187072646131a120c28304815d6e1e8931eae471b14b91547d84f651f2bacd50702320cd41dc5671890659c2babd2c32cb2156caf48632aeab190431057538eea48e2b48c76b0c365a44b1c451f8a3e47c2ba8c30b15a95d3e1898ad4ae9b4c4c0c25677879209dc35b9676ae97125425b5749a24e2142ba3c5f70ce23c0aba2c4e9096d5d0e2a6837cae8331848d1837eae7f1ac417b939524f749ec957546f8f2251baacdc0872b355cf618f8344ae770bd41c28406ae73083c9ca88c191820d12b9bd2c30ab54dd6366876b26e95aee37985012d76154c25b57358dd24d5a424c31f04ee083c1d788490689588e27496229fe3083c1e78ff0a46f0c2c91b540387da1bac13c9402ae670fbc992d325227d5cc629593d4ae5f4c4c0be535782c20fbc9ab91e6ae5b0bdc38443398c060ce43cd572b8d560bbab94d1a306f15c9e8ad88baae4b0c941c6837a904b242c892948283db20940f657238ca61c6ab90c6ed0906234ab55c4892d555c7e3c687e50dfa1742b8ec31308095c6e18582e8ae33449c9a15717862607141ff57158dd65792b89c6c5229108fe11f837aae234cc41968c1907ae0e349a6932b0e6e1e44a6e83b922961a641b1920d18c20de2b87c6d706060b0ab86c6e90fb15c2e31e8888ae131b2c16256f386261b2c935827b2de55c1e31e93948c4f1b8c3134923879609dc3608922ae0b4474a6e82469833528419683d7071a3c4c1bd8c6118315ad603c83912d695c0e13c83ae9b7f191c6df468d8ede1a341b2570184b2153a7ddc8bd07d602bc7dd56ff84f60c0ca2a56fd8d62233aa9bc2612a6d5bee06f80beadf303acb7bc26106355bd617b82d8a2170fac885540d865e5032b79d40705895bc686d90dd0f2e4312b77d5dd2cc61c7ab76c34b0ea9589e01e803b06cd1ca637484830e5105260a49626add702949fd828b23e50c8e37783228fcf194c9cc468d843a085c12343238ca61a348a4432181760ba2108c32306421f9c4148210ac9b09ec36583052c99) (ReplayFast.packedGroup 6 0x240437186eb11623234b168bc0876302740e6867d0d721dd43ab83d529721bac04e81cd0cfa1ae4b8887750eae0ec45e083d529721b8cc068c8c876302740e6867d0d721dd43ab873707964ad4a5c88fb0dc644243ee83ef2e4a2bec1228b2e839b5c443b68b35192607343b6809d07de2e543ba932485db242c892913e839b1db459a971119260fbc04e8a7f15061dd433e83370eae07346bc81eb225e587497d814708ce547a0e6c76d013a5c446498b3507de02ac6b087750d9607345f48313071a0f848e584091a2a07940b08f9c839b1db404e971119262cd41f787750cfa0734122822d1ae647543719760839b09ec3b6809d2e22324c18287390e76586437a86cb166a0fbc3ba87570e7e1cdc17680a925221c749da8639121a244445888230f360e141bf811d039908b611582452e1635ca0f5c7752ea64f8ca5540abae2202aa0e5c435099902ae2d18bf318022444411890b224a24344588883121e22fc443867d0ede1da43b68c93195207ac6b980ab0dde1be46bc97fd1a2a1ac4bdc40ab84f20fbc04e87750eda1cdc05586390c6a18cc115843511fe133468a93991a8e15842a0853f037a0ec2055c2790dd60fbc3b68a7f150602743ba83370eae1e6c3cc8385028e158c0e5822b22ee23fc12c80ab0a9d072e3b6809d0ac2351c39f87370c6e0dfc21a844b023a345405784cb0bc6072a0f5cbf31802243c48688b11222208c3b68c9319520fbc53f8a83119602743ba867d066e1d5c39f87370c7a5c2c978889f0f3208ac1168385028e11741bf811d0712214c91f81eb0156072a654c76d1196027433e873f0e6e32a46b98d13ae165a049784ca98eda60345f44c01813a1dd492887dd271a0fbc646980d17812fce2d1876d16690276c0d85a3013923ce1f583ac813b1da404e94051afd21b6ba78bf2813b606443687691ae202744798c011a5e306639b87690ede1b2439d87391f5a14042488ca90de65c9460c85530ab25b5cb2e871c98331cdcb92820709ce023c60c828c99531bcc185871d2e4a156417384e698031da46b89819013a23cc6548c01301a49446e34ca98ed235c4c0c809d11e61ba4b888ca907da1f7a479c86d11e62fcc3b48d1297e75e3428786c90ede1cec39c86f31f5a2b542db8319260a154cb2e96d691e74fc49ec886d0a1e1b243b787690e7a1cecbc695a7092a169c8a184b717e659444798d9d301e1bbcc099188ab4f5a2c3b48d52a7e3606cad3859d27e1569e43686c90a1e1cf48a18495097a12dc2d6876f2b4e607ca1d8720b03f59f4acf58138d420a3438c802b2b3d569e364850f2286594424a84bd2656539435088a8a7e321b43b4978d17f20fb4c078ca0813b60649f8886d0a1e1b243b4831307c258cc1a38721219a1a8434f86ef03ee0b14ad3809d27014fc63b48d5e868f1dbc3b4873d0e761ce439b86cb06265104204834707320e6c86693d72512145438d96a90ced472618991c9219935c648587ef0cfa606c95a981b0ed21cdc1e68d708d131f7c3ee868927e15aae13c96aaaf431b2c18983e12f415016a59886ca62f19dc39050cd8d964f5c38f5093a19a424a885c7bb0dd2120ca02486d8ed21cdc4368d7198323242436cd7110da1da46bb86dd0cfa1db46be86b90eae442c599872d879a058498f872d262d442e6b8886d0ed235dc36e867d0eda35f435c87570e7e600cb1b98129ae31da4436981f166635dc36e968b1aa61db46be867d0e7e1cdcc138c9107da0f345f392b52216600cb9289031ae258dc11588cb23f1609e33e86b90ed21d5c2df81772c6e15fcc12c3c12971607e1f783f1304a2f9a5a6c63b1699529e1eb94a6ad171da43b6859d1af92f8e36e87de90db1da44368d13303e1da46af85b517c521b6436968b0ed22ccab45d68b0ed25c446485825a69a3242b45c7691aee607c2618be310da1dbc3b487372d160b2c05783eb1abe3c4c91d85b10ce2542cc11c8bd1f795a2eb458be2b04318ec484568b8ed21cdcb45581f8b46606a0e6c161039960763bf967eb0336064c0dc76d0ed235f2c0cc76930031694668568ba2ea2f9a885c76f0ed258d4b45486d8ed21db46be876910da2f8c2dc8d530b2a357a6b2c76d0b252f8e3b48d7e90db1da42e28d7e8cfb1da433e876f1ad119f63b7867d301e322a33ec67d0ede35945f198010eae442c6b683ed079a21b2885d10b0ede6004c0c8d4d02d22cb42ca85b91ab16066885876f0b8a60621d8c7330761442e3b798011aca2f8c33e8757303635341e682790f721f2c48188fb22b60eb41d7910b07da1cc45968d6d2d561734686581b8ede35945f182790cfa60043ab83cd0f9623ec8ad83ad07da0fac6b685c5165919f63b78d6517c66004342867d0d661afc3608d6719962e3c1c694b329420f846b68c8b0eea0fb48f3890b224a606c6ac83cd30021dbc39e83ad0b2a057c8a18d4cb037359c5c7831308120f340f983ad303305845965817920222c448188cb0eee1d5c39f87370c465a043cd4d658ede35946b696f38e6e45d26b2c7370ede600439d8739301a3c4c1c68d65302e1acc35f86c11ace332c5c7830b24d6515c1f083ff03aa5bcac0bc6e3269a322cc0ac3cd2bc9604e1e6931eb0231bd48c4580f8e6e3062c06c38d2d171cfc39b968ab0170e342035809af361b2c18282390e361c7c23e8676b00f))))) (q (q (q (ReplayFast.packedGroup 6 0x5c4463f867d03d2161c0b4854f170e0f8463f8181079a416a2a7c3cb118a495495a448f815616e40f4848f0b561674594448f8dda02acb88809d0cfa123c1f5923b191e16c42d58c8d0c8e321464387772cfd123e0559711091e13bc2d58c8689df16740f4448f815e1cdc055867d03d21ae43dc809d0be21dbc3b485b10b560b6c6a88647091d0b6e0b484892d56217445582db11ed123e2da91750b7248ec7898671304507a6b8880ab0ede1da43b68737192607a43128be9091e2cd41f5923b0b6a52cc78986711a2a5ff42d880af3045123e0f485b9015507a63b68d610156027433e848f166a07a46aa85c10b7a34546a387790ac25efca598d78891f02ac04e867d0ede1da43b687570e6e3bcc2e685cb1af25ff468a8d470d625ee4a4b8d7083d31db46b09711192629fc54180ab013a19f43b787690e7e1cdc0d781690c4a2fa41f581e91a2a171c2bd8d470ac252cc78990612ffa0404aa990e52d6a01ec33d41e987d605a4244854f03d22174455848e85b71ccc2c541e983d202bc376848907d609e43df85f12382221cb5585e305b20b6c26486b1049a13bca7e4625ade602aa2a7c169091245cc4109207224a123e2c58733237d12363bc84370dca1fe2055c0ab1a1e335433e876d1b021ae43dc854f0be21d5c246848f256a240c51a8601083a5c4464a862517d636746b1886d1802345cb558d569b3b02ac3b68a8b8b463602312c0ab0cfa1db46c086b90a9e1d5c04e8d0f19aa123424792b5120628d430089011162232c39b978d301a358cb928d751ae208ac3bb98170c4a1b94aab448d81561db46c0848d091f0f341ea8c9529422e5a246c0ab1af619f43b68d810d721ee45458a870a9e17c419b92b5120623ec51a88cb117e456cb1090671aae5c446e38c9517d6059413c8d9d2c22233c1d78709091a123c17c8210a0cf02ac6878cd5092a19f43b68d810d72153c3ab92b5120628d4300841d117e232c6bd8dc717d63674b088b970e0e1b5cba24dc78156027439b980d2e4a5b4c6ba4d9dac225cb26b8c7792399178e2f885e28113125436496330e3e12ec04494e49acb180c14887089a5f05841d74d138d9212da600c6c90a1e5d2a2a7c67d013a18f40558d750a9e3004687c5a51a251ce635584b68a9f153c39c80ab1aae344c05585951ac5153e31c8d0f0a9e02ac04e867d0c8e35ea687c67d013a18f40558d748e73027433e80ab0c7a35d4055809d0cfa191c39b86390e7218cc3778d7a8e73027433e8647015635ec3b78553092a18e439c86c91a1e344c055850f0b46358a689c0ab0eda3602687d7c7097532a60e8906698334bd49464c01815648ec66a48538eea214a57fc3ed15fd2fce1f783cb263d280e31c854e90a7580ca5547f98c7a526a266d3710cf907361f6912e815702ac3fc85ad013a073433e86b90eea1d5c2ce8853190e0f34a5c8a030dc61332429d34d26622f7c5c586eb07aa57923fcc1cd01561db439f87f910a6529c2b147f9813a073433e87f90dd21ae4c0a48538b463222415ce1b1a951fe60e687f90b46342a3fcc1cd01561db42e185639c36168c6a544f38542034c14d44cd97be60346a7429f81b6035414f4353878208b61c681f3080507fe3ab873f2c5907363dd809d0cfa17c43b787690eda0cdc3ab8a8314fe08b468a86e906a6355424481cd2ffa35e4ba986b103d64fdc487890b221e051c51a88bf28ee180c383870908c6095414881ff09e620aa0e6c76d039a02ac04e873f0ac615743fc8d610ac213323fcc1f30a1e17ba2b1c1cd0eda08b468a83531aaa02ac04e87750cfa1d5c39f87372e1a243444188b10f3218e431e8d730a9e1bbc6b08633086a4fcc266d8031a8d0d4e11680ab013a1dd433e876d0eae1cfc39b85ad1ac22fcc48698031e26220c4588d47099a04742b08d7303d61e642a08d790c72158a116c4c30eda29fc54181cd094202743ba867d0ede1da43ab822d2ffa35e4ba986b10dba07ac9fb890f121a051c51a88bf116251dc30187070e12118c12a80db0ff22234a3a84f6845b07343b6886d071a30641f09716839b214c055822d06a61db40e68be90b4a2f220e6c22d015607cc04e87750cfa1db439b86eb071a603cb92863523b608ac1e083e105ea582caf28c9307da0732116c0ab013a19f42f8876d0e7e1cdcafd8cd30d763594a5385c3192634545f98483121e5e944659725045a2fa25f9c09d0eea49443ec86e90dd6343cc068bd490a72fcc429876d199e35e42cf8d5c97e71db442980ab013a1dd433e87572ea61ac436e864727ee243c1c288bf0e0e1c2417a85930b8623fca5c83c104261022429c8530eda2d8247fd79719a5214e2d680aa8c6b0e3420145e38d7a46ea2a7c6ef2969133692884cd1219072e37796750c6608ac0e544cd9162475404e867d0e7e1cdc68943b187c20b020e6c27922ed02ae3ab867d013a1dd40e683b101560f3435c92b52972280c47d86e322121f741f78af515f65bfc59740ab876202740e6867d2e222dac26683c10a9e02ac64745638dde4c822a7c6b92ea61b74323890f146a22fca3b96210e0e1c2420e84a7041213a417a8c6f28560d1e36b84b681575c440e680ab191213341e083b116d6027433e86b90eea1d5c3658313068e472c63f970d121e28d42f591c8899b027433e86b90eea1d5c39f92b52972) (ReplayFast.packedGroup 6 0x3a2c10783f907fa0b045d551e19c463b8c1688ebea22711ec2904c6984ea5cfa62fc391072a1a4c352869b22560fdc38d871f18b311f44834aab98d2316431e8c5e8e5735ec6bf86471ad9158e37a91de82a7444c95482f90ac6054c196812f275a01b4b5f922f0f264a1c3e3872b077217241fc85b303c6030403b8aab257e14ba8a7d14f236f410c0cb8f3ca29f06340d18f329557090c96187932fce453a395c56302de1caa4b9c9731fde068c7924973833e4782395c06d2552090c3c9832d250e4b0c09785b3005a453c0a993ad12e61cac2c2869f236d054e0368793065a4a1c91792a9025e056c0a9817302de453a2b1d2a9245e098cb8283db1556158c2df93550b9616746ab53558b962aac2b18d80955725cc097879315564d543b08f13186d4d563c9812f1afa2aae3ae87591e2630e22b1d2a9245e098cb8283c1070a08ac5558563294e5904a7e94a11af24d543e554fd9a5623eaa53c9730ac635dc55592a9245e098cb8283c11afa4c063bd86e324e71acca5c45639556158c19687932fde48bc95482632e0a0fdc939822b0c7222248ea890d24a149ce91792a904c60cb44b9806d0f264a1c2df87212512386c6af456395560cb4954922f04c65c14036838504561e4c94385bf025e49cca5082f92fde0fdca73877b0f3618e43ce855d26021c849448627086a156c39e8563284635aa939caab1b6323bc695d10924a12e7623d9272955716fc55594a71b652aae6d8832d255248bc1319705078225cc03683850f264a1c2df94a12fde0fdc5ce890111f622c48848aab0eea1e6c31c872125121724a3b8d2b0b2a348a5cec7cb0d8216745ce4db19ade48bc95482632e0a0f044b985bf1b624b746b954a78b66165c6e452dd8dba1accaf24db19bca2aae2ce8db08c4f49448fb862682a748bc0a9815b00da4aa41318793065a4a1c097921d155614bc145914e9c37168c70d8d54a3c306a479e514f8f26090cb2c9736958b42fc84f82951eb12aaea9388c5048d25ce1ca922e80db16fc0368a58919b1a44bd3406d8ab201b4555934d0b3a2752036c559223a0f64555812f065a15649d6911d0b96005c038922f070a4aa41158793072a0fdc1fc91e1089e01b456288cd12e6529c4b448cd841e2332562c03b007200f47fa8f45033641ba466c59d158901b601e803f00e2453c466806d0c31453e362806d2d992aae92385598ab252844ac455985f215641e789b895430f3c4ea455995420be49178395294200549548263048e00fc09781af0f2614dc1ed91290d325a448a7806d0ab2112c035803b007200bc008803d007e03040228fb3200640b484a90d51e9e4374064813511d2095c23292dc80db1cf403680710ab616cc2c24aa18b7e16cc70d8aab0b462a82a5ac5e10bbe43eaa53c9612602258a8a2d40d2289526e336866f00fd525e03480650af94906379804f0092124492054778dd25fb2a3ac06500d2574aa02c6592d5d50061e98d0ea7e70c9ca534a45948a290c0165235a46a1eca9f8c6d716b13e761f88f9ca7c7028c05386cb2ad14c9602795c4a6431aac34c976490af04142c844f3921a212c487883d146a1af413b831f07861d8c107939505360d0c27983450c0e119412d8856a60b0f2c13b83ed25fb1bac39252f58efa5e62946c6c12eb5473e08e91cd84560de28e4c7450ea65fba8ddc5272cd9462690991f71111443e2378450a1cb1df48f3506785ea0ba2393c7270f9541863bf87f89f77520c89393d89e2f17c4b7e472f8e5e162a479c27911e5241e2fb85f50ced1c9648387250e4e5002392d1e70e4a241a6e3d23b048d367696a84952d6134be1f3878d013a0f8c1c6972506c245bc8d14d0f8d661f2a47bc38d07c21002467c26b04452316199828924392296ab480a090db0cb404e838d07ae0d82430c3db0389208681681b71f651a1e88488a50a4e1a1c8f847f98dca473a3b6c77d29711da613283788e570cb409787932cae5fbcbab468d810e00b233ec7c52d2518961f297728bc71ccc39583ed10c246fa277c3ef23cd1336af9977d25fa1f2a247c09d007a00ec1b2448b813a0d8478b836685f30c94c014211864a02741c68f132e4a548463083e10d1a5ada0f4c6e52bb102ae3df82da813b13bc0f480ab013a52cc6a8409d815652cc0f480ab013a16f46a1409d8e6e07a439f838d06fa133459882111a22122c04e82f9091e19f43b487570a6e15842bd848d1ade60347dd8be4899b07a405587371de617146a8448b83d25c4405594b3191d121e31e890885f302ac24781e929663572108c1e9015608442e08d50842352cc05541e98c4a123c3b6882b2e22123c64481e9013a19f432380ab0b82342c2de84cd1a7a240c4658909301a356a0f4c1e9091e08442d1859d1a9508460f4809d0cfa191c24786b90f7202ac2f883370bc61fe436f84cd120623ec51a88bf22b651dcb1097b90e1200dc5308be105ee0be413c88cf090e122c1e682111a5e57d2266c4cd03d11fe624787f90c4a342a3fcc5c1015518962d181e88bc707a404e867d0c8e123c35c971101561d5c64485e32f72170463f45e38c8e237c4588d710b7a32122a7c52702d2162a247c0ab29661cdc055917503d2123c2a7859d17bd153e2d580aa891f02ac2da85b92e22123c63f8b2107d6153c2d58d088a9f02ac2da85b91642)) (q (ReplayFast.packedGroup 6 0x2234445881724fe570cab18e6f1c860014aa848698e861a6c3f285ce887f116c06784a10d462aac34d80a909ce1d0c35286930bee17ec39d95d329de01f491385db09ee1f3495e888d198221a4a7983fd0fca0bbc2ec82470a6e3ac421f4cc19a6e16746934cb9a7ba33042ce8cb8a7bb166c2d28d289d8f2aac7638ef89da72aac77c4ec78bee130c8d984c51cd739ac0cc81931da638dc0a88ec729dd0d0e34d85f50d2617dc33883430e3d3b1e99f8eed15561d0c34d86930e7611e477781151daa00843d88ec701421e5c9ee8eb8ac2317d42fc8430955717d42fc84751555378e6f194eeab17052cac5560b8096040434652839dce4a0cb01c47529dd57d671681a91bf157ce0ac81f8a5073b9c2fa8e8d0aa64a0ca7780691bc61a340808e56a507074c2fa85f929de10c499f8457244e12842ed8ef11df2033c26284f7111a4a0c77f813b0a761592aecc0e503f1574e2fa85f92b3d5716a77807b0229569e0e781f8aa8b1d0c3a7951f8096013c2ad536180924d82a81c47b0af953f623d85829b8b17d42fb8dc4a94f03e48fa5461aa5245f26c1cd830b463632887c5f70bf2443a346c5fb0bf200e434653fd84c20b8488653dd8e3a1c146bb5355827e551297cc2710f523162749c7510e760ab41b193fc9bcf02140504c5f8d361a4c62f8e931bce1c6a749ce930d26385c91b92a984ca3162749c30b0d261cec1ca84070f9a3a4a6f6c7430e7637b43d652958c7a18ec6bb4e11a52a06c40d98e10a4ef012402682f2a3db1c248f68d0e95c31d0c2fa85f70e762b843d64ed99db2013434d86a524ee3b663a88ed8a52b391c0de8e18967f058459f4cb5996a31ac1e68c1e996b0f4c1e28cb4a527393472a861f1ca1471e34d86a507ee0baa771ce851cf2187c7454eb19d623c0a76dca8b1ac53ac6758861f1de13b660b995269dab0d44a744ecb9e063b9c2ff8ea295bb2b74745417382de05cc8fa41d59d7e075274dd3952e4e520a70fc0e71bab55e48be4b6788fe0d0a27cc27118b10d0e137890683ab37541a1827103aa1c0c3a1869b0d4a1d442fa86930bee0e541c6867718b24aa47e3807708e611fc74d8ecb238e44ac5b392931d2e3b5476c8ed3008e48dc38f8de707fa3aac1c18e7f049613e426184c51c3e07840614ecb8d361a4c1fb871e96cf37541c68c6b1f8e075435285f5238e44ac76543439baa0d0c0ea8b671dc60e3475092f91db53b8e6ea834303aa1a94771838d1d423b6c89592929dc737540ea86a50d260e341898ea11f8e0b025b3cdd503aa2d9c750c69b0d260fdc38d4b679baa0d0c0ea86a50ea217d476d93551f8e3a845b39503077a471c9498ee318d54a4e9499294a38f1a9434991c6a5270f441e58c1e96cf0d0c6ea8fc71d423b6c35286931c120b1c14c8bb116ce44ac9495355871a375297ccfc727ba31aa954c5f50bee09c423c8676983330643cd4e159c8638540db8e5aa4bf0994123522f88fe241a8f0c26122193a4e5b68e929bab07545d48dd49d97478465a4dd59baa2db40ea8e938e861d441be837b02961a6c2fa86930bee1c7c38d847d01da0994a3086769d07095412c8e9298bf17dc2fd8c5e9bab17dc0ea87430ea217ec6ea837a8ac70c2c2b14dd5880e317e18b830b048d2ebe1858406955712cc216434386862aac0ea8ba98e861d4418b830b221a0dea5d3c36906f52dd6896946916e90d0e1a18aab8c721a4c0ea869b0e350d0e1c28dd503aa17d42fb82f51d060e341fb83131556317c1a18ba707a23b721a1cbaf0c7a32341a18ba8975f2ebc659834387a20d0a6bacd750c7a35fa741c6391d95375639d86390bea377c2fb8de90c7a2a546f74add9d0639da0eac73b03aa2b7431c8a951ba947867718bb107863a5a75fc6930e761f3256ed1e11d7e2b728f0c73b152a5d1a771cddf041e2ec2765c73b15293afe0ea83951baa5d1a699c6db0dbe34ca74ac7430ea20df271fcea31d820a547064e359d463b3419f8e3e9bcf09948864ddd8bea17dc03b80750ce937562fb8dd50c8e18ec6f34dd58bea17dc6ea8ddc9c671c1476042ad8bea17ec156884d84ce088a1a1c31f0ec609dc10792af109a0d0a6f1c6a30bea1a4c2fc84751bb312f42184ae18f5e11fc93241d58bee17d40ea8671072a2b763a187511bda0dea0eac1d50bea376456e85f71bc62b841ca838d1aee18f49634bab82023a52570c5f51bb217dc6f187430e761eb46bb863d1e052b7e130840683ab17d46ec8ae115ba17dc6f187430d4a1d4439d81e5245e2eac1fd837d06f6052c6f687ad1aee18f4a798ecb1dc62b7c7198075047230248f081d525f22d4490e83eb195d38ce34d86a524be443256fc3fb0bee378c2fa8dd90c7a3afc12c8adb15be1a6c352807d08ae11ec8868ef705960bbc06d82ff03aa04fc71e81490ada489a6f6c7430bea17dc39d867104ca1ebc632c47f0ce92eae0f2922f0bea376435287510e7644ac9548caf1aee4d5431c8bab273637b435c875f18ca0d84104860310ce24049b84c65a9e2319471a80dd1c652eae31c85f51bb217ec5d588cf0d7a4dbc63287631c660c7c1e1810d2e714d560f2922f255235dc3a1873b0f594aa6352912b195e17d46ec85f71bc61a4c39d87950c7a19c476d87cf079a37b2917c5f51bb217dc6f186a50d260e541c686711aee3f1c632863d1d42) (q (ReplayFast.packedGroup 6 0x1a8c3a786a50ea21a4c010810b22fa4e6c2c88df11be64f4c23d888b15ba20041d84df39d1232e48878d470a763a126f8c16b0042031c8be8de7856e2d2e0cc8e7e911717d46d585970bce370a43ec16b1cb603d4005874f0ea217d42fd88299d0e033c06d8e191cf6021404c955925c2042c147887d02d639dc9fe8e7903fa016402d80c7066e4f84a24882890fb53a474a41e19cb638442fa81e31695026601c85fb0bf24d82005ce0d01a6379c44581e11972443c0058eb91c9e034c75e853b019238740b58e7b018e02640a881d903f1026606980c91c3a05ac73d80c7058238c40c780991cc6555c0e884c325b5002e74a8e0d019205ac00593fd07fa3862005ce9503c239944458cb9221e05ac02c805d00b60b046f883fd1d1239e47718e85081a14ec21e95b510fa002caa54df19d2a05ac1fe8e4699731d0c3a78cb90ab5078670680d301aa05ac74381e11d75222e70680d51df2379c063847b1be237cc290888b1d2937ce6f98e0d01a6032426c8e1c9be707846f8c16b1d19379e7068de70bce035477c4de79c1a03543a1874f1bce156c2d78e3d1df1379e706816b1bce37c46fd8df30bd6391a6fdc5eb1d1137de160841d1beb1a8c34984be9be7176c06980c902d6016402e82c10bd6386473d8e851cca4ff4206853b1dc610f443a889b0ac937c66f38e0d01aa0b0420e86a30d2612ec7298eeb1dea14ec16084ad1989379e70680c901aa17dc2fc910f08aa138c7104cb988de53d262dc15103f12eae0ac950283c30ff474a416b80ba0b0406880cb1c5605aca8d8df11cca4ff47048dfd077e380c206861f03c237d4a678df701ea06c45d58c5b087a2074a7f4c5b877e380c29b853b1c0e179c23d9464975705ac06881e11bea0174a8d80cb1be238ac9fe8dfd1cca38241df8e030c3e533c6fb81b118b60b042068049018e37cc5d5853b1c0e11ec6d44babab6623a20f0c0d102d638aca8d8e651c12032c6f893fd1bfa0efc701861f18b601245d581e098b70b042fa85f7007a316c55d41e182d6034471580cb1be24ff46fe951b1cca38241df8e030c3e1a943a885f71bee07846ff83bd191a0e9c7004c5b8bfe37ea0f0c16b01a238ac0658df127fa37f4a8d8e651c120efc701861f05820ab46fd85ff1bee17d42fb8e01036a07845a3416b9c5605ac65c8de7010a316c0b58e2b087e32e262dc0392c16316ca8e416b819605ac7124da983063a521dfc4d51c7905aea678049007202148fa8e2b27fa39942fd85f525c2014406387511cbe136492780c105960efc6d48e3d025603c416086a30e9e17dc7218e4b1c9a394494981fd081a512c646859102d620ba71ec5f70bf23c326d4ce2b010a397c01c8e651caa39c462d81871c7905ae16080370bea17dc0fe85ff0fd205ac6d44e6588fa200272fce5f035e1364a034e5f810a031c72f84d90181398620684389cbf17ec71585f525c20214024803923ea4ff402d82cb1cce206c73288351cc2572c72f4e6781e201640904e659c560b2c04280a127fa17ec2fa92e100b6206c43288351cce399474c95cb1d59399e75595cb1d2d39961d383f2846308c40904e2b81ae3b02714c19f031a38c44e38e629bc7117c91f42c19dce4cfc1604dd98bea17ec75792e122d12aae8a38cf885833b9cb0182c08aab09c48a642c19dce17d42fc869305821a8c6ec42c19dce2aaca7780690bea154c2aa82c1007e211c6f1818d033e38aa6f1c74f0e86582c2ad8de31c76067c7144e3b833e38ea6f1c7430e7653dc3d58d449557378ca0c8de3257e2aac16083511c6706347194c5b8096529a555ce650aaa3b9c555869b0ea217d434985fb0e76316c38e92e11cd60d8262dc2c1031a0b043a185550e761ec47738aab1ce239b462d81a51aee399c3828e631cd7028401095c49ccb378c95f4e33834a399a6f1d3911dcd37163b1973889ef119c27b927d0ac9348e37195e49a43050c7644cb981b254d262ecd5b0c7a3562463cefd118e3bba62dce6f1ce21e5c7324c518bee314462e92950c8e316a434c0f5251d1556ae98ee6887f4ff43a1875107050b0621f8e8d1dce32e416081d91c490b062fa85f90582489c4348d2108590b0699f8e2527221a6c35187510092037c2aa893f2ba60214a0395592bda02f42d482c103020f6497642c186064af434d86a50d263b4c6918d7729e60fe417582c12a2e54c2691ce331e053486351869301da534262ec5f718ba314268fcdc51abd32e6b018ee699033bdc2628eee91171a6c34992f907fa1c6a400c5f50bee1c5c93245558d461a4c25e9610887f02a4773869b0d461d3c2fa85f7250610fc72d8de315563a1c06785910332064c73f8e2d267e3a242ee8467197212842aa84e71d0a131427b888b24fe570cadf81af02c2058c7088c811a3e3484691916302920f742d881d51a521ae43af92148aab033c05485f72366469426184f70aaa222c708880099732aac74380a90d361a8c2fa85f9085a01dc23680a709ce3a149cd8cb89bc7396c0cb8df8887f3b9c21f8de29b0753cc6bb8d279e0638cc77c4cb9898a32e2660c5971b0510fe77385f701ca10fc8d991a50b5e1724434d39103f110fe7739283155610fc7358eea887f4a0c773933f0e9e1a8c2c88aab0d3602a42738ec70e8658442508ed3019e116c21f81af03ae156c43485db09ee) (ReplayFast.packedGroup 6 0xbc491848f12ed248e017806d12f651c448188bf11ae248c4a086b30dba00e401f89ef05ea1c3427484c093df1b5c01c803d26420b0a491c02f130e235c30d806d0d661b7401e803f12460bdc24789af1c36580448189ef117e1b3cb1586168c371d5c3af861b14cd282e01c803d04fe0f64a6c48d780da29b446b803d141621b4a5089b912b244b4482978091af00bc46b4a6d805e235c529c06d0d6627a44c1c3cd12a70fb4529406d8b4a01b42478a73141625644a9802f007200f44c383ed11c227a24a9c953005e260c35c89b9130e299c7188a6d2426242c8928e3d294227a24c1c9b9007200f43b08a791306242c3f787cb078259ec9524a798f921dd453c4e4d8dde5012721c27f2a5529e64a9806114f1294e13c92fc80db123c0364a3187961c92036ce430d8200bc036899b139e35dc37583d12bc901b6726802f007200fc4dc912d11f6442453c898714161dd449193932dae27a44958a3100da4b3c5294e4d8eb21d844e94e4394e61f2403086c91415260e0178039007e4f1c8f3897f0dd25b5c4c14e3d87da4e3a718c03d007e5f0a4a9c6c90d96254a715c3950f6538968ad910907de1a22710c77d1c0d387609783789be702741ce87ac97e725b441489608c3700f401f86cf0c352d2e01c803f12a6259426084e92f55289e36e870893931b1cbef44b5807a00fc6f9402f896a00bc4e48b4b13722a045138959225a240c47d8a35221249445368a5f285a5fac5334a27896a2a04513802f139226e43b08b4b04f6493453986dd0d661f2ca5c89030ef622fc9298a6c944f00bc4e489b907820f1c88e89e8896b12d4513802f139226e41078e1d141600e401e8bf29c3b52b40174bf381363d12513c82914cd20ae11592b2805f20ac5a5802f120623ec51a910924a23894536482b969600bc47d910924a200bc47d9109144e299cb618a6c805f00bc41586c114f21d643e583c1223a1a3470d4a27969629e4ba98a72905729e40178b4b12b249344158a7307824b723ffc6dd24e500be01787ff096b12d44ac402f8ffe00bc01c803d144e25b413d970e8fff1ffc54049f18da600e401f89f08fff20a401787ff14cd27c624a84be8fff1ffc4f891ef0d1a26ca4f8c7ff122f00ec01c803d041e3fc41e781a91e7d1ffe3ff83e31093083c4dc47ff87c626e41ed8a7913d2282c1ed83c10eb600e40098011007a00fc36987ff097e12540d48193030a3cb23ffc03b007200f442481971e3500be540807100de29e44148a671c3a491c4f486bb0eb62d2c3ba8917059600bc710890f121a28d446588bf11622fcc7128a6d0cee1b8c31e89f12e165e443cc97a32b9629cc0a387ff0e12577c3834e25a85a09143c896ff0c725c944ac9395137138865a587750fba51dc1f78a310b8624aa5f9c75b16961dd43cd92f10c722fca70ec59b14b1386e89687cb079626ba254c039007e3d7487684a921f93866142924b065a488c1228791260e447a704c44b0ced381e37494b89c07190455d4c198eb20d0419f8c189c0317c49424dff841e58126fed03d1f12407a6fdc3cf02ca21226f9c767267937c678f8fe703123f6a6f3c299128d36a64f7882913f92fcea168a6c96974dfc5444b39852e48da588c5f111a620e4957487d807a00fc367887c95bb50b412287a906f12af69ca83c324f521f6b6686170ece19e2417c793013a0c9433e482b86065102414c76b2f89123e192838d091d12d61f284b490030fbc18f83c72ef91a3604e83252c4d12d613d86d52a5510fe026804b0ea61d141c143bf809a0124355869f05e50ec607096f684670994239862f0ce905be0b783352a4d07f601880412a09078606795c6815b4f4c04e835681331b045f9405984c20de2007c33f2001002e72b800f00b217ac005805901325774063917d0d3612d4349873b0f9a017204cd39b038a003a02ece1b10550166007800b018e0b0420e86a30e9e1a4c25b93cf28224e6c028c59116c1003e005816b0e9e1d442fa85fb0762396c07a882902d60ec472d80f503c2002c02c805d00b6031c160874f0ea2003c00d80210216028c8be84a100a239ec0668e19077e3a142068de71cee02640568e7903fa5124435841e813305ac160841d15ba0262056c47d04ca469c74a40998e9e1a8c2c885f50b3a3532028c0211cb602845a5400f82d6396c0058039018e17d42fd80991c3203340418e7b25c2399473b8051001e013c887846f1b5232e2028c5fb0bea4b84160841d1cca2b7472d80991c2200e434d85f9009a4784016924b03c62c441e681651cfe2ce415984b52bb9003e160816b1d0a1034745805100b600dc73c8ee303fa003c3f4887f105e557405682328763002c0b582c1083a17d42fb85fb07623a1c21f868d013201340278e19019a39ec9708e6515ba3b8c55e443f82d6002c07d88011c32033421f8e7a900305ac1d894cf1d0d10fe71697e1035639fa1d8c16b076107860b581e11d0e0ec606780db1c3210fc73d41e18016031c0f095d5273605ac160841d0ea217d439d83b101f638b46f98d6b035639fc15b8add25f20d947e08c38876305ac2fb868d013201a4026804f15a6386477180cd100239ea0f0c00b02d60b0420e85f50d2617ec39d887d0762026470c80cd1cf64b847328add0f9a0782445c4d31c790ec643e816b1cb6002c06382c1083a)))) (q (q (ReplayFast.packedGroup 6 0x1b4433c86168b3f003c1698a3f0526290c0358071094214740378675147618ec25442d380d601c4149800f094214740178039007a01bc169899b09da167c18d8ac51281167e017829305a6266c27686df0d0e269435f848300d601c400784a10a3a15641d58015007a01bc41988291206221c45f84c70e0e10d431c859f11ce091c4cb861f211520ce01f90ea90531afc3b087cb095a20a22cfc02f007a00fc31c85ff10650b4e2ac82930d0e0b4c56c859f09d62abc2d58599154d167e149806b00e2003c250851d002200bc0608fc505a60a4c3438ad9015e24d42cf8599155e16b455342d380d601c4149800f09421474008802f018200f427688df1d3a3a7c7c990970d6a0b4416992312e42236a46fc03b20260eac19f90c907560d0486c803907f23d640cd9084905300ec01c803d1e420d047a1400f801e1a3454447db8dfa5352346c5cd0b6a17042e3971e87570a4c4e7800f13b601ac00b80710d1a270c41489bf0756173491d8521136a11344e584f1086e43ca1d5c68d0fb6003c4ed9489123e0044017806b017a270c14989cf12ee01c41d548298d1a270c14989cf005e25dc00789db00d6004403885cb0b8e02f448f83ab8a420eac4da468d801e276c2d8868c8fb7003c3c689da8d1b26fc0178977001e276c0358011002e01c42da85b9018226d491d844d123e4b244e546878d0e1a344dc86870ab220a4017806b0022005401e803f00de01c43ed88df212a43543c694b30cf648ec86987e521ba091c37e85ff215203044ca82d51f65237e46f8039007a0d040d38f4491bf1f6c3438559105200ec01c803d007e01bc038900d1fea3c9480182990f1a52cc33d87e5202e1a4435085ff2a562582343c3e30d0d235e0e68e028fe70cb41c147db8ab21d94414806f00e24ab491d867515291a1e2ac889513d226e43ed8559112a004c00887f30d0e06142e2817c8fe715640b087f29093191c63447f394b217144954687807600e401e86868fb7156444a803b0072004c008803d0b0e05940c289b90d0f411c7f18f33067e066c82883f9208515660078a88890b0274a434293801e52cc54441cd8c8e18f4566406d8d8e1c7a030c3c9041e1fcca41400f852601b430d800f091e274c1f286d52a5609fc4fc83c512460a4c036861b001e0f9436a952b04fe27e41f68829158601846bb86b10d4209cca2082f5091e274c37584a511d61dcc3bd885d269e2b3a036c9591246018424781cd090a0a4c036820f0fb512164e782f7128d0736030806b005e01bc18d803b00723fdc0d48f4880db01ac017806f063620a401d8039007a2b044b089c505ee423c7fb8f490ab20cfc85b90b307f2066c839400f8526003c1ed806d0daa390a036c00f0526248c375848f0eea01bc030807110521e5433d83db00da01ac017831b039a12145334559807600e414c83411e39121601c803d0eb61ac4323908d29323d1c85a833b1bcd0736030829307b6123c0e6406d8526003c1ed8061091e0bd446b806d039b273c4b282931052018448b8ac080db0a4c17a88d7001e0f6c037806100e220a43ca867b091e248c036802f05ee2fcc4a385f10d62191c89493bd04e6057c0e683f1123615640bb895b12ba1a1c888848511b62d2a0e6c6470eb61dd401e803f2c3a424c19d9098801f01bc0308071052620a43ca867b0eea123c491806d007600f40e6800f05ea0bdc46b8bf3129a251c3ad864707da1294b0d833b067a3fca0e6c77500c2248c4fa882b139d003e14988290eea123c491806d039a0f940078da9138a20ae1e284a4801f01bc0308071052620a43ca867b0eea248c375803b0eb61ac4323912f0e1252641f688df135e219c0078602839b0184491806d005e01ac037831b10562fcc0e6894c905701bc0308071052620a43ca867b124601b44158da9138a0fb4412482b807a191c897908d07da083c4d74481831e4132030c061052701b4540406189020184491806d007255bc149882b052a3d3c1ed88e3041e21246d448e3924600e44d7884987da3d4a415c06109021f6e149803d212a0f6c01e892321360fb44f44293807200f4149448189020f04a5d8481078201b43ed868d13a91f6e036848100c20cdc550448180da120454044a5863e500a240c48f00c200f44148481212a2124533448192461bac0308275091e20a403683db090227146d483ed29060c7c42e940323821dd43bd82d7158620ac55d44818f76248c375806104ea123c1ed8039007a00fc35e848111c61f6c1078b111e8a129484e47db924609d437589af0fb659ca240c02f002a0044030828f0f76248c3758275091e1b1c1ed828d0f8227c424089af238a2702240c6bd007200f401f820f1622423c7518481299212ea471c92304ea1bac4d989e1255e1f6e1f687db107101860368061297600e401e88e312d9258e36388e18eca1f3a030c06d12c625b436588e100c22b92470c06d007200f44b488e113f925a63ba83c1124601b4a01831f07c227524b1c3e52ade1b1c1e089230dd6251c1ed894d07da09e418f88eb280621743ba877b238225a49508962924700bc4c348d787ca5102007c33b001d186e3b2939c80db00bc4c3892311ae186c03686dd13de0bdc3598039007e130499084e90e1a23743f794a51a1d27be46b892314162562491ca53124525ee1e389529247) (q (ReplayFast.packedGroup 6 0x2b06007915c957b003ca9d4abb801e5af2557c00f226d2a9e00796988a23003c2884aa1801e45e254cc00f25112a260078f809503003c8c94a79801e459a539c00f258d29b600794c4908f003c4234171801e05c2533c00f295d296600794b694a7003c9614a4b801e4b62523c00f2589291600792629487003c9164a3f801e315a51dc00f1c9128860078cf291b3003c46c4a1b801e44e250bc00f24c1283e00791029417003c8c649fd801e49ba4fcc00f220927d600791fe93e3003c8fa49ef801e4612016c00f005901fe007807e93d3003c8b649e18f8e1f140c049db8dfe1bdc12349d5a6fe371a4e9c00f08f649624e7d279038606ec81149cb8272048210ec07900fa045495f8029043a10ba4e2c13b0a76131427b40898d4202224acc09d12b1239e07d88e693871d8c6fd406184ee0182246c75b091927063de96aa85131af46e2409381260a221a4d33f069126fe3a580ac839b13b40e649b98f8e4cda0f0c04103c126d613b8abc93670fdc5d449af8296569a4d2c14b2b79267e3b094008bc71bac2f144ef8dd213ba48bc6e5303914b63ad89168937038c29643b188b2398201cc49b00710b8617083b08497092cae5499b8f1a3c4a4cbc3251a5d265636e8bda930f0324bf1452f866214ba4bfc09d1ee525de04e8f6686c302741b04367813a0d9a1b1c09d06c51dc604e877092db0744a654969813a506a4b2c30704720ba24b0c09d2981257604e922892b71efcb3b4959864a54824a6c09d2295124e3648492928f1a7cbb749418d925aea49ac7b92d5924ae3dd967092471d8c94c491f813a51fa48dc77d2e650c8e36283228edf1d6ca3c46158ede185248bc7752c39000609d800091e700dcab848eb801e11fc1378cf2904f096441348e782a2044c9a6817c91c71054acf460f813a183a46fc2af28751a163f79125063e51a434283a8912f149c2a19369110e225a46bc00f02f61a7c24c92049193003cb6d920a8f43058447946bf94c61e84464804f0092174c24c8833003e01a42d188d7096e1afc54248d78b42283a35fc6bf0ed610ba35fc7a1009e012446485d3093220cc25e92b107ca1afa464ca630f4216ec46488cd94b6165454248c98f420124027883300ca012c03497df0f9a1cdc39e976290671a4434b84e68f432a343d085d51066125446448339066283a464c0630032007c034842f270120ce53188330f42007c03484a1085a13ac250951910fb3d6425690ea90971cdc39e855a90671e8453185a3149620cc2d08a069067175400f8069092a20a636993da8f431e842d18a628f431e842fa85d5105e175a3d0c7a110511cae027804b0e551e863d0883326122ba44eb804d1096046c4ff484b87de5c64910472b8a561caa419d309149520a6984893a8f431754027804b0bae14aca3a933a8e571e142ad46bf80c600648be4289801e0a247cf42b9854e0ae426fc4e509be1ab21b2c09d06c90db65958b270ac22cca0a6c14d020a0db2343d1bd09ca3da230bc00f281a486a05fc65d21a1023e94880c3017e148428d808f0dea3eaa21cc00f2b21002640388790166002421c4423881a1164211459f83ae46aa296c4d5017d0d260aa84770b0a15f43d387a10f5257041a494450a5a57422acd71f0ba512d6090968307e512a6aee80a3056a55a2247c7930ab604bc2ea43ab80ee01d433c43458c422324263434186f24dcc1be42d38eb2354a163c7590ec230da056c15501590a4e35887790ac25ef20eac6df117e221c2769322839b120c36f84c683071adc13a82f7053502e66b6820f0ec61af418f8277078602e49ca97391176048e461915b107e0ebc0c782a0817302e46b686bd051e36041d28b7501830f0c13b831f041e1d8c35e8903120223ec41e884b22b60a841a2818f075d02e631c83c304ee0c7c6b6820f0ec60cdc14781d50f8202e43958d750d8e1bbc38d82f5062e4abc114883b10724254425915b114a0d141d7818f1e8902e631c87651529025e0b283ae80e3400c0cd8f4e80df0094014818480d7038ca12403f88c6107a01ec0872ccd00ee09d812280730a1c05c8096805f1b5415f82c50406089200bc00f00fe060c13787ac802b1b1433195a08027196c38c400f891e003a008c6910d420b1a007c2d30ab20eac343802f007600f4009923b00d60054008800f134a25fc4cb86b3002e267c3bb90171832428a00ac03d007e1864b068616801f01ac00a806f005e156491d82470072003a035c55924760a4c00a803f00de01c433a8679096a1afa01cd0e905aa42c2008c5592476004c169829311ae004400b8acf0c762b0a00bc0170ab1004650d863b142d003e008806b005e003c0608fbd002a01bc01785592476091c008806b001e03041d5803b007a3e647ca8f6b059a0d0419f8fa31f620fdc7d340138526004c2cf8ac10ab248ec0e68d7705a6288400bc039007e2334a6a40138526167c00a80110026003c00b8a450ab201bc03884a92476113c33a8acd105216c454c4829807600e421b8f570352403a254c293001e01ac03885210951167e1698293144215640378071247621f2254c03f00720b4c14984c114410b4e00782d30526290c0358071094214742ac806f247628fc2cf8829148e19e432084a890530a4c2ac923b096a005401f86bf8f02496cb5944b5807a00fc0378071096a) (ReplayFast.packedGroup 6 0x520c8ad83c3063e1d9435b870b0f0a4ba43b98a15a61233d23b9c4f10dbe45ec3b985bd0b2e2f32385c4f10dbe1adca41885d117e232c8ad83c3063e1d943c38a9525d218e438582f7142a45ec5e5923b12122f3a50ac63919ba33d4484865519f9211632a97d08ee71adca41885d117e4772264c9c9142a1dcc3e88c7918fa13c42648c710f020e5497b923b08a6323421b90de899345ec5df89c918f213c42e58b0b274e211492e84c90b7a31ca3b9c9c927b21ba45f191e7144631e466d8773046128563e88c6c9403186c5bf8a010fa22da2500c31f078a186c4e48b8314022ddc50a8be31709285630d917b16a65ed442f88230b2e2df42e28af3142305849bc4a0197c61f6c5c249f7aaf255ec0c249eba96617524f3c07d00f215f24efc5ff08ca19424eccbc107e22c324e8cbb307e22c024e6c3eb1779270e1f683ef15f526de3be87dc9363242c89287a093530de456e82650ce926760f781f115c9263e6308970931707cc4c2c3e30c6925c6a1791a312ad259e1f7911886530ca4111496383ee07d44b18ae50aee17b4391496383ee07d45368ae50a2a531a02acfa900aa3e5a1d6c27907da0eb24afc437015e3eda4adc48b013a01e4134835706c5255e192838f06c9188631d93948a731de48ea88b126f6188429c879892a3067479e48678eb6219c45886030f3608241c283609103220420042f38df60a14122924b1c32592404682f2929701ec9a2494584d609c41b247f98ff23aca095c245025524ce3c98791234924c62c880ff022d24a607482a9123355a4ae4491581be524a347c5f3086e1a3a342c3c70d09235e142924b077e235a47ac5f50ece1d52118c32d0eca291c89440b1915622bc92b895a800f0c941b04005849a50dc40280b1000a001c11848eb82aa564a223c1d7029104ae37c93e9088e02ec179828705062b0c016812b2759234e1f693c691871e0c32a88c18ece1eb2447c46f09aa3eba440c76524da1ebc4758402909f258c363884e8a7f1e0c7268659086a1eac2ae853e909f1e0c32c91c307ee49b241fc1470fed085e10b920c9077097cb5348398f821bbc36386ac847b08f432e8e448ff35fbc4fe47b983e207bc03f466985ee5982303c0a5014e00849cf46058f021eba2ccc0e90a3912be043817c85b724248fb92ce843329ac302821914fd0a86073831a843329dc10c82a105b616e454342db8c0e12bc535863905b62b2449885b1152616d451c89170b562a8a16dca870d6629ac2da85b1145e1e043b387b924e216ac3c0917b0b6a1f0c33586690ece18e401b82c1006200cc2bc87a90bd224a43fc82db015e53543508403080e4cac1ec91bd1c3e166478242db8be61fe416d891714ad0b6e4f582db151d1fe64c58917131d16668d7965a895f29ac2f984af0b6a16e42cc86390ff2198c2d889330b6a29045358a97122e16ac55247f9947224c42d885ab1526245c5514599abde52cc55f44af8f7200c401a80371592246456d86630d8a286c2cc8e170ff225c452689a914521b0413a84832e4220e4440829d2c4612ba303d5ef14c90a861508607145d1fe63b386632f0e47444fe85791739181e2d4859d14ad16663318f00854308645328a6b0dc61dec53b8767054210dc967890f1196166431042a1854229422ccc63915290a862b787850ece49c210cca77043229ac35d82a116ea22ec44786070b6a52cc41d85ab0b3228dcc108aa48c0f0a843af86bb16ea20fc461884f1176223c469875f122a2a1c37188c10af215dc303822b23f2188c3fc8a710c7228bc28387228c0f046c4f38607285e26da460c395275e2302469c83f072a2a1c52886e30ade4d7c460c7b3136e18e4303862313ce08ac08d483f8ef61dfc543883b8b622942150c60514fd08665358605054229fc41d8a090d721d7c5ba88bb1186213c41f888f221217f45358985118229c45a589570f0e52844f38607136e02741f0935b26de2a542bb82190ce92306287859d14ae169c52888c10bde084c2d5892911ea2a1a460c50f122a15e42bb872313fa18e456a8909145d1e861e687a0907729ac35c8b7511762ea48bd8d2b07a60f344ec934d1401181e01a8033078e5cf2150ca6b0c0a2b8c35c8b7510ce240495a8a6b0c0a2b8c35c8b75118620fc43389010542259ca5083cd13ed0a863028ae3006200d489689d10c0e0f54150460784ee09d44fb934d1339181653b86050c0e20ec9848aa29077181c2cd94ad26122852303c6070c0a166c52b46078c0a186ca56876514222544898803307c60f6c4d889c313bd181630d94ad0eca00cc2d593092ef62724bef91310d5e0f041ed86070c0a277c4d88a151076287a303c035006625144af894b0ec60c7c46086068c0b00cc30289e713b22b6c564883b8c760c7c14446058dc61eec2f9803513ce09dc890883b1072219c469848317b6181c30289cc97b716a451c4605806a00dc31d86048c0f00d401b87630c0d2ea635c92b51dd22dd250dc313002a198c10d872114362a645cec3a30f652dd601a80370ebe181a5a5c031006a5dda442c1bf0272272cac6919083bf03ec0ef817c898f1dfc21b86e50912149c44284c6801f003c5ce4b11801e3b620b9c00f02e52b96007949a95b3003c9924acf801e4512309c00f0c251c8e0078722959b003cbd04ac5801e5dc2561c00f2819))) (q (ReplayFast.packedGroup 6 0x19046df4b8388fe160a5c0c6b30eb247b25bfc1391fa52dee37d96a896ef41a484281b120652c2e09e8b0a96eb3d847ea81b71f952da60668f8c96bb12ccab34b5588b643d2236c04f08da01fa5a9c0411eed2d2e0798124962f40dc0db8fc89617050409a902095e704dc0a28fd095bb011c6f1488581ea221256dc6c92fad0a5e70b830b052d2b2601b930a8e9b1d343a0837c957f0564ac94abb902633e2552c7c30f8a174a551c6930d4612ea404c4c52b8620241d840f981f251321a7c09d069e1d5254bd0a7049a42ca476c32d1575068651581a111d92a4e3c7855a951f0f94aff4a87a0fe585c353802b2c71248e18f83c3136a5cec4914a718322065478c4a2b945637c2535d019207a06dc7be4a6594ca07040da81bf1ee129966fe81b303623dd2002c2cf0009061e0c481871e4921f643e84ab094e3d5252bcfa5098a42f2528c25504b2423a240c4811e9129368ba81d70681291e1ce8402948306b479e472783263fba1d4c3cb04ee1b0439383a893732c444dc4a39813a17dc3c8941e8873055c07684388a73190429c46d18bea1b443564a3184ee28c251bc1231abd28be04e96ec943f1b04982400f8092003a172d1bd0bae0b943f2433d827203cc19e810e93530aa445dc203044121a6233886890b71034ac047db8d461a6c273443b898a56fc404843a843712cc074847502a2465caee951900fe009410d94ea8ee703a423a9594856308048d8804d08f218448d182b113ea55ca3b2c1012c5d1abea2d94b08c3705642be45fd80f25da2144d1c1274d08c65ae82f71769048e09194d50d225f7a091c12322660f8c2fe8c3b22660f8c36e83db1826186c5ae8231185a286c58187650f9a1b4c610828922660f8c3b287cd0da630842cd85ad185d17f689983e30c36287c2fe87db0d5e1dca422d343224e43923b9c2310c362e243be913307b62dac2fe8395078227243b2937d152a11fc3b9857d029e12944d48b548ee708c430d8b890efa44cc1ed8b6b063e0f044228773171616a42d68b872e6a2bd2422c61b0eca4b545bc823117121df489983db16d60c7c3dd8e0110b6166c5c585ad15ea0fbc9a146af8c3644cc1f18a1f0bfa1f6c091839504620f6c3578c85108a22ec88497f2908b4e543108639108a3232357ca1f02460e543c386b10eca49b431c86ae943f44cc1ed8a1f14534c246454a1f8c36287c9848b8e943f048c89983e307b6186c50f8a23a61202e250fc231143e4c2469f4a1fa95a1b7450d8765152a4df423f831f072a4c245348ccb165a287c2d0859b144616b46ac4a239a962f7c2bc8a4b23b5287e1f6963e94371df48b04123a2660f8c1e089c90c361d9450d8c3517221e1c54a863902464c246b3412384ee0c7c35e81229437272489983db191d220659f8b168c6f134c26b86368d0307bc0ae456b88ce15aa070c0e100fd08c6ac383950f0a49b431c888122660f8c30d8765046216245c68c310d021abe18f86ae846316841184881846244cc1ed9587110128569098d5a9103168464442898b4230c2118c2310b7e2204a569587051108c6ac38881295a44cc1ed823118de2c6c14483ef0b7a3352144d13307b60a246374a1381be03842034a1189221be637c84e69403012c026837892ab165c6ab4881a2660f8ca568c2090bf0134132807e908b1e0c93648278286209a411d0dd291e42523edc7d101711dce2938b8885130c7c144476380ee01f418d470ba09a41a4382906c817330ec5cb80b919291c1e34c869124ed131e01b803500623d02144c231098e1d9454a930905111abe13b83c302450a263b287cd0d5e18e43c3827707861c1c091c20f23324e5409182888e0f337c2cb8ce489930f3c84a44c78ee6186c4e48b8316fe1d949be8a950aba18e42638b8507de2bcc2cb8b7d0b86186c4e48b8316fe1b745bb84f10b7e2decbf982db121e2e0445f84c90e0e1ac45c744c7a2f648eca6a8b5317021bf41f58b7715e613c42e285cb16fa131c5bd42318c362724118890b224a1c2ca418b8312aa243c51a87650f0e0e5454a863926122e3c35887630c0622043b28a9526fa11fc1ca861b1392520c18f833707825ed45a989a922c6402c19f90c68ee7186c3b9470b8c361c2c3b9d4a916d11c2e118890f146a1d9454a94a90c724e549848c7689930e544614231940208c426487d10fb61c2c91d8c7c8e17186c19b86f90e161e0c3b2831f0786520c8ad8773247633d23edc4c904621f6c18f88228fb71f443ed8c7c9047132450089c90eca0f0ca41915b104633f467b87810d6e4ba49848cec9047132411889c910461f6c67f48239402132411887db142a18ec74d44c984622804264948322b60f0c18f83371392186c3b28be3242635bc3c186f90e1633bc3b9c6bd25d11c2e3c1884489932724a548be318f108c650084c91976284c3b993d919b21e14385823118e91c2e2648cbb14021dcc9ec8cd90f0a272467386b70eca1c2a3b9c9c919ce1adc3b287d119d631d43c0870b863e0f0ca41915b25d24c2467244c993921464500876509920c7c1e1948322b61c2c65f86b70ee6330c3c092e9261232f23b9c9c917c632fa385ca011392146426487650e163eec5f192130b2e336c6b78ce126ce2a5498e86391d3633ba385d48310be208c4e4870b19fe45ec5e8859719c217145088b1e8e17) (q (ReplayFast.packedGroup 6 0x1c2a724c39d081138e6594859d166938c639f837e9c37386c71c8fee9c37067c7184de3819e036c7d24a2f85ca064c38548c181a6035485f407180e241da0c3d29f030e378c7f14415871e255c51784152a4a50544604cbda2be444a526c5a516351e9e23d84c083631e9caa181b09043208483b47a78e061e9c526923b1979384645d86ac949b06c47088a4d0f4e33ccaea4a4d949a179c2f485ab1c3606c47088087030205fc0838e452fc24cd2722cd331c87067c1724e29a6fe091a58bcb172111386e3d385b90af538467088a4d8af61e9e0d88a4d0b5616e40c081b11c36021c52685e70b7216ac3c087c31c861e9c7148cff2c9d390e0d8955b0f024f0271cc1a5200538c60d590769c5306c452685ab1c364fec9d88b609c3729342f394d50d225f7ca1a885693771cec4dd87ac94e329c42014e1581aa036c0678f088ed348ec3b489f097530ccc0164a71afc2101a526c9e7247606c4aad8a708b032ea484241b1949a16e470a81550bce17a42da81b11c361604a0395e3098116060a48a650e0648ec65e81550b024afc23b9365168e41b40c690889c371f0c3c094d50d3602b270cc1ab1a5e064c81d4e15949a17a46f9cdf30e4e06347f14e118bd225ca526ca4d0e06457c88985c10b9a5c7a526c57b072a29326e9c6d705561ab255fc135027e40aa526cabf0af6279c52689e71bcd2afe2bd8781036245d46e98bdb0af61e043f28e11157e40e26e3cdc7218538462bd87810fca078c0a7857d08ee40e26e9c1b10af61e044f3923b0fca514423b8dd30af9380e7088e149bfb38a473d4dfb9d1a06347394df3833e1c9e393904282170124a2c8085021537c60c781911e9d379e91d89f09bc7066c7994dd3829e056c4f84dd1a06e40a438290329b8f429430f90bc973b1c148744b69973a2da2002c0cd00092c76809819320d129c61ca89f0949b1e04aa6802702060e5458e41b18362583c42b857b149a06c49c24a4d8bd215ec9e881230b8a2d8230cd519148a598a00bc0e7002d06c60d88a7102aa29342bd85810b6a16e42f4931508fe11dc0a48a2b257e045404e835b004218649278a65168e46dc0c681a31e6136a65df9043204606fc83c4d279e923d743828f5893e34dfc4f84bbf977e418c0dc901c977f06d49884b1d93aa0dea172c2e51fed29c60d88a4d0af617a45158972949b06c42bd85ab16c206c49848703149a29c49cb870b0af617a40c68d32949b11ec2f3894b0b050b9680b8705202506ce0d98fbe836306c417287030f021f0c05683f715c10b960d887810f860b942f38a4d2fbe1a4c0564a4d8e0614642e0859285cb06c417285ab0f021f0c5264917998e32dc6628917199929360aa91010d265f7c5b042e583621e043e189e705ca02b20d8c123036128ae1599662836306c442bc5ab16c106c65268da903610d7e23d852285cb1c0c2fb85f518ca349a0d8c7030a3229342e887811b8e06c458e82e50ba213b43f28a650d3e053c42b41b1949a17446e3920b03621c0c28c8b1c83630d7c0d887a3145506c62768973280e06c40cf8bbe86bf1c0c28c835e9b8f1e0430d847f07f21eb43f2873d0d3e1642526c7810e0645d42e285b913ce457c526831b07ca164a526ceb30b721e043f286f713ce0fe45264da98b825c7a58ecda9163a3fa26e2d23b13e136fea888e389b53067c0c68fdc9aeb0fac83146618cc201fa58ec19f163934ce8c190729a5f067c0d2818d1fb50d2e1a5931a9a57124436984bc800b04e40024cffa67e17fa676c1a519d933f60cc81ad1e5531c663881a3033e3c722ffc6930d4612da194c32906c50d7e7eb87050bfd0ca6194835e99eb0c941b14b23a9ce4c6c1bd410b8ea21d3c0854b1d832640fa540ca8106c513b658c8b1d09da2c8a5a6c043169929c603e8a7099e701dc0398580997b11fc33c8a7180f216024edc20113b528ae0a78cbc834306845158a712da23f52676c1a3031a3cba675cec519cb39fc0cc8e5a99bf53b43ed4c7198e23f9266dc02304493366133941d06d24fe265fc2a5056a1ab2162c6930d4a0b1265ec7c302621e34a2d4cbba702028a63eccbb18fa06ac0d68f18997706940384c7d9e7206a47f34c798c8e190467645ff8bfe067c0c68fe08bff17fc0c9904098ef11c422942a7854e4d0263ac6d7097931ce192836498e306a479b4abb9576202a636c2772a1d080e101822691e31ac43ad88f12955315e36e8d3298330aecae74bf38d2e5a8a5a9d7f92cd6374a324c7611a1d0dae1b587550d4a19225a6c04716a52c7658c8b1c969300cc01a80311e352d1e5a68b490c822d1a326c47125151926177910c8c87192432686431ba12f6ea9785cd2a2929965328bbe969b191c5a647398d321ce24f8c78d0681042e08589f0973b035c5ce45ff8bfe3fa25b4cb9d01b62da22ffcfe50e0a3fb2232c0350bfe1194a0b4bd1809a098403f4bcf9f4a41340de902896eb41cc7d281b72051273e4e78fbf20f206dc81741b183622dd25c2cb851abd2f368ba87e50d221a1a070c04901c129ae026807e836329ac0d981b11ebd29ae7e681bd1ec529965328a6b037606e47b74bcb97962f3c5e64b1989ea13c458c4bcf81aa033c7834bcd9e7603247c64bcb81a203640658f10977f410c7c781bd20452ef63c38df297533f140db9032973b41c47c38fa0970b) (ReplayFast.packedGroup 6 0x23a49bc6f12c61233613d8e270dea3aaa3d3c1552dbd1aee23f847b0e410d2e23b87a681c30e44203400f824603843c2800f0696317c3a8854d06fd0d2e3d48ea081c3003c02e857329de1a8c34985bb1d8a12dcafd8b1e801f15cc2ba800f01c21e141a589fd00964f12070c123001e01742df82ad0aea15cc1fd80e10b7646f4598854d139d0d2e1a586bb001e15d42b983f7062b28044fe430f861e0c5403f46bb82461aea070c3071496038402589cf126d1da658983ed15f91aee00785750ae60ab46bd8d79191e29d45258a4517ca287c5c845478ec230c227ad12d185d02de37a80b726d9105636496e8801f003c1a5c78506960e5454a873f2e850d2e3d4854d0ed1003e592800f0aea0d2c390815318110d2e2a3800f8f0a2c9434a80ad0ae6105400783e1069625c2007c123082a23343c28b250d2a02b41e083e9001e57842d1800fabe21b2c8e181230aea334c6498a851ad644ec5c28ae50d76003c8558be91a2a0fb413c910a801f19bc3659237001e49aa20acb250f0a233427a809d073a1eb436486950246105227ac6c923862b54091857507820fa427a85a3186232246ad8d0b063e1dec02e97350b7e2caa27ac6c92386048c61c8c93150a35cc18f8b510ef6389ca018be88947128c6014415882a15d441784f4882b144c20a434b8d2a1d9c362834b2a7e3af22a3c7a30a8d302694e8eb2882b1c7c3c280ad082a40e25e1c0232ebd2e1636585730e421c6c379923d2a7a25ca5a8c6cb0cc62b94289809f2c66514435095490585151e3c293c50a8e4f52592cb1f055a168c6ae4b1f82460ab46bc48cd82463b6a3c5c3f11785190e58f84eb16490d2e00a87670f6e0d2c99444f5919a2b92210ccaf16a20fac60442ad9a661e2c15685f50bee1c0c1fb83fb15c25d1c3218ec7058200dc2fa85f70e0614dc7518ecd1d1a5d1c77c8257028605ac5c284f508423a62763c70315c211ec2c28eb1829e3a5274ed55903c51e2e3c58d3307f60f8c9e987b512e51116222802c979b1acc4a947b5afc237ca3c5cec71a661e2c51583fb0f6a152c50985d50f8a02b44b94a138b7a164a3dac78b0b7e164a3c5cd3307ee1ed4509878b293e3aec75848e998c237ca3c5c7c30f16172c5e647b59a660fec3da854b11d21f0c3f28e9d015a37ca74ec69f0d225f8425e48e99a660fec47497e11d3923a64748eef0ba923a62a68d3307f6078caa18d3307f65f844b94871a8da0fa23dac7031a6611ec43888e90f6a0f6c2e485bb03013ab639f837a91d31c0c699847b10e20feca1e849101de3c643da87c1261252b477a94810da618949cc858527a617f438082df1ba63ab453288e89e3334cc381847b287a053c3da94ad0b091ed6699847b0e063b1c43842cd8f6a0b341688f9a8877116c21d4f11a0163d4c0c79062890312047fb4f0d9e1a3c440df81c11ef13c467c281c320393c367df902f037a418a508c44b14213c2620684590879373e24892ba91d32d1c6e7908890ff063c385400991d2002440c4421808e1fd402f886310fe10826e7cf5d0336405a210c40d084210f2251cdcf1956313c2518dc89d8b0b0420e94391bea146274cc5491de134ce74c8d331d8a11fcadb4f079eb206a48094ec59a663a6478395e89c8b31844b94e439e663ca40df8f529a673a6472295772be63c247868e991a663b140aa8e429d8b34ccabb8ec51c853c367848e992aee3914af98d27034634ca784ce9908f616140ac8f0782b6101a780c759263d3bf608093ca9deb4c24b434eef8a56450a775c12303893ba6561837c93771d0c4dd46698d6e19a20efc08d03bd3b9e1c880589db31dfcb1e4ed3826a514a728c0e51ca12d2e09a8b4a95e70544aec49db827a2bca41cc5f7107126fe3a289be84bf097c4ed41cb8f1e072a764c6f530111cb61f7872c92c31ddc4b043458dca0d12400c76110012af63e28abc955f05ec5574aa7813a2a9a562c78f15893b1e2dd805c9d8b4f4c1f094609d83048c02e4b9d973a438a75ccb2b1652165459a4dd3aad2374a758c54522861752722ceb11daa3ac41fc8eb102b63ae4af4858508f6391275cceb91d621ea47224eb98e063ac40ad847b0b0a3aeca5685c90a313ac675d8ebf0f823ac40919577080e05642c283e508f611dc997917d279e40e424b86d30d593ac675885bf0b263ae41f193d29d633ac475c85bf098211dc02e87c102aa16143c280ad267e37d275cceb91d753af63b3866b0f593aee2df805c9d733ac4381930902465a1c63c4eb18e06101c076835f08f605642c294ad042523364668a629d5f03b42904ead8a9a078a755c85f05d53a7e312805c9d3b550c4b94e99824607147594e978b2e16846634e878e7e476273dcf0703523d8a73ccbe10b2e2f7a6e9cdd322f939de24893809ce3402c0c99062949b293459a4e6f8e025caca2e4e6d9a2a16746844c7985ca06a4693464f88d2193a62acc7918a9289e8f491d3144d39ae49f93f12ab139a6348869905d538662d1859717f534be7338e191a5e06647ea4e679c3234bc7f34e63a2b24cbc90e45418efa1f6490b85409cc306940c68e689cbf124441984b69caf50ec63e4847908e3a2a72ac77d0949394ea33870c9357008c10389aa8777456499783ba859f3e0c167904899e33cf4256907a98ab31546784e51aa025132727cd27032e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133c3af8d9715662ad455b8c4f0efa12943ec8c03121e41fc52f812b110e10d46e185cf1a6207342798ce92f522e923afc6dd0d66254c5dc942d14be18e43af8d0f2972240c3be8a35187e3644b7f939517352ee65dc8bef0ec21db23afc7610ebe312a220c44128dd37366e68ca717fe39546264f7987c225627a1cf4306f1369634c91f29b331dd46cc417582ea15ea6c9c1550c9932f68ac80531e5d0d2e1a581550b0531f683c90d3031a067c0d1906320163d4cab58a7092a3069c4a843ff861e2b94be6417582ea048c1ff44bbaa3a39fa1ffd15f292e0ffc25d809d152a0c944c98ae4897712ec6d283e927090c1637a83052c612a8e3be877b1b2512ee7bc83fe82eb05d46d2805327a637ca1ffc12300ba0ffc63e8495292e05d46fa43ff82460ffc63e85c3197a1f148af81751b4a12ec7be88eb02aa0454a308aa301fe3d5225dd3d307d234ba1ffcc7d0dae12542e18cbd1b4a3df4475815527a6045425d9319073a0f84013832b06c24b841ff4f7d82ea36946f94ec1a7a625ca63ec1751b4a457c6f98155022a0084051914e90e31b749db41759d82550c8af94972ab636942e1817702ea163c63e89c91efa0c4c4388e569efb101c35d89e898fb048caa1915f1efa57544388c7c9efb32f48af94971e521b5c9c096c508ee27a45384f799b4a45c2790c8d3224e3c827bac0e7055e37527b9c47f0af93dc653889729edf0a5c42f83209ed71a5c34f87189ed31c1487b4da59ed2084a5cecb9d217121fe172887f1a4d339e6d2859b19cd3da6091857a9ecf1f1434b869f092a59a2565c0c915953d8e4ed8b0b1fd52cf6127825921492c3e1899774960b2cf458783c716093d86239954f10bd37d65338590963337d4662466780f601cc29046439632190a332c6670cca01fa7afc65924bd3d5e2ee90e29eab1e1c4ad4e318f0e38c43d74f4788f2217a7a1c20705ba0a326fac56119a12b068218f8f038241e2540d4c90a31259e1cd873b0d261f3c02e839b0e761a4c3e785fb0bf2482c4648ac11e863ca40af82c1083a1cec34987cf1bea2a044b34f439dfe0e6a79cc395286538161c6836292cf133c4b3439b8736381409194bb22de357c6b18d5d0b123ce46ac495d8c8e257279cc75b0c8e1b74ba993f7121e0e1445f946307fd3cb61928c6106c53816702805c9c433ce40cb903a9c0b38844fc839b1c0a3ca48a185331e5a3b6c5958c891a7a246c5c64f3f8c721e6a702ce21073638142eb8f29228614cc796d1c9022a34ba702c9f90f8a12642e1859111663ca43a987450a661b5c50584e52aea00b47028f2c9c433884520ca411e7d3d061c69729000d3cfe7a781a320ed36663bc8d989c43388402e4f3dabaa57f470d4e218c6a3882540c087095e59f407d8a809c433884aea80730226386a797cf2f07aa2e32797cba5079e313a710d4a107363b6c2678f2f0b86358469e85891862342c3b08e209e5f0e6c267815f12cd3ca6af08d60979b0f1c5e649679656358464489671ac5133e6b08c89078e30c21cdce990736173c26c85d3099e078c6308d2e899f1014797839b0b9e135c26794bb0f823cdc7948c7c9e6f03bc79b4f3181d23cc4aee4f3baf62354a79bc4a9197e3cc699794269297252ca0c4f2f8736017245dd4e711764c1a790c3ed237d0e6e7978f3107363a6479085910e7a44c2798ce991e623cbc4fc839b0f8a3c842c8873d0e8a34bc1ab807b00e614842e18edb0b463c6c36e8c93172a2cd450d8d469e633cbc1cd8d2f1d321f1479085910e7a1d141ab807b00e6252c29086d709ae282a520c1a514813cbe201966f1c35306e36996c491fb1cdc47e4b6f96c62dbc1e78c1a9e535064a83948112953c8624a84990a31320e1e28c829e3b168c5f44f1b8b4635e278cc0e928213bd603b97ce9d471e1c1a04769848a0de2210c7690841392622f90ee92b70274a0f44bf8da610bc25f48b785ee2faa1cdce9907363bd445b85010bad22de1cd8ef513f222dcb888f18916f22dc2eb4509972a0f24649439b9d320e6c28685131e510e6e904839a8a0b1684245c5a319a510ae1898e4887370e6c2eb8ea31e4210ac630811500424ccc0f1442b9e4234ba1cdcf210f8a12642e185051e3a1644459842b0a661d143a9873d0a121414796895b091601fc1cd8f1b06c65c4cba04f2d823234ba540c38d15013c867908ea328325c74aee8c7c9e570f1c2524f29978e100a790c50928221bcc3e285c318fa59bc07d84090e2a5cba78fd50718f93c7637984990d96282a78dc71708112f1e1c9839100fd2d6e1ea8b5a95ff2bfc58a83f1178d2bfe1f78afe8f371dd4a35879a97772eec5e34eff9dfe177c7464f19aa0e4fec63e4ef582ee27e2763cd490ac235fa762c6b9297129162c48a449d7b44943f783a89d57144c286807e9d4701ecbe04ea183ba51b24efc25713bd09f613e802c9d3352d484385dd2109381610a848a9a671d7ca5c48a7914e5e3a657c4371b6517c62f886b12221302686d8b858bbe41da5a8cd630b1232245228d60964b1a5c34f871e82e71a943a8817324392c7e37994cc96271dd48bb48cd8b46165c6da40b7862602dc4664adfa47627c456f83788f17165c2d08ce08ed31da41f7878a95fb1bcc0364a758d764c5a256c2c1095a129c70243438d361a4c1a18718948b254c5f0408f81c6) (ReplayFast.packedGroup 6 0x29146d98c4717420b6cc1097ae987f0f141e081f30c6a30aa60bc77d0fb2242c903890f1196305c5228db305b6608431c95ef1b55305e3be8d2922a20b1c5ec4b818f0e4ebc05692de950f06845438bef1702315c61f8c8d182e31fa61fc6b30efa0f342ce82d32971305e16d864119212a1e5438b1117df16b404b4a87812e16b45438787079a1df40f982c71d660bd45f283ed04f245442529177300a310a5c0c59d1aa12a1e1e686b30b3a254c5ef82c78f0e07cc1ca93851d6628041838309060628fc9ad83e88343025c1638bef0342368c3dec59d1b1d06866a381a10b3a36220d0c1a103ff167464b41a18f7a1acc1e6895318221b743c8942d048a18e42ce8d8b0eea1d645c087cb05ea24040f997252dfe39a445881a103fe2a1a608c59d17d92fbe6a48d471a8632141e686b312a62f74b429616858f0b1c04b4b9b988e20ac5fd4ab38a4e05945598a44858f0b1c6c082c71736324a5dccc671056302a5cdc2c71a2a4b3c4859207148a2a8e2d68d54867322c43ae86b10c8e0ce470042c78f7a0b1c4c78aa30b5a2c462ce8c8695472c449a58d771a220f343be86e9154652e4360821f17212c461e686b30dba254caf2862317cd0b1e3de82c7131f1674461c5ad1aad0b1e46182c707a6304a163c77d058e31fc37494b90d66323a461c77d03e60f342ce85ad131e230cb0b96ff005201bc1f481191ccd2a8e1e686e92bca1ae46b3498f879a20ac4a986b31885230e5fb92dd17f10686b0b942d2dfe58d43b4802500de3bd41f4916322fa06823fec3d3079a30423dec78303e60e549c28eb31402230c36c83e906220c3451f87af0f661cfc32f837b2fde2f4236cc39528da3de44c74097812e2a8c44a80970b9a34f404b8aa316221e348ba85c5132e4e9436c8d4b19122f8429381231abe1de413c87bd186216246858d5b0eba0c7c24487fc962348ec04b468b863e1a2a55bc25f06c92a8e04b84c98b8a01721a2c7470f5d05c60b896e2812f025c6b1417587b60ee439f9244812f0d1404b817509921b249c1805d012e4fcc0ba44c9868a05d4ab7809702ea4fcc2c94483962205bc241922a893f242c903858b02be47ca241c8c5090505d604b817507b64b4ca6e8d592cca2e34618820f044e13220bac097068a01740ba817722ca32f42e1849f1b2e30fc5cd8d1b0d821d8437494b92bca2a8c79c8d5e893f170c0bb8cbd22ca3ca45c6849f16220a14c08449f8efa5b8448587ef1ac21b042a387ca884f033c88a93ec868b025c1a28427093d1496b2a8382893f35742928345012e127c09183db25a6357c6ac911d18622e343238e79079e31a247bc6472729127e1a29665012d120e24f849d0905149604b8513068910fe21f8a668a2705dc9de4483877e00b21a2c097068a4fcc02e43459a7a35741a28f2f0efa358436e854724e50d16a50809799120d1404b81231abe358c6cc8d3d1a96059429384831aba1b1cab78c31078a0c7c3ae84a50d162f842cd858b246e332424485011a15120e0b281231ac6357c55b975317c2242c2cd88f7224a33245c69481079209dc99c8c3083ab1ad40ea4345812e048c6af8d631b32298c69e85250d8e2ee45f086f52f2248dc31c847d0b86342c1a2849525aa144c55e87370e7e07745e3837c868b48dc2748cc9111e120c6ad843706892ee6ab7882b1861149604b81231abe34f46cc8d630f7e357455b8be111ee2e341e48277177252046189753063e1d74486890b224a0ebc0af91430b865894292937b1ab52ee604b81231abe358c69e8d5d1b322adc5f088f7171a09dc1e481751992026c5dc8c31063e5d4c487890b107a449489083af0412083c0af8d590b8658948f28d0b1ab618e416d4bb99ac60f8c1c683251c0a256463086070f220de47938f4d1ab608ac5d2c53b0c4d23debcf96ff1a1623dc6ad4ab78246358c6af83ed10a2243c465882b18620f8c1c683251c0a2564630879106f25b4c6ad4ab5831a162a447c30b246e41fc122888f05d12ace18f875d0d152ac63c88b228d171efc3454a4582ca46ea47bc64105b51fe63c383950f5e1ecc500873f0cda26743fc4871862623da384c30b20c2242411586391cd2385a04bcc89012e3582311c791048a5c9204bcd630e12357c3ac8d990c460f3404b88711ab6162437194b890e31d643c896c3048a2decbcd812b0ebe23ec8848d3d259e342a3afd2b50f961b045c747098c46025c0ba8395253628044ce87b28c470f3452244a38c822e0204bc0971ac510d61f69749075909ce3ac87fe812f35746448d61012e357c1e692dc812f358c0ba84351546025c6538c991956323436e97f3121e242c46587ef133e09cc60b40979aba10d455181750dba1f6448788cb0ebe372404b8273813a46e4a1786392d29025e21a875f1b92365c55186dd0fb2243c45f88cb146a05d42678c4f09460c7c3848dc30ece51cc3ec890b224a243c46582db0c4634c411585c3260e369c13980968e1318ecc1086b10c421c246988ba505ea02ec968475f95461b743ec890b0fde243c4658175133e30c436e947b285e18e411586231ab510d60ba8435194e326465597f312161fbc4cf93af182d10d60ba84351b2a372c3be83cd0ebe51eca178655048a370443886b91a651d7e3be8ab1189a37343b08a5f025637046968ec4886b05d49d786dd0f2a)) (q (ReplayFast.packedGroup 6 0x22ae09581230e65229e2d18c468e67176c02e472f8e5e3c72398cbbb07a60f345d9472f8efa1ca62d18c391056324a052d3cf014a37ca29fc7270a7e3072393c3cf078a0f4c5b946b59736328a282c50502551a2ea8389728c9304ac2e185a30b2e36f22f8d42d1a9d162e11683db03d1029605297d3014d13d635384b7092e468403b917c893f00ac228422d812e16dc0b7c0970b7207a404b822d09ea360427a8d4702de07a404b85f1093e07cc2448527259e242c903858b156a057c393914f22c63a7224fc52704fe127c2f8c5871cd913d62ce816f812e05bc55142918a1e1b2425e416f812e07a40b7822d83e64e2a0b7c097118607a404b868b09ea1ba42d681f3294217c461e8b9917da44b4142816f120608b4bc6830b0dea5e742b18cd705d64bbcaac809b29ce31c47058f45052224d2116c5ad09ea52842f88bed045a492c0ee84b88be34b3c48587ef0d6a17c4bc68bb7225a2d5a2f8d2cf12161fbc2f88c2f225a19245cf44f58dd216b4a5085f109ea2e643608729062a57946c54729987a2e648968903117e08b46c496010cd2361431c95ee89eb5284967890b0fde16b427a8b8a8d6b1694611912d16f91a2e04b85ad1cd9127e9678489093d08b611685f117420f3c62345f187aa0f4c5af422d9a7608b46ab8e6d259e242c3f78d550a3f1b74359899f2bca3112116cd77173e36d46db8d250ef21d643608e0683d304ac05840b790562f7a058c0970b72025c05b80b1045a048c28f8c8f190a31fc64885270be24c2464593090926143c0f986250bde157467981e922fa4cbc6468497107108b60588c95012e02dc058868b0d6a32142158c7f0912324451486dd23e2243c45f8a35121a149c3dd822d06722dac1f38c128d6b02c428f80968d1752b428f85f18b3631ba28fc5ad190d08b635b875b0c8e35942f840b1812e16e405b8097131602c2070c64711e102c62d681230a3e08b4058868b03e6350c52a80e08d1708b4058868b186a26f435a468b845a02c42d68123063e0f143be8a8f0d161ca40b28a45156622bc5c982772f6d1ca66a88a5b0d6b1b1cbc8979d246e09c4543468b83e6344451980e18d8e0c2cbce80e1150e48da058c0b10b5a048c28fcd49086b30ec6bf8d571a2e0eb61e28732816308b42d68123075a07cc54784350dba34ec6168b8902ca12241e2831f0d6e31b4058872e886b1b74984843502ca122452288ad01622444ba98b92886b354c5c58c2f0d8635321d6c22d024607cc54787032612309c5c38d0d2ff6248a116c22d0b5a0eb45f58be517be048cab78bb5078a1ad21d6c5ad075a345c6a48d5727ce059452288d319aa52b496a948123de35fc3ab8c3b07821de434543ad8b5a08b439894ad0c4a52048f783c1086a0fb428f8165075a4bd4683451f9a32147c39447318b5a08b498483ed02461894bbd8731086a0f04a5d8b62886b0fb4b1b843502ca34ec6178fbb17151cc66138d0d170e018465b47299a4a55bc614443587da0eb492b89132f1d08b64ca85ad045a10d45f58bdf295a1b4c9bb91ef07821ad65ea8be72c6e2f745598bb4886b10d435a82790f7e345c6a48489148a22ac78b93091ad91ad6a5686d31b7618949bb97cb0c4a4ddc9848ba3189221246d64435886a0fb46084435878247ba116c5ad0246229c21a86b507820f1411683c9078a166cbd9422d845a309235ac1f311a6340c66e89850e6110d621a83c507921ad41e483c50b3630bc1f38b8a8d6b30841f38b78886b0fb413c84350b361ad43948d08886b334466381650869234e2cd8d56914f2f242cd8bde8e671de455947318ef2330c6718ab318491b0e32389228317062c4a880708d7b3d4c0d4900a8cb72d4c6eb45e3839e52f229fc3c507922d9228fc77d1055110632d844088571dd43be8c9c86a71d6464841278f22049a0d0c775105502de05b812b8b6e025a093cb7b025502de0d094b30342025c093979d06165e0c37a898f071a0e4c03480b707d1049e5888c931622025c0d085ad06a6303c6d18d391b7a07cc09383c1078a18d4635412782ca29144579257062a37bc3bc81f31156232c5778ab32e0631ac398838d10e227042038bb10d861af46828ddf0a1e5a5ca0489fd1bd2049c8e6906086a7068404b835302ca0c542158d1d17ea368424483ed0bc61dd4453442baf161df428f8bd9187e45421a9c0971b1a34a45fd877d173610ac1a98db90efa234c4859125121a220c1f682792f6a1ccc3be838d23b60bd4589822b06f25c9408e8791195e150a215cd290a7e0f041e48ba103e610aa29fc77d11a6242c892890d1106243c465809d07da5ed43998bbd0a7e18e44848db29623025c2d68b110b3a230c2ce85ad17be0fb41e68c1183e631f218ac1f30ff20e5475985790aee0c52161c2c307d12a1e1c98a98931f07cc070838d07260fa454c96328f7b1dd49e340bf80fe27f405f41ffa336114a0d0c0970b72025c4c781a11b4616b43de41a1931e351c4c781a1012e07fc6428d43079a35046a282c78eb24c020ffc5ad03fe16b41e68a871b12366c3bd9151058e2fc2543c3cd0d66254c1638c10931f2a1c6c08097131e2a1e5438c171a6a1ba465680970b5a36d428fc51f1489305e04b81a1150e305c68a8d7305b619046be4c179926315c2d6877d0fb2243c48588cb240e305c1e283c9187e) (q (ReplayFast.packedGroup 6 0x2de0bb8482816304ac0b780b7012e162c8f780bb0162599436387cf0e7e5f540f984052eb20c640c540b7816e07ac09581230bb615ec0ba80b702e105be0b781d5016e07ae2cb8d3a83ab2fbc0ea80b70256048c6a241d5816e30b405b812b02e2125496a85130c4a4c2439e8c85171234fc6a195db0d8505c62d08cc4816f05c40958123016e30da0b8c171296605bc0ea85db0176173a0eac16f016e0754478417182de02dc0b885c5119905c60b780b7119a05bc05b812b02e202ec0f584f1186907ae09185db0af61de42b081eb02e626f461d8293186907ae2b085db0a3243ea05bc12b02de02dc0f581230b8a0c820f5c12b016e48ec0b781710b8a52cc44a81eb1aa20eb464741eb8eba15849818d4f075a323205bc12b024605c40b780bb03d608741908123016e1f4421a8c94816f1d743bc81230bb651dc48688b11ae2165c6a886390c821ad46a792d3285a02da10ec12b024607ac10e8d771afe048c3be923914f629dc31293090a262e4c6b484f319210876095821d0fa218945114293a47224443f885db226a079471d839b05260f941d74293a022067c841421d8eba1de40b785610256048c2ed857b03d605c405d9477121a22c46b88639043a1b4c14983e527361f3c45a839b091b1cdc39f92868527144c0b9875d28ee2434458879d070a24443f88293075f13a42f2818d0346067c79196531fbd0a4e0b984950da651dc4859125121e28d4b6284b72ab210741498c8f16c62e4418f882b04ee446c5f283af1ace25940af91e522861d14591429389e244d40cf9010843b1de42b09477121a22c43ce83851ae218e42d085db0a32333c2788293260644d46658ccd034a067c88386cd0ed647948a4901107ca087455841eb82561f440b785db017607ac2e743218b2e354a0f5c12b0d8e05bc0f581d50bb616844618c6f0efa223c19041eb8256048c0b785db0af607ac0ba85a1199907ae095812302de05c40ea81ea864333544158bc883d716849848b1919a2123466541d58256048c0b785db0af605d20b8c17102de02ec2cb85c51a1105c605d816f0bb605c42c385ce82e302ec684816f0256048c2ed857b02e205d624a817325aa189439e91432bb63a64b29897282e7541c08c8533228505c605d8cb70b4205be09587d103d104ae09580bb02de176c264412b825605cc61c412b83d602ec0b781750efa05cc0ea812b1a2a0c8428f86c90bb615ec02e8729150a3c740e28967092a1bd41f481711579147e967890d1afa1d744588d710c7235e428f942d0e5d0c86967890d1162243c46586e90efa0c843ae85611ae216843ce863918f60e144158bd3285a33ec21b9061239e1502190c5a11a0107560ea81eb82e6351a0eac0bb02de1ccc05d816f025605d42d1877d0bb607ac649882b03aa2fa4185832083ab35e405d816f03aa147ebf9890f117e232c44384f10dd235cc3978437291641842658683045602a4833870c83ab05bc64987832fe6243c3ca872f14fe2a0c37d81d519a65ea45ca8a5f09e635aa0f5c0bb03d50c863fc8eb30d76186a095c0bb02561ccc0b7412b825605bc0bb8a8514ce16848a18cd283d704ac68a417581762a2c0b74173817604ae2d1816e824f50b431c8d70817717340b988ab03d6147c05d85c3130a04aa05dc0bb0256176c2e18127079e0c8428097510af605d44a88d4882eb0f6c0ba81d325810c8609588d50c92165c3638a91064224d2324c5a119b9049e2e18b990b2e04aa05dcc2d025635242e187350da6192442488a70b2e362449a97530176243c51a812712ca23dc45d8d850ed658ea424c3cf0da6124496989b91a8a165c6c48d8510922fb239ac5c31a9204ac39a88a70b2e362449a8cd7024e361c320948511b64424ba948a78b2e362a39ac64925a60f6cb7594dd044e165c66b8dff1b0919262cb8b988a3f04ac0f585c3115d07ae09585c3119a04ac45581730a3e19242e185a10b2e07ac9848941198d07ae09585c30b2e354c2b081eb0e6a35420f5c59725a60f6ca5d8d4d03d6354239ac75d0ac21df4bf9890d11621e6432088ad024e353a190c0bb2f220c2c190923708fa09945568f6f0f720e4c20346498b861ccc0954595879a2d6a28fc5c312aa04aa282cd7b082b22dc5cb41738a3e1b2c37981730f824e6c18997e907ca01b43b58b0f2e9e4ffc494826b005d05ce324851f0de622ac09583132f3e141492084150c7205cc2e1898f114e1df42ca875d1ae223bc88487d90dd638622cac77d11a61654650882b17f105ce0b9920e8c931894324451f8e6a248c24888ab0256170c28f936b121252844c7c951130b165c61e49518b2e24d664b8bed0342362a484c49126d65284456c8ad119b165c61748ad8efa165c05bc0b7190d1ad679d8d532956353228fc5c30e6a22ac09594a12f3e147c45689088a3f23343be97f312161fbc49a8597182a1ad41e6851e926b5fcc48587ef0efa267c2cb86b48e6b248c24888ab0256170ca50864926d61cd42cb8d8e8e6b0f949f287350b2e312239ad3e70bb63b1c2bd89350f7e0f1418f8ed71afe1de439a92571aae2fac0b29702926b165c65249238256170c74b49099aee31043ba8c9b10562fc2478c5a11841234e5dc8cb09187168466a48af8bb63302456c597187a36345f686b312f6528464b48ab8b8622aa453c597114d) (ReplayFast.packedGroup 6 0x111618c8313014e1b248be806f0506100c1f487c1136655a2210c1eb06160c5c037916329660d062ac85d50d020d049e988a683d701bc0c088bb03d6248c424892300de234a1d5c9d507050a0e37886f30ba907ae45d806f0302112c41985950506061c076923b075601bc0c0887f0f1a1f9434881eb00de1742141c5031176112c419859512220fa4037891901da037c2e985d500c60604788828326123bd2141c87f1252108401c82ef1cde0a0c2978444923301bc45d8833126924460378181081203b44848ef522de1b32484c87f16de05ba2cac44b0a0601bc2ca83e90d8e2ab44f548339232112a2cac44b00de1024a5980ed0e422c9406f807500ee17542e98aad2f5a1b147044523a976164a225c941134a01bc9a38de71212140c45d806f12824d1c91389a52be607e44b389550a4601bc2ea85d312a2165403781811e1a24449cc9211114e112cb4494e7264e20ccb4d4911830219e443f891092ab22ec281806f0baa25442e986d312aa01bc2ea8d2b12a1259e45d8503121201bc2ea89412be625444d285d30d8e2bf44aac4d326761cf43e6495180de06041f486cc928301bc48488bb126924465a085971675140e45d806f1282164c281806f11761b5c488895101da1742488c50300de25449a389108ba359e4a1a940b0ba1254645d892300de24d60c081868a0701bc45d89410b2601bc2ea88bb12821b5c49a85032cf125061f2802f268e102249ac06f0baa124449188bb0302061c4d28c7509b23c3475c49298e02135c43f84209247242448cc073257d242645d806f18b606048a748ef8e7655a245dc90911760fe447748bb917601bc477934701ca24464d28de691df23bc461490980de100420288f181ca5d9a477d163117623bc07ed2ef2476009c07e937f2caa1e341c148ef80de2bcc20348bb80de06042ea85d311764d1c57980e52ece269474f93cf2b324cbc56a84910046088447787c10da6465429f86ad0e020d02477c3e90aa5234e0c08552919b197c6f948c380de06046f948bb80de06046f994e9080d22de8558ad50145040e098802702065272457d5772be5165627187930b2a0df2456c7531ea1229e2258a928e67135c79846d580421f3a330d39b0daa4f5cab443ad9cd248aa058c73321f501be058815300dd04be83e8fef1f1e408c9878009210101be45683ad016216cc453812f231e074c03795772baa25ca30bc25115b901be05883ad0b9616fc2d985c9025e463c0e988a712e65f94037815f2baa50ec043965300ee018c2028a530c2e123c1e0844f048a3a643308be090930fe40c3412f909222bc1d683f9025e22d60d6816e915f04bc4248186825f0eb409783f9115e154a097c0b1025e229c74e48af914e55641d6916325de0084acc81e2915b0e541d648a78c4a229a455c01b07221e4c93590070dde5e14b1980e9178d229e05885bf0b660172017d16f005d2126a7483ac90132afc5bf47fd84aa097485147f1806600dc80647cf8f263ba20eac1d5033206ac7ec479d9ff606a47a5478b9ffa064c8294783afba1cbe39781ad835a06ac79245538aa606640d58fe28e6b09fc997472f9e9e06a48014553a0b6064c801453fae8e38d4628451f8c4a1f4c36997d8899f357c26796f0875b147c1d680b10a7e154c1fd83e5025e47641bc833105c204647b881e28aa714fc05891d90e7e44c229fc0b10a3e04bc3c981531d2a47643a6873f0a7e0fec1f482b32d3a25ca29fc2130805147e200840703e60eb405885bf0a7e0ab428f453f880e075c0e980b10b7e1cbc20083e5024614fc0f881f3075a1e4c8ec83790ea6156c8c384c90aa64f3c43f851e8aa714fc397840107ca101c0eb837929ce048c1d684c923ca154c0f981f1230e02c48ec81d30a5e0cbc50086d313ea12da399c70521fd1cbe10984068deb1bd485f453f8162101c0f7853f022d1ca67fb8727833e41ca340c73d0e961d143a7969c89e70b3485c90a505aa3e921d6c4f303a629c41d694d712e50eb627981dd0162074c203831706320eb4a8385bf08060f6c18586810e5227da1d6c4f303a6101c18983ad08051b0e3c28f650ab513ce27981d90d8613cc1899559229d13ce361831906160c5c05884f303de1c9c0978bd10e535e141a047279c3a02c2366c48302dd13ce27980b08d8702c436686c28deb42f47d290bb10124132366ce8729291b0e058840703e63aea35ac69922d519866b191531911081e10396ca88cb18bc92f425784ae119232fd2bf023201ccad14649881a1164a14843c8c63068c0cf8f048c5703a448c44bda88e12f450b921c8bcb1e5cac745958ea6156a2c5c7c70b16587a1a0c793068104fe0a3813f1ffd162ea788c1889e704bc0f142d180820b4217fc9db09e50b4616882fe8ae71a8c7b342938ffa320c149456185560af4356454199da33f4710453f81fa476228fcd5d0b2e3542289c1a5033e3f3a10ec0e3043913ce5858f6302763f3226ac62b075513267b0862f0755120e29f87270b29087626a821c886b15d42b9807e875f197c3304205840a4e1a1d6c0b102a60fa21cdc20113550816102961e8643119c31842938ffa30aa10ec46f0a4107ae3c58ce683ab413c0c98ff883172aec76941759ff641440c78f4a82df05bc82d4171a91e09ac3678e1082df37c4801412b82b615f205dc6f52c99)))) (q (q (ReplayFast.packedGroup 6 0x61e2ea84210ba500e6017805900725284aeb414da94200ba050c5a3166900e602c802f00720f6ca508f3c8073061c0a68059005e1f1c0379459031201640178a71231e48ec3eb8087074a01bca509243274a1e349bf839127f650ecaea965307821a4437e900716d205fc2de8c7d09ea028417883f505fe3a6401c882d03d90626037814d030e016401794a128765754b2984050782062405ec0bd1abd0626abb8e98829b061c02c8087005e1f1c03794592942575403a814d24764dfc3c6900702fe16f405089ce829b00bc02c94a1287610141ed83c114e2463cb298187010e1f1c0379459139e556c0808765029a0dbc0bf8757038e16ec3948e99059a357c6018bd717fe30143ba86b30dbe52e20c3c059005e01bc3e394a129664feca1d95d52ca61b2456a807700ea018c35a8b250e3e1c841f285d50dde19dc3c98aaf0c1a12da08cce0d1d1a06247394059823200bc2bf8059023201bc01783db07f24d1c91388c508d901660178119030e458c462924b1186101c02c812e897b03ac18d446da49647cc500812f0d321aac544814b020a164425e859287cb174c90c85d68757544c6fc8e7f034e38b21acc52506f9025604a858f02fd0d0657595f4857b03b48c3413187a60f54578412f86f2538c123411982321e0c78f8119805e218434540bd96822d0c96e8b4481431d94098840726fe17f204fc6311cf500e697f812e805f0464017809f00720fec2a94039813e01bc01780eb134a0ff49a38de7005e0284a1d8303013e03ac0378087017a0c4c15282af07f60bd428f80390b1e1634af989a507fa4d1c91387c50a7e32fc2e88341099e1a044698175a1b6177486c40a1805e027c1fd872e813f386c0178039013e0fa44b997e1014228ac04586f8813f0acc4b9402f80de05d401788f129d2027c6f941c7a38e5164174409f80de00bc2578101020e2f0c0ba83ab1c3601bc0ba802f00721634257801b0202071c1ac858f2cfa15642c684af003604041ac83930722163c15e83e509da175ca038793139e293404f84b7178e11dc236855a89db0f9415e83c1095e040400d858f0f8a16ec276809f096e2f1c20e847705823a64a2b8b5089db504449f82f1139e13b21acc0e9230e3c645e3847b09fa22ea0e3c06f005e12bc00d8bc3007216342c7967d02ea1f140e3808707220e4c1ac87210cf657549fd80770d922b5425b83430bae4f7c567467b8e42433445b8fc712d21b521acceab1e31071e037802f095e00e42c78175038e5754b2983e900ee1ad4390930906b1071e04388b70bae501c45540fd996a0fc4398402f82ea00bc0e3916301f90eae1c8878d0755071e017817512e60fe4b0781c4805f05d403787e3107221fc9a392272ece0fe407680df29d2071c8b7802f0cf5071e03786cd02de3c440e388d3996a1f563ea8730918753a40c348398fc605d4037887f244e5d9c1fc80ed164a1ad43909709107253a43664839a2de0d6641c835890ff05d4a7481870fc705d48c787e310930fe439747e382ea463c4b946f9ad624b5233dc67b121105d601c817500de101c2de934724764e9437f87e313e21b460a58102808f011c021901a8c531c84a21871e8227044c4b944bf88b2118c776417582ea12fc08c8552868319e433d86f90c521b420bac4bf0682101c08c80391186234c1f281751b3a4f3a0bac06f115e489c9a381748df32a4c37c85d682eb05d4984867b10fe2122469c1c5080d21fe43f8d770f2e3d74836818f202d230e0379227007248946ce81c4897f12fc20395d70c4a0712340cf5721cd174626b8eae897f0464397806f080e00e408c84bf0ba259f491383e92612306c21688af10fa212466485dd1e0d17462e8872e897f00e42c7806f2cfa0d042039227268e04649128a891d5e135c340872f07d24c2425f46819bee01bc5e187c50dae5cbc0838df7231601bc9a3868106f121267ad81a920291a06a708246868301bc203803906821a0407281f900ca212245dd33b0bad229e1e983cd160121263e2920b1ece3c2c2c886f327c61b24b608a0b265d20ce01182208fab0fb457f83d313a10d06203868100de12bc00d80e5134a575c043967d116e0d02340c68102321cba340c68100de101c913934707d24c2436394950e6e1cfc3ea871f0e4220a637786768fab489c9a38a8906f91a0608c86810e5d1b5656785d68d03101c2e8c3e50389165631686708ab357541f493fb00ee4c2441445058a0a270c4ec452f901a0cf2291c46908ce2d5208cd5072a1a04648a744ed9d322caa225c4ed1681046601c806f03d60464225806f15e6458c0f5893f0a072994526444b82e600e208cc65f07ca1f5408c969f257d111603a807929f10d063e785d683d703ec257403980de07ac01c83f707fa0604a748d2e807301bc1a081eb07f600e4469442189c2212a156c2ad03610d06461803983d601bc01c828381d6316a01cd16315be01bc2e985d5080607ac2108181050600e48b181192eda00a43e7428380de174c8b1834103d60a0c2fe81170052006c36a434183d6458c181830d1b8a458c037834088430acc32f428383d601bc141842107f6148cb6c89ea884301bc0c08421030e0a0e037828303d60c4c18c917d014e1b2422283fb08961f04477924488970fec18984831dbe0c4c1fd831922fa029c3648edd2ad1) (ReplayFast.packedGroup 6 0x42c1d580170976594c0749411010e11ec028869b0ea216ec2df943907fe006c0be800b06ce0d8c46f92f92ee9002e34d801702160eac07484bb2822594c08c812b0aea11ec1ff804d00ce1c0c05e960b29f604dc29b87950d4617d434985fb044a0fd47328a731bb2002a09bc3ab0976582c09b8e2d026a391a09bc1370a25002e00582c1006e2b744ef88191c962d2c717412b82160eac00b84bb2ca6046423d80510e861ceca4b89e70256548c73287ac82173afc08c8051002e11ec007812b068203a40e392cd05e20a3ca4b846d1bfa0b042fb85f9257202f422c857d029e53ec0058133058200dc4dd870318be156418040bd9d0a067c71b4017817a005c5de8222817b02f40378017177902f608c8051017a003c70d40bd86821d0c39d80170f5a046402882c1083a1a8c05e808722be32ea05ec4bb07ee042c66f80bc82171a6c35287492a5e042c1b782ea817b1d0c34d87e50bad005e05e811900a2005c2c5800f0a0a33aa2c5c119017a055423f80510af9005e08c815508fe1ea402887430d361d442fa86930bee1cec11184ed0afa005c007871f0b070d841358c6484474f4c08c40bd82321ea434d87510bea1a4c2fb80bd00de25141b28c651d261c7a05ec34102321ea43a885f50bf6088c08c94ed0e9e160c2a688d119fe046423f80510e861a6c349873b2a3224fc00b8cdf0e3e3774a0880a31b7e008405e954d1c05160ea78811900a20b0420e869b0d4a17d434985f713ce319438f97df0bfe071c236920327f515fe1c7806e8ab3162c2ac4223928a0d941b182b7044505160a381451cf915667418eb48a4b38ec74441198e861cec938405180a2156429281188ab31564160841d0d2615fc2f397df0bfe54644648b608aff160c028857e897712eca8e8e5b032238b22c5c253049a3a422acc5590b0701446fd45598ab214fc17884af00360b0420e808700a21d0c34d86a30e7615fc2bc85770bce005c65d96311bba28f22bfc7430d3617d42fb873b0f5617bc3d7847d1cca3c6445492f28ab3014408c80510a4914fe2ed85b303d114961a085058e861cecaa1966f0f5d0146160841d0d461d3c2f58ebf0bfe1414acd80508a0b17a495e873b0e861ebc29f82c1083a17ac2ff8ebf07f2149476781810b5216ac65483fd0ea257dc75f869b0d4a17d434985fb058a1c7c467836709063b4417785051d6d14fe352875107f20eda292c6a30e9e014228fc101095d13f6052863500b113d662e8d5e89db006c03281148333398472e81991d01133e8d4800706f21e44b7344c78302503c8d6421786163d041c686c5013a3d040038f1306f21e4410b4491871a001a210ca41014b016405285fb0bee17d434d83bd0842075c4d2814b244e4d1c94e80e501d60f8431482230bea17dc33882c1083a0f841fd8ecb1c7e2e3a236c3412fc2071a1b6c69b0d260db438d444b80d2019c48343bd877a01641f180a50bea17dcba38d1f0b46196a1dec0a513660ef2210c0a50e863c4c02c43bd8d361a4c38d840706db13e438f434b83a627820f6c325235210841bc41eb8f26256c2a891a883c729443fb41dfa0d640d487390cb110a4302052c059014a07761f181c4831357e4a18943e829b155c2a8897e817b190c22540a583ba029405e81dd08da05348a7955903c502f602c846d03be07740f683e3029a0f04630899b03123eb48a78c612ab206243998a65017a3a643d38d931cbd077e0ee846d029a181c8a741dd83d611b402c83d706a207b41f181df03ba1d342038a7101f60db402e85bf0b86025c1a58e990cce50621b6c6c906da0614ba687112ca10db62c794c92d8d077e0f5846d00b20f5c0ef835b06a207b41f1814d27f6101c2c987c5008a077402c83370b1e16fc2e1809715023a645e587a702aa160c2638b8308ae41d43fe87f70272050c81141eb80b20f5c0c0858d090a01641eb8181105e11b402c83d703be0ef463081eb0696273c1b68f5b0346421a1dec05907ae0604417846d00b20f8c1de894b2a8612421dec5d700b20f5c23680fb13c202540ef81ed07c60ef4a6497ad1b26124674c8f28877b01641de846d92e61ed417f43e5954a0f92210c7912d4e0d92202c6c50d921824a75872083db07b435086a90d32229417fd80b00b1078e63081e283db453c02c897306a207b435086a90d320f5c0a6931303ba3d0c20341ed8d421aa434c805903da229417f83bd86a2101a17fcdf3029a07b435086a90d325ae479895592ad21aac02c83d7013a2f0c0be84b7051a04249bf86ab0d421e4c49984e70bad07b68a7805907ae1a8434c86a9262605f407d8972829b0f8402c40a59cea0634747405980b202943a886a5005e07b41de814d2ca61a6c349943b0bee17d4aea807500ee19dc38e97d50e764ac417f43f58b161c6a17fc5f50bee3b74ba38c5107a6196a178c2c1083a4fecb2985fe83db02940f680590d4a1d44017921d2ab21d0c34d87510bee17ecb0597e123be0d620f6c3d9005d071e905805c83772cf454b41b5879e2c1a0c3cac1037606d47c240a5814a00e42bf802e814b00bc05280392745029601780391b4a01bc01787c700b20f6401c9459014a062439986bf038e124425b88c51bea174c50888cd244e4d1c07295992b5219e411089a51ba600940c395d0838f1b2437988a515a906262ea8eef0bad)) (q (ReplayFast.packedGroup 6 0x1ad40cc8d2f00de02743c38629064a0e3c9b7858506f61ec410a8f5e8d6b01bc3568ea109f91abe35684fd00de3a842a046ad80de14fca5f81c68d53291c27e46a5859a42e2351c6c10f9515c61f7885281c3083c070428180de4f0c0f4427d850209f22b6c56d0ae227f2160cb3f0582329234dc30b246e091473446939496101a343c4ad23c51a0641d837e860b0c14282929124d519f617c81e88cf75e7433d9236846308c461a467b8a2e14545e34679a2de25349e1416382c6059458646738626455a32dc37f02ba217a0a6c16302ca2c52005c00b029907ae00581ea875b002c1d64039801600e2315c00b0c550f9600583e48123002c0484171801605c22b0c00b0ac1194600592e48c87002c5c0463180162a021a7c00b069d18a60058f548c1b002cc08460980163cda2ffc00b163d17ee0058f308bf3002c4ad45f780165cba2fac00b2b0917860058c18854f002c15345dd80161aba158c00b05610ae600582b88ba3002c34344a9801612a22e1c00b2b49137e00584de8b3f002cc03408f8016023a2c5c00b0b3d161600589be8b07002c41740ad801602b22bfc00b27c515d600588a48ab3002c33e4525801648aa289c00b2db91436005968e8a0b002cb0c44f9801647aa27ac00b1f591346005897e897f002c26842df80160b7a25dc00b2b050426005810886af002c1ab44ad80165162242c00b090911b6005945e8897002c3cf443d801646721aec00b06b90ffe005942687eb002c8da43ab80161ab21cfc00b0ea90db69bf8781274a4e8c19686f72c26447cb2a836c86df10dcbbf436da4be1eca1b5d71100dd0d9e206843c86bf0be403743459bca10dc6d041b5879a0f545b84131826206d457b413180de04c20e3c5db038d0d0e1f783f117890d061f78060860332c41e48bac85e30c941bf42c582360e5492587b3118a3d7a161c0fb27910b060b1888085071b6cbaa4207840e091a131cc0d07d632ca111c38d19e907fe005973082d71cfc1a2415b94021f3a0a2c67303fd04de2f585d082570e14404411984c60daa085c0cf138902f672b8d2e80a31b04518401787de2112005c00b002e3afc0e2400b80160b0420e85ff0a1e04da005c01705821a6c34980510bda002c38c81190445014675f80170d462d849058ee12b3617ac095872e8017002c2fb85f50ce2005c2f6847f0685005e00585f7002e0134027844b00a23b8c5374051802e13b400b806500d2014400585850a4a177c53140178582107405e85ff002e11ec028800b0b0a056c75840bd80a202f400585f50bee13d42d0810a817b005c028800b0e7615ecabb9349017a3a2c0a28ef72d9e0d7c2dd94950b25051616084a70bc2332205ec00b245d005e028800b0bee17d400b8eff09e9005e423805100160b0420e85f50bee17e43388145094217fc2868adb1cca13e4954844f1dfe005c05e8d5b1a163bc420688f3086e05ac7bf8e88828b014475f8eff1e51014602881450bce002c225804f0096551452a88c70036006400585f5154229f431e8a68828b0144160841d0bfe0514141951909590a0e00585f50bee289450e863d14310516024804f0fb60b0420e85ff0016112c77b8e23094e320450340519d7e05142f380508447002cba3800b0bee17d462a8cef252a33da0a2c1450d361a4c38c8136828b002c028869b0bea1a4c2fb8b670289042e00585f50bee5422028c5ef026e143c42b85ef026e143c02885ad16c101462f78051026e042c6308cb90a2a141c00582c1083a1a6c3a885f50d2617dc2fd85d9241659bca0c950700f20d8433b8acd26c5042e2f785070a1e145c11182830b5a042a141c5d9241650441a040518e861a6c3f285db00a2071e2d9822c821704dc2878b6080a317bc4458051001617d42fb810b1daa318465c94fb05860a0c38185070a2a176490594192a0e01e41ad8677038d0a0e00585f50bee19c4a79828285870b0420e86a30bea1a4c2fc850b16b2271c90585d8850760046be410b8bde04dc28b850f021628ac1a042238b4e2d82085c13700161a6c349871b06da31641358b6124162324a08810a838f53cc00b82c1006e10747468ecd1e063b2c0b587fd0ca102f605e8ea704b23aa2085c6a50ea21a4c0854137801604dcba341458e3e19c209bc00b0bea17dca85813682570fe41fd812a826f002c2fa85f718a504ae005869b0bea1a4c2fb871f0ce2360a08cc4a71df1042e1b282c2801f15bc00740bd849e093475a4051897e0b0200bc1451a423a22005c0510232002c0ac8017253a01bc1ce87430e76042c3d68b6d1339005e00b800b00a21d0c34d87510bea17ec39d80bd02560a0c1fe806f0f5a2b841b09633119d04ae349869b0e3e04ac1c7810b802e04643a187510bea17dc39d85830f5902f600b8119001605640288751021603ac05e410b8ea2014408c800b002e042c160841d0d2617ec162812b06c60d9c3d4839f26c504ae34d86930e3e002c08c80510bea17dc39d806f268e319454a410b82b2039405ec1f9227a01ba00bc119001601440078bab0d26002c1fd869b0ea21c7c00b8ded13e5005e34d800b0d260fec38f857f0016046402887430bea17dc39d934707f231943d6400b802e002c08c95431c66339200bc1190016055400b847b00a2003c2be400b8216014434988e100ba0464a76812b0aea) (q (ReplayFast.packedGroup 6 0x3aca14dc963053622a400a86630a1e007cacf903885230e54148429b8f0e0054336866f053628ec14e856f2b3a280214ec78729220a6e00a87a30f4a258c148c04b009a38c200ac50f0d925e1c7b58291096e0054034801f085e0a6c3b395d0802b258c00a429b80ca019c0348f74802b5e1c2878f6b05221b2425b85ef0af215dc14d8067003e54947ba801485375e1c28785ef0af215dc1878f6b05221b2425b80e7147e099cad0842f004a5392126c7b307fa17ba104c1c3155655920c1d19f0be9027e36086a3120a0a6a044c09d11da4caa00bc0891ac6005c6448895013e09345c6409f8112358c14e809f1aba4ab402c409f813e2f8417b8d6107aa0a746188275133e58044818d59107a22fcb3981830cd2332410486390d9e568402c429d802e5c44644408981121b345954089802e3224044829d1aba235402e429d8112352c0d7801719120a741eb944f0b3a35841f38678853b30c40448d4b013e2f841f886eb0f76005c6448a5d14c21f7c487890d146a16746b0812325a6357c6ac87750a5a0ce489792fb10a60e1c12c852705f60c82044c29d1ac2005c64480891aba027c5f083f10daa242c3f7899f2e2230c214ec29d002e3224369938305d9022600b8c892942005c644829d23f6358404f8be107e21bac2c48b8d01120f5418e4089971a027c5f083f1035e1f5c00b8c890f8e022468580af2be212e408d8d592e22539c618820f0bae15347c892e705890c766af87751e01022628084f50d921254a6185ff011216ec8d2429d853a3ca4ab782ed8246016214ecd5d1992027c5f083f10b124e34487883d117e57846b08123049a357c5c6827501360bdc334829d225e18e410491e51ab1093600b95ea813f0bb4794831d05da358404f806f049a358c618801719120a143068d5d133e240c47d8a3522120cb417993871ab62e343bd86212e1a356468586cf0a190c7602e82ed802e32241ed8017223a3222126c09f03e345ec02c409f802e4d346444017813e005c6188325071a476404b409f813e357400b8c31165607c46b183ef17c6242c892824d0c720bb45c6821f1ab2191c31d8d5f1ab6048ca16831d1ac10bb659581f11ac60fbc04f8d5d05da2f8a126cb2b03e2358c1f780171862027c6ae8be3121e28d436e83bd171a01446b08123049a357a1dec589043e25dc6ac82092c42180c6b0875b146d093600b8c3107c607c46b1809f1aba2cac1f78851121644944868775064a16244338d59043e44fc5c641f1813e357400b8c31090a09340f8935d1abd09362a281b083e3005c61887950f1a1f0c04e838d133607ac2ee8149077a33d204fc67f0fae027c3e483a50b120f340f88d5f16a21d643e5890111f622c4884801718620c946af87750d9a2cacb1683ef142907c600b8c3103e2356c32c8bbc83e3027c1e686e30ef607c469e8097049a2cac5c683ef25d643946a5890b0db6449418ec7a117c107c604f83cd099a1dec34a80171862027453187850f5a1ebc3378663001e02b421a832906c642ac18e8d0b2e6a19cc0f88b2a899b005c1c78c308507003c9d7424d9a7a025c50d8b2a813f358400b956f1861005e19b8283013e358c18f87bf07de093469e877d002e357436e84ef23d220046ad890d1ac2048c6af875d0a71005e04f8d63049a34f43be83ef063e0cdc00b84cd1ac1005e04f8d63049a34f43be80170b82356a00bc24d1a7a027c6b186e3002d09361268d5b09de35742a485471ac217062e0862517191706531809f0d8e085c5f08d63078612922a3c549013e358c1f7831f066e13362a383c7099915261268d5b09de357404f8d630eea357c1ca8e4d0a9250ca277c09f1ac60fbc2c486dd09de1dd46af81231ac225ec0288be12dfe2e32277c09f1ac60fbcb8c91e8849b14dc04f8d6307de162452e8a610dc61dec2778d5d23d22004487890d1ac2232c45f88b10246357c3ae86412d4a37acb5097ab0f32093406d8387064113be04f8d630ef613bc4158be089df17046a5809f1ac61dec1f781af0db62e34a419257122613bc2dd8d0a8db71f1418245c1813e358c3bd86e3035e0c7c0b492eb078e0f0c7908d61171a2f843e08304813f16249bf8be10d9a4e9459586fd0dee342c6ad809f0be616f40558d4a850701bc595409f965634f4b8f93a50d6a48ec2e086a11ab6342c3bf8437013e057c8f981611911027e6858b2b26fe2f84057923b1ab630c4a598d5d0db6027c644827907d60c7c8a092d7023a217456f88cb072a0a0c6af409f9a162cac9bf8be1015e4e8c01c92e72a0e0e54538809e8db7342c595937f17c2079436d8c89112a071236dc27907d645cc42c92d68dab488468585bb136e34f2366c35f012d128e17b84a285030a0411646b593361e349d29725064a0e340a48ab68d5f1d643ba96e48c53158c91b92910a491856091899700b1126e1f783c71c4a1a1447d890b22450db60d8836c87270c949d78bbd13263dca11ed2d50a1e22a43b5849320721c84377959f08f2009433b807522f9085e11e830b246e41fca2a8245111e0a1c1748eab093607bc1c98bae842b2a644fe871e8177085410b80bb0d9601bc0eb8313265a133e1c684ce842f085c303c38d00dd0c060148614836b06d41804217842a075c037821708010856357821527f6181c69742158d5e24fc93586ad09fa) (ReplayFast.packedGroup 6 0xfc86081591f4a0b5417485370106073c09e952d130e02d40638de31e92130c56c90bf217a11ec29094fd086e56a49598998807f3e9416a8537027614ec9f790bd1036206441a88072a5a016c6f18237217e1874ae64035807e00d40b290c0806b00fc01a803b0a6e03e481481d3209a03d40ec81af027614ec85e82450242114c40c880701d100fe01a82cb007603e481481d3209a03d40ec8fa5035e00fc860813b0a7642f423790bf1bc656aa01fc1d903a641347d280f9205203d40d7847b08e242fc85e95c3100a205c4e5816c806b42e40ec8fa503a641340e7803f218200d4123861d02ca11ec23b84710165059601d8537027a186a01ac03f218200ec29b80f92052074c82680f503b23e9402181af027a00ac0fd8201211e00d412192b9217a186c041847b08ee42fc85d95c3081a200a059d0bd217e42ec206843a807f074c82680f9205203d40d7813b059200ec29b80f9205214ec85e803f218604ec0e9904d03b23e940e781af1d86201c07486a7217602cc23790bf03de0782059c0b3048e113420c8a3900dd03a67d284c309a64fb46f190be816700ac1218450807f11cc232862f093d00ee0e781d3209a06bc07c902901ea03a4860803b1032201c0ec8fa502ca42fcae190bd009e378c85c80832aca4294a9682cb007e1ee42398443218620ec9df908e807f074c82681af01f240a407a80e9218200ec40a8165217e21a40ec8fa51032201c0418de3016613ac26195c3217a218c09d83bd2176078401f8473218607be12e816d8c0e42ca01fd0bb21821134205803e82cb42e40ec8fa502ca05b4026821c82db05b40e787b882db05940d780f92052074c82680f501d2430401d881910f2205440f81d91f4a020c85c8043039e04f422b847d08ea11bc85d90bd006e10341d883670fd6130c30e8dc703f638a42e7858702da01bc1d3946d014a42da0b2c1af01f240a40e9904d01ea03a4860803b103221e440a886303b23e940418043039e04f42df85cb0b920594034845708fa11d423790c3217642f44258037081a0d9c3f5861d1b8e07ec1238793091e1eac529828724d24a5421141658b7e03b40d780f92052074c82680f501d2430409d90b903b23e940e781ef0f7229ac85282e905aa26440b284b481d3074c85c81d91f4a073c0d78ec302b209b407480ed00fe29ac85282e905aa26342a585450bf201ba074c1af03a6076413681cf01d2013c3dc40e983b242fc6f180f92052074c82680f51f4a06bc09e8ec3217a1bd412b845b01d2002440c8ff713960d24859426d88f611dc23886f481d3201c43c95892b860ec47a490bf01d242ea10ed0a505d20b544c6406b810a12c410e850500d5073e0e780f90639073e18e81cf03a641320e7c1af205203d40e789cb103621540af8139049204f41c58389038a1e5419b93bd005d095e0ec8a5681d304f43b994130de603a20e7c3912165023e26c808e8287003c30d40f9827a269407c814301ca12020a1c13d0296073caec8f4901f20a6a09ec2ed027a43040a0826d1fed04f617685e920e6050c8598257205204f47fb8ec306e602b2176c31d05da17a486042ed84ae40a41768c611fed0ce623e885e85db095c8148193209a1c9cac585eb0b5e0bb485f8ca91bc50bb612b90292b1614dc0e7814b0202176c2f588a10b5e42fc6548a5709ee1284255838084db0ce412bc31d0bd642fc76182571bc623040ec82ec84af176c2f5826d0bd243041f38ff704ae42fc233813b209a03d408e8ec3251e06bc5e7833d09560bb219ec4f709860dfa12bd0bf209a0cf429d90bd209a047407295bb1f4a378c5e782570942129c1c342578a7642f429e853708ce04ec0a88043084e130c35390bb085e27bc8618257211e109412e90b306aa5432212c0430276095c01b84672b72017c940888d10e61e5c27d876f0849105e0128417197510be03e8249089a102c56443e784da064c82643bdaa721a9c7d28de30986557a1c3d597217509b613695f71fed09b62f590bf04da3b0c0e885c312da02347a488e7053706a47fb426d83523d2414d826c8703566c7a4437fa80e0cf60cb8f4886733184814431d834a41ca187c4d30d4d0beeaa18ff6834b079439481a5031a42dc826956b080d0bb62568f4881d33b0c07484b30afd0a6e14d85eb217d0a6e03c85db029640a40ac90c102a23fdc0ab813301ca3e946f18467053642f452b853b00122f3cacd84a102150a6e8608ff708ce378c01990b320520114148908f053a202c14d8813094250445e78cf8853b3b4c19e8337216e460415b88328537119c859880f102221ec91f889309f606ec12e856b0e06430c3ca84c8852303cc1c0833f2fb509b6afb8ff70066074c0728de3008a07e42f490c108ce09b40d590b3216e4b348478a51067e20fa136c1ab07f242da126c27113dd05760fb81f500fd00562b78785002a390439e951f0f6605742b780150f6609b43c28e410e7a547c1d18a990499057639085150a2e27a200fc9e902521b0a00ac56f0b5e0054336866f0cb2258c9af85ef0a2e2a644f481290d860574b2f844e802b00542b7872b13922d8200ac01f002a198c249401f853a0a4414e804d0036007c025829b0f0e005433186950ade5674056952506fe3004196968d0a1e1b2481c8d2f0aea22a214ec0150a1e0a6c3378a4301ce))))) (q (q (q (ReplayFast.packedGroup 6 0xbe2f585a9009200ec0278a330366070c0d2401d8342176c017801d009e0124025815f02ca17a42f5818f030a24bc01d81bb05aa042a0c2c18f034200bc2f585e9030a0fc40d085db003a013c024804b0076042e87390e3205e43842d2810a831f068401785eb00c601940af819b003a006c00c80490096019c034891d0b3a3c344c8817d0b4a2604b6394a11ba90616a598a8c82cb057c0d0801b0032012402585a702fe3c34496815f8d5a0682026c0ad06c500be0af8019003600bc026817f00de018c032806700d227dc1eb86a882bf00bc0268019003606140bf404d834216a451981a10d5a24b40d086ad0b52169c026850f0339013600e85a5003600bc00c817d124e281c0b2818f003a1694662877d0032018c051802f02be013c0268049143a10dc77d8981015e3e740d18f0e834300740cfc5a3002d063ea59801d031e168c55c418f805e52cc0328063009e006c00c804900ce01a40c792410d92143c527818502fa3a9449e85a7092a2a7cb62859f1baa26b427c80af0dde2b5c21b819f1f6d06162ed802f003a1f24116806f003600640a985830309063e00e94b30b4a28b2017c02f00de063c35684fc805f01240258a6512590076017801d07b61234922401d805e5284a598049005e158c00e804b034201bc1eb84ce834306845748aef009200bc2b189a70dd625bc026801d0096019c49d83f102ca0cb41c18a0115a61cdc3c98385071a2a744eb822121ca1d744878a352e0e2b1c79f9422834300bc026811a805f066c0178123009e393456994b315de1dec57789a713fe063c41589d6805f066c026801b003201240338069005e27fc57489a703c225bc18981ed02fa24ec0b094b302ca2b4c0d089d7043e2b1c33b863d059e412a0d0cae903422bba0f6c02f03c225bc0cd801d009601bc1f084ce83c300bc0f081e3871a28020f0c06300320a3c8be89ff0792019400d811707d201bc0be816e805f066c00c801d0f821b1cab7806f0c4a0a34a59816503c60784492897d13f62814646827507e21dd42f981ed13ca4e4c487802f238224ac16c89e305ea08f20f6d2410de6278c1d584990b3627b20f0c06f03c2268c48e89ad13321dd4371916083c301bc0f089dd124230dc375877522c107861e4806f063e0784576893915a21bac3bd8a1b25d65cd454d8aa90b7629220f0c3c903c22a320f1c943129e25ac4a481a112e907863ba84a4839f1b7472941bb809e01340259027215a14ec85741b98512243a0dbc3bf0e0e144a0d9c0490076013c02597f72061069687184c521c1067e027804900963ddc0dc8f8a81571ae4055419d8092013c987803b009616040db84c52061066e02680492e35065636796c4831f01340258787071e0bc20b6c01b00320124025817d14c90596027804d0dde4fa2083c107175205f209ec7530e960e340568364825b0f843fd931925c60e6488b410d8dd6439207cc5a31abd03c638091de81d341e40d9906281ab1bc4a6a83d700b102d64ab935b0d2a02b2059c79324a6091483f86fb04820a1c2248ac5158604b49d640818c22238c1a7403b81663ecc01d8f8f033a13b47b6403b81663ecc032806900ce018c0408dd500763ea402683fd00520ba4166838d294225e41e2897c816700ec7d483f91f1e00ec7d4801b2ada067c7b6408181023e3c78a8065003602cc08b819b1ed902ce01d838d1f51020678a803b1f52013400d80811eda4bbc1aa83511f2e3ecc14c83fd00520ba415f82cd1285020601d8fa907f2069c7d9403b809601341c28378807313843534035812e2bca014c1a520e603e40148039179e037c01a813d1d86316c256848080730694839813d038a048cbbd80388053069483980f9205200ec860813b008600d409e80811fee05445798c5b253a3d2406380df217e00c47d28467016642dc1fc90b3016a5f7408b904d005203c456589cb0bca130c52b88192186534c0dd81fc816b0cdc1ad81e281670694839813d006a02047fb8c5b15e63d240ca95fd2099020604090b70166069c7a440b3810242dc01a81a520e604f407c902911e242cc07989cb0a5e2052040c1a520e603e481480f3006600d409e9347007643041fc90b30bca272c50090c31036205440c8855101a4d5484780b300e60a740198035034a41cc09e83f901f2280401d90c1205203cc85985e52186272c40c881b10aa4d5484780b3021a4d1c7a480b5217e02047d294cf090102060d2907301f240a407990b32172272c40c8807021a04f404080c9041256244c390a509860b2c100866710761c3c316972303da537a05ac035034a41cc1fc80f9216640a407990b91396206c42a9355211e20644038865007643042f290c3006604ec0218ec308ce035491f81bb040202d47d2818f209a32a44b6870105960b9c1f983a50302126428682a70c16468a05ac0812ac6261c85e82cb08c902ce4038035034a41cc09e9227268e03e4814803b218204ec021929d03f2136c85f80c701be3d242338fa5247e0204ab18987037642f4165820108c9016e91d8c76807f2b64319403b834a41cc0ac8035027a07e40728f49032e06a417d904c806b0c740d780f92052074c0ec904d1f4a42e407a8035214a0b5401d8805102e20c44e58cf9049642cc7fb908f06aa01ba01dc1af01f240a40ec81d3209a42e401d8035214a) (ReplayFast.packedGroup 6 0x2c6a06ac1f11aaa067c06a8c870286355c0b0812926fe16e45ef83eb165105860a18d570b6216e435a412981aa321c0948b8b04ee050c6ab823b1aa230bca41885d26fe16d42dc91c117be3424b7a8b288253050c6ab81f10252035464383e100de4e9491d85b126fe16d459481810d22353c69d8bdf1a12058421b83eb16c2051482e423b828652cc6ab414383e203540a18c8683e304a40f8823b01aa321c19b806f165206040b0937f1aea2f7a11dcd5701aa321c13e806f04762ca213ec3e3025107c61f18c2e825309f40f8812884fb09f46ab81f11aaa035464387bf26fe52cc2dc85b5247616c49d28bdf1aa22ca46848d4f1a761ad4348827907d61a3c21b8c2f198e0f1c0a290ce84fb07c406a8c87028604a20f8c0d5190e048c8b794bb1aa635346a886472ef630bc3128b8b051e0cdc1e1820f10450356b8880d51aae07c492140d580de2ca461780d517be09f40918d552942475c5c5427d80de2ca406a8bdf07e21bac6178d5304fa3554073828884fb03545ef86eb00de2ca41f88d530eea479c4878a35185e4b4c6a6827d1aa223dc144427da97607c61eb8c2f07b6355406a8bdf03e2355c37583d9171601bc59483f101ce00fc6a941f183e20f6c09441f183e216e495685b106da35420f8c3c101aa2f7c6a983db07b216d46aa8b8b247634246a786ed2966128c6a840d58fa244746aa82991aae0a6cb23828503e20f645c5827d1aa2158c18580d5277648ec2da92db246601d4714427d8532355c8bd8d531a764d3461787610dfe44b44818901119622c413e85b50fca34243c497951a9d07c69a682991aae16c40f8429ba69a01ba14cc299165201bcb1483dd1aaa054c2d1822c85330a1489481af05e6353c3bd86e329422e2c6aa86c1265630bc3b0982522390a366d88d70851352845c5408987ae02241c682230292538a143c78d2e4909f600b8d3b1ae218e432085f0828735540a18d510dba1acc13e8c2f0ec20a1c3968b28850f01bc13ec3a50bb608ec33e8b2884770e940d783ef02c20604831414382865e345b041439aaa2f7c1f686eb0476050c6178e3d24ae244c3de90e51aa6005469d41439aaa0e345ef823b02862ca43758a1f171619cc10f81ed1a9a0b4c35c872c847709e437583ed1aa206de35983cd0e49050e0f982790dd60fb40a18d510d6625ec3928c2f078218d20a1c3ed062a354c3de8a1f12162e2c3428871185d04a60cf8d54820f1bbc32e823b26a5039e3ae87752519019e233846b21e100fe25c811b072a1e1c19694a10f8e00fc03380e7080e098408387b31eca49d40b6871711ea09144d040e781da052c19c8e2b08f617b40a14067807e046c1ca94a1223a100493a826100cd00fe073803f03ee3baa01fc4b901ce052c08d83950246528401f924b0472575c4d7958b00d21ecc7a385a704f900fea50811b072a12e409480e70296048c19696f9080200fc03e82651c56003cac5857d243a398c0f986ab20be0a1a01fc4b901ce052c08d83950f0e0cb40bb921d118a1a841238237007e38aa0bbc14b0f0e178c4d7958b00d21ecc11b85a7275104a6073810983da3baa073c4b902360e543c381230806101c1308129021238ac00780e7175e0c640348ad91c9a091c08188c502ee0172073c109072a100c715800f025212e408d840704c2048c0db806901ce0cb4aa9921d009e0a1ea238b60836f0e5420181091c56003c08d840704c212e4a50915f0636556c92541098252046c1ca840704c2100c25c832d0f8e06dc007847f089611b4084843f050e1954123802b0a690a1e1ca8407025206dc23f87c7065a112c21f811b04c2528470f812311c609f62608b60836f0e54203811b294204a40db8261024617bc13e8f470636492caea8e9909823ca213ec395080e12e49c5916301ce25ca0dbc319036d04a608d8395080e100c25c8787065a528403d80732fde053c094919f0f6617bc3b3827d29660b1438983b507c909f6130831b048a19d2083c14f0375019e715839508f6019c201404d809a4d6a00cc019020d02ce00c80b2803f006400f415d80320572044c019011109b600c867a842f006410b4257803209f2125c0190d25090e00c856c842b006410a4241803210e211bc019075d088600c87b8817f006405f421d80321992104c0192ed507be00c8bc683db00644b141e3803226720f0c0190aa9024e00c8092837700644e941b780322b920d9c0190e45068600c8612833b0064af6419b80322a9a0c7c0190a21061600c8a9882ff006426d416d803229e20b2c01914d9057e00c8a58821700648a641098032292a03fc019148501a600c8a3e80cf0064510406580322362031c019142d013e00c8a0e809700644fe4049803227e2016c019005900ee00c807e805f00644f4401d8212131a00cc01903c601ba00dc06f1316071a00cc92d021600ec0db806500c606bc01781f9003a006c00c80490096019c027917d06362994752858d12e6045c268878105fd013e085806500c606bc01781f900364cc41ec81171c3500ee08587c7005e0074032806300ce01a401d95191baa1cd436b815f009e14820afc1af005e1afa01dc02f00c601940d781f9003600ea085c06500c606bc01781f902d9013e26b862a807704544b9402f805e012402589ce805f06bc00d8019005e05fc024804b1e19)) (q (ReplayFast.packedGroup 6 0x2ac5e483eb0246335403681b1247602cc2da80171632439a059ccd100da333432081b10e0632dc48b85ab0133026400b40ab80a24dfc66a40998a3213c458c90fa80a302ac5e4805101664d341c6809916360be4073837918c207a411185db0149039e0288cd101562f24036822b048a3334b5291d5121a5d4a04cc0ab1792014466880b3269a31bc03681af07de214448788cb0132334c1f18223018208ac12296a5199903061c6972506f21e4c0a4409980a2334403680ab179202cc9a68c6f07de214448688b1064a1dd436e87030d661d6404c86af2c5a2de41e0812d12ba332a059c05119a21dd40558bc900da1b740948c6f050a44ac89483c104e6334a028c12319a657ec0918cd301562f2403686dd01664d349af8c6f198a030458d83ef2fe601444858b790fde51f49b88cca8183176c11640b39842049c036812319a61acc0558bc90dba00fc637880107de1dec3be80e7199a02cc66240ab818218e40558cd101ee57bc66540f780da03dc66986b3020e30844bd8c6f2c0208ea083c06d01ee334c3599711130631ba055c06d01ee334c06086390c8e332c05587fb16f2287cb888c6e815701b407b8cd3184202ac1e986ae81ef030403686dd024633443ba8647199603dc969812918dd03de060806d0246334432393751995030603686dd018203dc63783ed020e0f8c1f08cd300a22de2083c0c1064a03dc637827907da01b4381810719a6048c668877510a2243c48688bf0cd22de410f8ccb2c12219a083c06d0dba06da07bd711018302ac610806d018231bc07b8cd102462f3466940f780da02ac0608c6f0dba1dd409440e780da237446d86852212334c428812319a1030603694a116f21adc17b8841144e08ac3ba811b19a102ae1f8812680db333c055956f024e333c0d981af199e02ac363806d07e20fbc5e4862918dd01b6055812319a2333cab78c2100da33340608c6f01ee332c31e80e71d362f247648b7881ef4c2405540e7999e02acab78c21018231bc18f806d199a1b8c0918cd10eee1d742f98a09141a18f474d8b790626039c1469189113e2394790822f01ee103c0b381690a51039e66780ab2ade308418f806d199a048c6688777002e5e4cbae8cb6818302ac667956f18424b4ca50912919962de41018842815703045e480ab19a2334c0e58cd500da33343bb81072726242c3f783f10dce1d6466780e7184221c40cd40e79002039c11d8c6e820f072c66a80c117922c6c08383ed06d631ba083cccf00da33340a180c11792072c66a80ab19a2334c58d86e7020e0c4c5bc8a1f01ce31bcb888c20820f181c8ed40c180da33340558cd10eee333c0a180c119aa16c42dc85b5198a2c6c65b85ab0dca10dc384889901a9030666980ab19a21d640368ccd0eee333c0a186e3034231bc08381f324125e7413683c1071a1b14365875f1842332c0608b78820f2c6c1f780991dca041a0d0c0ab19a2334c0368ccd199e4d34a508c2116f244b403789030c5228d43629707199502ae0f88143199e02ac18a8b1a8157050c669806d199a17cc66781ef19aa06848bd85ab0b6a332c5e480d5015632da0f7c143199e07b4669806d199a0fbc909890b224a4a6c3d08bc8839752cc667419b96f20f543514143abf6334a083c30516f101b6667819b024e085466a806d2f0a308410b801702862f24083815d0d36145c0f78bae8287050c66887750a6e1d74377861d0452332c0e5863904ae16bc65b425787e21bac0579393121e28d4443939516f258cc27487e109961a0c32486008397050c66887752732072a114c14319a21dd42d786530395085e0a18cd1042a33543ba806d1842085c5e482291996194c3f381cb839632da10bc5db042e06bc3638cd309360bcc6374229842a33542ed938d121e28d4245806d18421b1cbe48639272a18945bc421580da1e3c779406d80da06cea598cd4824f01bc58d406d828633440368cd3198a1de461081b3002e049c5bc94a12dfe31bc7958bc8824f1d7436083d1225a1db448086eb1162049c5e441b398421bbc1148cb70a0e58cca04821516f2332c8968903146a4e5431c8441036508a60a18cd10eba1bbc37492cf121e242c51a87ef225a2de41898b0f2e4618e466596210f360cec95a421583ea04cc03c807b0bb6050c6688c210dde2824506963328122de46658229086644b4107890311f6427484f906f146a442423080d9272a4b3c325889080db331461081430dde1b1c03780590c4a2de412b806d28121c6417a8ccb0c7226d410a42579636141c65b86e91436085646a8c6e8027004c37780bf00ea0852009c6ef0a2a004a0cdcccf033655bc669419b83360be40cd8b1b04ae31bc13e8cd50b0603541e6917e84fb02740cd878f0b620c943e485590b25095e0cd878f013a0c9c2ac9554833752cc66a8277013a066c9f98c6f0f220e3419197251996091435c8bc912a60f044ac419b8f223314a598cd51636050c66882770f8a1de43ac809d0dde0c8c66586b914720e3404485330a6231bc1f787dd121644943f783a90f962de41e089770626095cb84819b0bc109de2ce80d48287050c9568cd4847752845bc4143828607c601f8c6e82c307b439085ef06320c5c0344143909e334c3778659161e2de41e58e4d2b2e1edc66586b912a64a8c5e4412998420c7c1e2806f26ae) (q (ReplayFast.packedGroup 6 0xc801803d205a04d40328fb30a6e010401a806b218a0a4484a90db0a76435c01980431dbe005c2f585530e5e0394acd95d711be1b5c154802911f2465412c80050d4e4a048548417207210f4b78406b8082436c01e902d00ca14ec86b8003200604d40198157002e17ac39790d901ca093486983fd21ba00a4382825b05a1019602090db007a40b4001900301e6016c94780651f66070c8694065835e000c76f84ad0e5d016e02090db007a40b4001900301e604d4233846308d604fc86c90d521ba386c1208125102a203402d92a71da5016e5ae872e80af03ec86c4041806a17a40019003007a40b402081af00de0cdc0c54041806a056400195d90e5d00de019923f00b2203cad640358006386a017c55300070344099803d205a000c0df90d2800700f481680f501a200d486c80ed000600bc23d80d7024100be068803521b203b404c8151007a40b486d955121ae17ac23795cd09a60af428d86c9017d000e40d88550006436c068803521b203b40a8847b0076092401e902d01ae0264abf8795005e0e2c8624003902a000c7d9803721aa010401a90d90bd60342020c863006a436476f81971e9e556449f806b094204a486b4037806a4364093805a800700f481680f501a200d486c80ed02a2020c01b8057019203347a790b702da000c86a84750966465c01d93cf088a00943fd842c800700d486c80d102a205b486e881b10aa205401e902d008242a406e90d708de019400190c481bb187c085404181a200d486c80ed02a200f481680431dbe2f44130846f21ae103408587e90c3a07ec12382e305ba0ffc2544037810600f4816813b1032201c40a80f501a200d486c80ed02a2010ca9682cb008242dc0b690dd277e4254133803b08ea11bc86a90d7006e103408586170fd2187485481fb048d010601e902d0276201c068803521b203b40a880432ac242a419c90dd08d6096c9df953303fa425486a821b1e9d00d6068803501ca010201ac16720b600d402dc1971e9d00d604c803501a217a447590d501ba3ecc0b3905b02a22bcc2c280ff00b615ccaed40ff88c2033c01e902d037a03d4aaf880500de205c43789cb10b6431486b839d0c99016e06880350bd203747d98099098613142e7805b21ad037601a80d102a207642f481f8806b00d4020cf4f02ce065c82d403589d205d40b3905b013203440a8803d205a3b7c01a80dd1ca25184a26809d2ef21b5c07f9143008212b47d981bd1c7101060b380d1289a03fc8a180991dbe16dc0ec8e6d1f66131486b80410289059eafb80d0826757dc82d409981a23b7ca2680ff0132543207dc30f21a9034606890db20ee00f48168043026603eca83966f218a059c2ed85ef14825de4a678f19010e071c41084b302fa435448f803708c6237c413802882cf034486d90770bbe005a099d077031a416a068c15502ce41da065c0d101963d3a080cdf120b500f60bb81332bee0404ac5814b03ae1cbc01e95d882ef31842a94169a18a09540b490948267318470d40d98f2a0cdc02c405f827614ec86a90dd08be00c402180d9216e05dc211837510d621cc43a8f090762187430f8645098642a4099805e82ef010c86e90d50a7604ec06c90b70aba117c018817710ea226c2b396f10c961fb406883fd20ed05de06c90b708be00c478483b10c3a187c31e863f098642a49d98133aa6e03247d940d988be00c4069825b0fea1fb49d9886310ea108c31e8f0881af04cc09c803b07224312065cedf01b2035c06590d9216e3ecc49f95590dae12c415284bf05be54520b4d0c51dbe093c12c825d215242dc86e95b10561059e0c6941920b5050e1958360827f117423190d708224352094c40d08b2107a093c4b3127d042eaa8881d0215046e4518836821714ec784408184de042a003c479000e020413586110f0e56ba083c747069a1942044d34d07ae0224436822310760302020c79106620e7a00fc39506220c34034816b0f0e38ac189804100fe05b4bf7847d0f5e1d9c7b2935b007e007cb4285a90a3a125436b81732286142c28f865a803f0c4c1ca878706220c3403487af0ece38ac020807f02da268491d816b2fde007c1cb86370bb1007e1ca8311061a01a40b587871c560c4c020807f02da5fbc3d78767134248ec23e81230466007c2ec84ff16c10106188830d00d238ac31c83950f0e1ebc3b3816b26b60c0c01f85db02461e540f981f52a1a0fec11b810b13de05b447e8cd927f20864368822b2a8205dc29b85b10b4e16bc0ea8041020e2f04646877b1112475448693931619041e08389c30f15041e398829307da06ac8024041858232d482c90451ef6415482b813f04aa0104067856881ef1ac44ae40e7a7a654342f740b3a61a0dea055c59b0c2a16ac06a40998f2617e2036c0d50302058c828405180da1c0c0288cd501562f2404c8cc50b8e172c65b8b1b015e02cc66980e7002e14642788fc517b646f40629155217e0bdc5bc40e780a2335404c85b1198902ce0288cd5013233143e485b1142502660368099002e02cc58d805119aa14dc0558bc901ce1a3465b40e78e06130c05784f10a32039a04cc05119aa026442b40e79f8a4f3445e92e716ed02ce0288cd50b72014466a80990b8a164a04cc06d00a2335429b81b10e06048c0598b1b0b9a32dc2dc8098816714dc02887d118de) (ReplayFast.packedGroup 6 0x1bc0c0950d0cbe453a024c625009101de2f7805880931284bbd804903ca01dc02481e512e601240f2914f2ef6541a03bd3fb11990186bbd93d30bdd01262cd84a12ef6035403083db00924feca83872e80c3048cbbd806f015601dc98480b9013215740538061171e2dac57a8571172101863ba806f00c202ec05f83ef1826038464740bf9662038458140bb99160fbc596406180c230cc64588251acd01864298c3500c2323a053c06f19222e4c61b8b33068235a204cd3092ef601bc04c84a1279e166c06a88b308621684053801681335dec03793090b36035445985a1002e128404c85ee80ef048c2cd84a12ef601bc98486c711aa01dc06a88b3086233c42d080170bd61684a4a801703ea5deca5d83f9000601bc2cd80d5164a169c80488fc816b17ac02c40a78bd621f203bd5dd2cc6029cb77872100ee01d44144099abba53ac6784079a91a5b54390404d8132004401f8395024601341f4840903da0712026c0bb016a01e40268be0817707b405d4099816a0274a518098816b1a54af8803f072a1e1c09180bf00b60fa49d780ad12e10136091803f018201e402683e9016903060918f1c81330c9404c883b13e502fe34a8e272536078c1824079816a0e5400882cb0d96470c03c80bb03da02fc3fc86bb044102fe751814b0f0e040c0fc800901ca081c03240bb80223aca03cc39500fa01d403c866f02ca003c0af857c816b0e540088109081102ce1ca805a809b1a541ce80b30f0e0132059c09d152a0a0c1658659016600440f18eb281670e7404e86950f0e0c9404c81830d010136192804c81331e1c05a408f8a62106a003c00719e9020e4f085f680e301bc098406b8e7e041a033c06f114d017e22e806680b71004001840280af0dc408c404387b2081201ec7870db100de0a5858a80231e1caf886d9072a000c201803f0626048c1f4400387fa0fec001801111fa44c40e2401f803e2c244e68c1e803f004c4e883ed15f1004e1f783f1178100460758003029607e403783fb07fa3cb2001c03d00260fec00880030626015c9e7400387fa0fec0f981f5006e00f4009801f0086004402f807100b603ac18d82b5257e000c041806b11f9020e9d08cb501061f54772808f07ea12ba047d0630322402a041d3a118c654bc3a087450f220ddc9ac82472c7619c425796071e1a450c5828b47114e05348364071a57e0de4035c51f0aa5016e3c6805a80cb1cdc756405f802600f40fa83fb00fa0c3430c8057a3de017a00fc03707fa07b400f8787097a5be413792ab27f1004e01b81f503e60fec1fe9201065a0ee400984bd2df202cc773401387f644ac34c832d0772537401b81f503e60ff418b801300ae5c141bd401180220c4c01e83fb2976017e241800480af4c343c896428023010c01e803707f60ff400891310c4a1cdc39f96f906f501061a18262802307d495f81f300824e9400885ab090606040b7404383ea00f495f803703e60fec1fe826700862c8c15794a100ae016c020c0650006010402f4065800a03f402fcf53034e402a02dc5b12476040c6f34057a73a45bc39f8ba6808700f401b81f503e60fec1fe87930f2220ec1bc930d2962009caf382af1169010665a88a715fd00f601b81f307f60ff42488959044603043c8883a806f0fec0028303007a0fec01b962900820f241ea8c92808314241e68b6a806f00f4181830703ea0fec1fe916f006d00f60fa83fb007a4afc18191ef279e1cba01ec30307f600f488e8482807b0fec002403786520454013884d028500d61f0806e805f0554af140098f0a003c3d74005800a000c0659076800700140638edf00063ecc06780c9019a43647a790b70bd600240178691026e1f4c1099226805f17ec25482a507fd0026388857f09621822001c00320063b7c00485c30326416a004c0030e5d0016002804102ea000c70d80050bb6002401a90d708de010486d803d205a000c80180f3026a010c76f80ed057a146c36484a1005e14dc2af86a7089a573426e90d508161bbc2178ac9083e0eac01d887302ae2044862810f04b2097419b92a7216e43741518170805f00142ed803521ae0af4076804121b600f48168003200603cc09a804300b600bc01b81d32ece431412c825d216e1c5c86e4035801200142ed804121b600f48168003200603cc09a804308ba14ec01b803501da017c86a8057094250fc0c48863066e227402c87950acd015e076851b0a3202ec913400980ae00f402090db205a134c86b853b09863ecc001900300ca002441080ed000a176c0798135008600dc02f90d5076221dc43a880d1136043c06c8566806f00cc9d98795006d0196002804121b6157c02d405f88ea019202bc0050082015c86b805f02e90196124816902ae00ea02fc04121b600f481685db1dbe136403281d9280e023c7a7847508fa017a032c0411811015e002804121b62e1400285db1dbe076402b846f011d015e002804102e9001602090db000600f48168edf00ca14ec86b8057000a01ac03884bb1a5d01ae00190032b76245408040578082436c01e902d0a76435c29b846708c6015a002c0650a6e010401e80351f66436c816853b21ae000c80181350066010c76f806b218a0a4484a8005037a416c397959b2bae237c25086d7055200a447c919504b21a9c94090d52de22b242059614800b)))) (q (q (ReplayFast.packedGroup 6 0xa14062404980920282025c049009501c6024807082b301240da415780920d120aac049045905460248f1a829b012457f414980923c720a3c049149905160248eda8287012447f405d809201720a0c04927e904fe0248b60827b0124571413b80922b9a09bc0491bb504d60248bac826701246804131809234da094c0491961049e0248db8824b01246c0412380922cd2090c0491bc904660248c0a822f01246f7411580922d3a088c049181d043e0248d9e8217012469a41098092301a083c049176104060248cac81ff01246f040fd80920fa207dc0491af100b619a802c81eb11a42358e4881db03b44c488fb22125fcc5ee40ed80922fa2061c0490b5638e2035c7c7280e030c97380c50a8225cc039806b243903ae96593cd0bdd031ea678ca90bdd02a61ca801991fa5fc2005c5af0b66169c2ed80a901da036c2f585e90016006406d40338276159494b8ed28033001400c95f7035900668fe8181010e575c00c93348017036c8fe800b010e3bf41fc815a801706041d980db195201144f08537006615442ab95f700160e7c011800300ca1e741ec802929ce031c05382591692051c1908f06806732a402281810a6e57dc78383d700461e74095800307b200a470a80c704b20c8401980311e49036e06d8e4512e60b0c4e740dba80e3bf44e740a9809203ac06d85af0b6603d405480fb032e390a07dd14f008605447c295292df502a60548f0c81eb501c78640db8b5e16cc2ed88e90bd603b463088e9000600a42a68537163a154c1fc8e710086501c06d819303823db206dc04501b641ac7f190510066050412c83208087010c7f181a91e6503ce73a81971c1d03b602480eb8b66169c71c40e9809238e2070c0490389037e9d28787090a4d6c143825f027903763c387c5013a160c0c1946c80fb273c9738da880eb01f403a851c81b304541ad830081af608445c862081a70fc40dc810c809f013c8f940d1ab9a17ba067c38d00b503361f5895e8197562c1ac40a18142005a064c02300b502f617480bd052d030684890a10f2e428a05ec339167102ee037838d00de3cb403781f303b9021601095988107000c014406d895a2992031c18701d1008e0ab802280c33c9419f8f4480af0cbc11f4043832e064c7924023872a01bc00183f90046020caeb959b072205fc072808500c610a436b8043178608949eb81810b1a47bc03689e10ee2015c05e806080c71b5cba583470e72060403183b6810b008c03780832bb2566c1c8818e8107008cbee884880db008c03783f912da037c0fc911d00a5008e037808301ca008c12081e100da021449f8dcf197501b604180e50046078412083f9000601b405d93a527ae40e49e740bb80de000c05d82e90106039406083f90776032c03040bb80da020c0728023049a0e4412080c107f20eec001839b13aa0184037848327ae50ac9b684e711a602ec149406d8106008c1c8817f07f2000c4d480c929ce0da4100860f0576195c90682ef0d3a01b42a940c98106039406083f90776000c064800505d201bc065c8d30d4a1cc2064c06f010623c4072802303c2090406093a50b5640e45b040238182020c011839107f201bc478800301920fe407283bb01950036174800d05d503061c883f922de0302065c00529d2318c17281910e150326072818f0146008408b8552804701bc04188f107f2000c01187212f0e06149e7826927fd008e041800301ca0fe41388241043a078459280228183020c07283f923de030466d80a28047039465d802500464f3c11293fe81830fe400187c1010647bc9e78661014502f603789e10006575cacd957d0b8647bc13f827b09e61cc2041d4e907f222d2030c3f90009014e0c085a91951012e6c4859d1b3d009681c819c802300440018083004a012c27e85e7048602f40298155005e01840a494192fea140a05ec0830006004427e85e70096009418591bd018225ccb6c806116c1014e01280cc8097000c008806f00960fdc9c480bc804b0c4c0088003287600940378053017b14fc27e402586320c4cb31917d092e1b240258003062e020c0108023004a0fdc185801109fa179caa684b72a4a5024b21404b81060c4c18b8003017a055402581bb08ee11fc7b580c91a26598a064c08300060c4c06480bc81070c4c18c8011000613f42f7850f0a2a5774066820908060c5c001801109fa17bc0c283130d5a1c5428795dd0e220334065811107ae020c8a740cd800625ca065c003002213f42f783130a1e5774a83914e8193550c2a040c7a02a06a40c98f5b2bae41aa05fc87d00a100560f6801507460e8405f81852b3a17ba060c5a9237902fe1d1818502c102ee0d28fbe8173169402840ab887e1342053c0db01a63d6204cc1f503ee000c10e872080ef1b2c8e589370bb101b61b8835d25dd0126024977b00a201b40b9809912e601b402480510da61f3439e914300ee1894b2940778092014436987cd0e7a01b48a1808701325deca5680590b4e1f4c037930900ee5d2c679952522fa0f7cb3e4099aef6012402894ad00da1b4c3e6873d228602d460d86252bad01b602480510da61f3439b87d3078252b4bbd806f26121f4406a818102c6189404c8df31fc6165c00183f90352005c014806d1e6608f4acc8023044e411c19f8c13160608c48bf917518750266bbd87d10c4a) (q (ReplayFast.packedGroup 6 0x3dc91c403581d201242d387c5024600fc59b80350782190c03340358092048c0268035007e1acc586895301d903ae3118b2e80e3528403840358e0600d201ec0eb00790146028803c805f00bc01e40758e0601d200ac01500790096012803c817b02f401e407980f200f2026c04d007901de03b803c8133026401e4101ad9200f207dc7032f750046008803c81f3101401e40ef875a00f2072c7030b29037e38184d481bb1c0c26440d58ac600f2061c60d007902ee592803c816f29d401e40af8e061662056c70305c102aebc6803c81531c0ca6d40978a0a00f2047c6c5007901fe381867080d31c8401e405b9ed243ca00ec7c7014a016404e80ab003900b6199802c802f052400b40098012016c025805880b71e349dc932a80a707440294051816e014202bc49d011d00f607c803d01aa0d7c2c180fb166230d41e98057191e52845c886c10b7a35ec01f8d772e2a01fa02bc583186a03ec24d8d7b0b62067a01ec0d501f6016c034803d1aee16ac02b8097166235ec5f28c8f07de4ed4057890b186a3af41928623172235bc09683e112c2359a04bc0570b5600f46bb808d294201fe07d8d7b17ca30d45c882f307a61b046918d6e80af16ac07d803d1aee2cc46a18d7b07e21de49e3890b224a015c647808d294230d48eb8b9080af1e8407d403d81f600fc5988d43191e00246bd83ef006a2f944d8810c806b00fc1ca87870f8a00d402b85e903ee000c71587af01523d9401e89692b1616442b98bf280d3054400b405b80b6054404b405b8bb6055201ac39500b61e1c2038035060e0c24122807f00d20392046d3f3011100260468009009602ec1ca805b0026101a046c0ad00121e048ba923b011a030a059c1d9279902b602580130165023606f806e801302340e480b3072a1cfc004408d8a9a02cc2e5804b002e1e04956923b011a3a641ca80e4811b003c1fc9227268e48d4004408baa1a154a032c1db011900d63c3806506f200240c1401381ba03bc0018101006a03f41818013011641e201ac0a501de06bc01a80ac820300fc05240ef814a012403782830725037601a8144815b0a0c06e85d2806b00d43ca80a4806b4dfca598035002e02b45998d77055a4e9401a87c300061a44350869f0dfa174403197e11d3203bc4a38630815b00d491d83f7000602b40078adf0f0248ec0a789e70205036e4e7955b00c502b63c080db1d3100d600885cb07ee029401a917b0ec617f4080826f247619d43b3860505421e043e18003015a25ca080c57d0f6503fe05d835f0bd2003c45740bb8bd215ec07f80bb28da01ba07fc5e927a103e62ce80fa810f5044043938081eb23a46d440eb809a1674017405191ae1492017c02f0942051a017c1231666035401785ab166d00be2d4805116421ba43ba850f0d92169cba587d9121e232c51a841d005e1d645938b2d0d72121c3008a03165d00be59086e90eea143c36496c50b4e1f6448587ef0eb2502401780050d462bd45938b2f05665e2416d402f8d92143cba585a7078202642f7802f1c35030e3c083950186101a069c0d30096005a069c5db00910236046921e81a3054c0aa40cda29e23a4aac8a64807b0e5402d80fd275e2ef401e85770af219ac0ae824a81971e4404e87c506ad02be342890b078e1a2492a9122813f528401c8b928117068c0c68f532fc2418a01cc28f0e06022c17b80390bb6032c599800b0052000c2fe809f139e4fac6d4409faaa623a201cc039013e03e408b409f81160a3c35b80af02b2027c4a980cd014a0012066c5db01962ccc48d917f1a8a169c093409f851e02bc0ac808b0dc21adc09480f90bb6032c59983f10b3a027c6508c370b0610ac1a9931e81970d7c0aa40afae2201640459711015e002c6a2409f84ea1b8417b86b7225a1d84b008903013e5b948e088bf041608343bd82d70cd21c34327811b046902be0378b3307e230dc1e782750dc20bdc35b80d30efa43948eb81cf00b2289c8bb890f121a04f409d813108d2176c31c822b04a220f444194212f020a7c09088910c3e16a408f81410a85022e01c8c0d023203b42ce8bf90116169c6af408b8b46046201cd23b011600e402c408b8f1a0842025d37f007316e4a59808b009600e42d58b3a8073012c045923b0b6216d406685ab1b122fdc6d78437015e4e9406893cd0bd6032c01c40d181d631dc06840eb9f86420445e92e7177d0336025808b0b6a16ac692404b811648ec2d885b5019a1e3407580f51a22012c2ce80fe81eb1674084404b8b0e012c057877f086e3b6444b822b023a1fca075c08b0b3a0452066c08b247616c42da859d022a042c087810901fe0404244836f256e153a01cc691193e2cec5fb8d25019a0fac057803911f23ee47da84a719c1033664f8d8916762fdc69280cd1b5d039620380db8f661ebc23e924881870e5471597f102d652f403282650da1022e2dc80c30b6206c42da81af01d616ac04581af0b6206c42d580cb0bd61e342da80eb24761f0c0c080031e1a31842ee94b10e7e009c2a983f906f6497c51740cb8f1a48ec2d89647065a032c9d1405f8a4603d402f90f88147431c7d481c32055028605092e72439022e06d8062810302047a382e8806f010c6f980e50146022c09f85910f8a1cf40108753006e14ac05c893f00a216841408f0d0245031663080428143) (ReplayFast.packedGroup 6 0x224a5080070012575cbee86bc801306bc00494a1001a575477e80730b4e4eaa006cc61000e478a004c03f035e022402c400786d600bc00680070012005a006c00d0bb6001c3e3938b01a200bc010803b0bde015ca978ec0801b00fc00585eb2942007402795d7001a040400a400da942001c2d481f3005e000c004800f132a00a404f802d00560032016c6b3009e05ec0038009012600b41db83c12bca105200ec00b03e617acb23800da94207cc01781f70006001c3e3832d0112008c0068e63003e00460628f0c801b5f74aeb958b025e0de41328c7900d1001e0068277007e4d3402c911d000e492c01d85a905364d3401785ef00ae501c7604007800a16a40278ca9000d00369a68009249601bc006801d000600d40328010806b0174004934d050a01bc196924b00460df4a508379007e575cbee800323fa1f1c0fa81f7016a01c407884df006a31e40728f470d9e02fa01ac003015603e405f401da69a492ca8394a12496003401a89732ab2007201ad43b12e500769a6806f001200460788070801b4d34037802f001a00740048285269a5284925806f05e605ec008803f00de045c09a8c37024201642d485a7007604c46a2925101ae055c48781370c4e221c11581cd2c9204ccb259645032900469a6828500de235c179802f249652843e3801101aa03bc061804d00a212b4a738239026604d461b808f013604dc02d820f1abe079c79a401da69a01bc017800d05e6447492594a1001200fc08b8135024200fc61b80ff2942575cbee802300de020c00e837911fa08aca7381ff00aa351414a90a1174a409200ec14b2b164c342d3801c801f0034a50803f007100363ca80410f2a00f40068035035e003c027803b00ad00d6a508009000601042d38029006a0fc40764041ae220162007c00f01665ffc2d480a526a1003ea9784210b5201aa006d34d0f2a06bc3e280590b52013c0bd800d095a5bec96d8073022500369a6879500b2013c01d81af02f202540bd85a7050a00f4a508007008245f4a72800d00e6477c80480df001d01063ca934d00b25284003868b009d001e027803b03ee012c003403d8f2a06bc020934d01aa01642d385a9007a013a020c795035e02341968011294201642d385a9009e02840bd803b008256640248a708083016408080070081016e00885a9007602dc063405781b617ba02ac0611e95012eaea94350006477a024c5ef2b3a01a201dc5eb0092386c2f594cf003600ea024c01b299e17ac0029653008325cc01dc02f18c2273a019c51f1c89005601d8033002216b401785a70b52101c0208015007b00f4063403b81aa00442d685a70b52001c01d8406808b004420340418f8a008201eccf325b500ee017807d0eca018a01bc0070b5a00bc2d485ef01f601d423e803b015e038c031941912e5001e2d485eb0066001cafb959b1e0e02e40a14007800e00f42d485a724ce015c01985e90bd6000c0fa8019008a013c0008037013a3b8406586970151001e2f5803300f6010402480030f8a013c0008037071a39447708e4f0d2e036400380be8093000c022c045009e0002022c0371ca2032c03f8e4e808317a400c403da64e104c2c84033806617ac01b8ee1000602ea019c5eb2b36004404c8079017d00860d788e900da453a00fd21d0d321a841428090803300fc9d78000802f05141f88016801f16045ba8705162d00161f083d9000300140708001000a014c02581f703ea003c07f80fd00065f74011806f2cfa06044f0802f0b1e17ac00585a92b1600641bc8033007a01a4172802118f2007c02082b701460cfc060403d8302163c7a38347010e00f405c814d0d7900ce005958b0bd607dc0fa85db051e03fc00182cb012e25943b4815d08aa00a402280a308ae0964095803301021fc404380a705f900ce0148b9d00b60b946e88c79016214ec0e182b700aa00ca010cb9d00d10066005958b01fe0062007c0c9000b00144b9950700010016037800113c212b4017851f139d0006000806f000a012c00787c500e200840738df280431f1427f813e801f008403784ad000201bc01780491be500160108005000201bc017806722c6003c3e1806c801f00bc03680a5005e1d043a587c5154a01c4007855b09c6384a033c0011be500868a7800181c2002c037800501fa019c01780030bd6000478694b10042458c517804b00ee01c496881f503ee00dc73b8f4709e603b45fe859d0249000603780e1000a012c03b807101fa019c0fa81f7000617ac2f48023005e551c272800122c6031451782ab2a5e39ac7a382ea8003139404180010ac239d477281bf1cb1000627184c301e6390c05382b9032e4074832904720a241ac12a800080ef01bc07081f503ee00bc2d480771e1a551ca038931008501de03780e103ea458c0829143006d019e001800b0bd6008c05d80770b22417c456400580ce0012038c5d500161762033c06f005e01c41e085411a5e066403340718782022a033c4ad0093458c532403d8172049201cc039026900d608382f7022100be069803d166e00d4599802f0eea048c3ac87ff1606048c03883c7161900be01a8b33005e2cda01ec049007a048a017c0490246019c1e080e90b3a00ba074c77504e6048a033c049024600f40448b0d064a048c0338b2d043e2bd450f83cb15f60b1c07540678eea))) (q (ReplayFast.packedGroup 3 0x4422394b118e6009c467401186f246a47a38745004a164409f400f801a0fe407f8003000a0d2c0e995d7005e001c00081812cfa2f0c19b93af03d61634052958b147207d40fb85eb00a616a41bc8455001e01a405e925e801f2d34051800f1e8e130401b400f8052029c6e88d2700be04e40189700801b0014006801b005e001c000838d008a0334019800f06f100360098eb301490026000806f005e001e00391f305160cb4a5080f5035e1f1c00f95990021001e00481af01120034011918f035e001c3e38687139d003600494a106f20034022800f939e02b4203400d835e0224bee94a12bae001c35e4009835e) (q (ReplayFast.packedGroup 2 0x3fc000801901490006007800d07f203fc001800503ea07dc2f5801b00160064017800700020cdc008802900260de478681df2ab2010c7278e43014e0d6c06e885f0062065c8238457008e4144129883e802752c404280c48023006c01780070002003400585eb03ee07d400783f90006001403480bb0132) (ReplayFast.packedGroup 0 0x480cf001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35751 : (runProg 6 (evenMask 217) (s35751,get4 s35751 0) p35751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h42 h46 h64 h78 h91 h95 h96 h106 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s35751 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,Z7135,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z4417,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5295,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2581,(R Z5994 u95 95),Z2581,Z2581⟩⟩,⟨⟨(R u1 Z176 1),Z3671,(R (R Z7473 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),(R (R Z4582 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z5534,Z1871,Z1871⟩,⟨(R u53 Z2723 53),Z6312,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3876,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1208 u32 32),Z4938,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2059,Z5705,Z2059,Z2059⟩,⟨(R u117 Z2848 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z648 u78 78),Z4208,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5133,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R Z2292 u106 106),(R (R Z5788 u42 42) u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3026 121),Z6927,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,Z7197,(R u65 Z28 65)⟩,⟨Z911,Z4498,Z911,Z911⟩,⟨Z1735,(R (R Z5353 u42 42) u106 106),Z1735,Z1735⟩,⟨Z2634,Z6078,Z2634,Z2634⟩⟩,⟨⟨(R Z275 u78 78),Z3729,(R (R Z7560 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1101,Z4622,Z1101,Z1101⟩,⟨Z1924,Z5563,Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z6394,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z514 u27 27),Z4060,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u57 Z1253 57),(R (R Z5002 u42 42) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2081,Z5726,Z2081,Z2081⟩,⟨(R Z2910 u128 128),Z6742,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u14 Z666 14),Z4243,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1438 96),Z5170,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u46 (R u14 Z2363 14) 46),Z5814,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3088,Z6976,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3536,Z7305,(R u4 (R u1 Z89 1) 4)⟩,⟨Z956,Z4537,Z956,Z956⟩,⟨Z1797,Z5386,Z1797,Z1797⟩,⟨Z2671,(R (R Z6168 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z330,Z3780,(R (R Z7681 u64 64) u128 128),Z330⟩,⟨Z1124,Z4678,Z1124,Z1124⟩,⟨(R Z1976 u110 110),Z5661,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2762 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4122,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1305,Z5038,Z1305,Z1305⟩,⟨(R Z2214 u47 47),(R (R Z5756 u42 42) u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2935 121),Z6798,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z719,Z4282,Z719,Z719⟩,⟨Z1500,(R (R Z5225 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u111 Z2441 111),Z5839,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7015 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3596,(R Z7365 u95 95),(R u68 Z159 68)⟩,⟨(R u68 Z1002 68),(R (R Z4563 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z5412,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2701,Z6242,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z366 68),Z3829,(R (R (R Z7781 u64 64) u95 95) u128 128),(R u68 Z366 68)⟩,⟨Z1161,Z4720,Z1161,Z1161⟩,⟨(R u111 Z2020 111),Z5683,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2810 53),(R Z6582 u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z602 14),Z4166,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1336,Z5082,Z1336,Z1336⟩,⟨Z2248,(R (R Z5772 u42 42) u106 106),Z2248,Z2248⟩,⟨(R u57 Z2953 57),Z6885,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u111 Z749 111),Z4374,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u96 Z1537 96),(R (R Z5270 u42 42) u106 106),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u46 Z2469 46),Z5864,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R Z3237 u47 47),Z7066,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3390,(R Z7140 u95 95),(R u1 Z14 1)⟩,⟨Z864,(R (R Z4473 u42 42) u106 106),Z864,Z864⟩,⟨(R (R u96 Z1658 96) u128 128),Z5309,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2598,Z6022,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z207 65),Z3686,(R (R Z7488 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),(R (R Z4586 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),(R (R Z5544 u42 42) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),Z6330,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3881,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1216 96),Z4951,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2066,(R (R Z5709 u42 42) u106 106),Z2066,Z2066⟩,⟨(R Z2881 u64 64),Z6719,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4216 u42 42) u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5148 u42 42) u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u46 Z2302 46),Z5792,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 Z3036 121),(R Z6937 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R (R Z7237 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z916,Z4509,Z916,Z916⟩,⟨Z1750,Z5365,Z1750,Z1750⟩,⟨Z2645,Z6102,Z2645,Z2645⟩⟩,⟨⟨Z281,Z3737,(R (R Z7596 u64 64) u128 128),Z281⟩,⟨Z1108,Z4640,Z1108,Z1108⟩,⟨Z1937,Z5569,Z1937,Z1937⟩,⟨(R u117 Z2750 117),Z6406,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4081 u42 42) u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u121 Z1270 121),(R (R Z5013 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2105 u42 42),Z5730,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z2920 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4249,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1469,Z5186,Z1469,Z1469⟩,⟨(R u111 Z2429 111),Z5823,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3098,(R (R Z6991 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3563,Z7330,(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,Z4544,Z970,Z970⟩,⟨Z1805,Z5396,Z1805,Z1805⟩,⟨Z2678,Z6176,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z335 4),Z3787,(R (R Z7722 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1128,Z4689,Z1128,Z1128⟩,⟨(R Z2001 u47 47),(R (R Z5665 u42 42) u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2782 117),Z6514,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4128,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1317,Z5044,Z1317,Z1317⟩,⟨(R u111 Z2220 111),(R (R Z5760 u42 42) u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2939 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z729 u47 47),Z4292,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u14 Z1508 14),(R (R Z5248 u42 42) u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u111 Z2445 111),Z5845,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3158,(R (R Z7036 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3620,(R (R Z7387 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),(R (R Z4568 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z5416,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2706,Z6256,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z373 68),Z3839,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u68 Z373 68)⟩,⟨(R Z1176 u95 95),Z4724,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2030,Z5691,Z2030,Z2030⟩,⟨(R u53 Z2820 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z615,Z4178,Z615,Z615⟩,⟨Z1340,Z5103,Z1340,Z1340⟩,⟨Z2267,(R (R Z5776 u42 42) u106 106),Z2267,Z2267⟩,⟨(R u121 Z2976 121),Z6896,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z765,(R (R Z4382 u42 42) u106 106),Z765,Z765⟩,⟨(R Z1551 u78 78),(R (R Z5275 u42 42) u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 Z2487 111),Z5868,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3319,Z7076,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,Z7158,(R u65 Z20 65)⟩,⟨Z885,Z4481,Z885,Z885⟩,⟨(R u65 Z1689 65),Z5329,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6034,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z214 65),Z3696,(R (R Z7521 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1077,Z4592,Z1077,Z1077⟩,⟨(R u117 Z1900 117),(R (R Z5548 u42 42) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),Z6350,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z469,Z3885,Z469,Z469⟩,⟨(R u96 Z1222 96),Z4973,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2071,(R (R Z5713 u42 42) u106 106),Z2071,Z2071⟩,⟨Z2895,Z6725,Z2895,Z2895⟩⟩,⟨⟨(R u14 Z658 14),Z4224,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5153 u42 42) u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2346 u110 110),Z5796,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6950 u95 95),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3501,(R (R Z7277 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z938 u27 27),(R (R Z4514 u42 42) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1763 u106 106),(R (R Z5375 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2659,Z6122,Z2659,Z2659⟩⟩,⟨⟨Z302,Z3756,(R (R Z7632 u64 64) u128 128),Z302⟩,⟨Z1115,Z4660,Z1115,Z1115⟩,⟨Z1954,Z5584,Z1954,Z1954⟩,⟨(R u53 Z2754 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z541,Z4097,Z541,Z541⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5017 u42 42) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2126 121),Z5736,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),Z6777,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z706,Z4265,Z706,Z706⟩,⟨Z1473,Z5192,Z1473,Z1473⟩,⟨(R u111 Z2433 111),Z5829,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3102,Z6999,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3583,(R (R Z7352 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u4 Z980 4),(R (R Z4553 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,Z5403,Z1815,Z1815⟩,⟨Z2692,Z6206,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z345 4),Z3800,(R Z7739 u95 95),(R u4 Z345 4)⟩,⟨Z1137,Z4700,Z1137,Z1137⟩,⟨Z2007,(R (R Z5669 u42 42) u106 106),Z2007,Z2007⟩,⟨(R u117 Z2786 117),(R Z6534 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4141,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1326,Z5053,Z1326,Z1326⟩,⟨(R u111 Z2228 111),(R (R Z5764 u42 42) u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2943 121),(R Z6851 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z733,Z4301,Z733,Z733⟩,⟨Z1518,Z5254,Z1518,Z1518⟩,⟨(R u111 Z2449 111),Z5854,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7048,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3637,Z7428,(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),(R (R Z4573 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),Z5523,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2713,Z6286,Z2713,Z2713⟩⟩,⟨⟨Z387,Z3859,Z7821,Z387⟩,⟨(R Z1180 u95 95),Z4905,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2038,Z5695,Z2038,Z2038⟩,⟨(R u117 Z2834 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z638,Z4185,Z638,Z638⟩,⟨(R u91 Z1376 91),Z5112,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2275,(R (R Z5780 u42 42) u106 106),Z2275,Z2275⟩,⟨(R Z2998 u106 106),Z6902,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u96 Z792 96),Z4400,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1573,Z5281,Z1573,Z1573⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5954,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3337,Z7085,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,(R Z7179 u95 95),(R u65 Z24 65)⟩,⟨Z901,Z4492,Z901,Z901⟩,⟨(R u65 Z1700 65),Z5334,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z6042,Z2610,Z2610⟩⟩,⟨⟨(R u14 Z243 14),Z3722,(R Z7537 u95 95),(R u14 Z243 14)⟩,⟨Z1093,Z4606,Z1093,Z1093⟩,⟨(R u117 Z1911 117),Z5552,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2741 117),(R Z6366 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3970,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1228 96),Z4991,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2077,Z5717,Z2077,Z2077⟩,⟨(R Z2906 u128 128),Z6733,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4236,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u96 Z1431 96),Z5157,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 Z2356 46),Z5801,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3073 u64 64),Z6969,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3527,Z7295,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z948 91),Z4529,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1787,(R (R Z5380 u42 42) u106 106),Z1787,Z1787⟩,⟨Z2666,Z6146,Z2666,Z2666⟩⟩,⟨⟨Z323,Z3763,(R (R (R Z7659 u64 64) u95 95) u128 128),Z323⟩,⟨Z1120,Z4672,Z1120,Z1120⟩,⟨(R Z1972 u110 110),Z5655,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2758 53),Z6466,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4112,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1290,Z5030,Z1290,Z1290⟩,⟨Z2191,Z5752,Z2191,Z2191⟩,⟨(R u121 Z2931 121),Z6783,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z711,(R (R Z4274 u42 42) u106 106),Z711,Z711⟩,⟨(R Z1496 u95 95),Z5201,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u111 Z2437 111),Z5835,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7003 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3591,Z7357,(R u4 Z152 4)⟩,⟨(R u4 Z987 4),(R (R Z4558 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z5407,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2697,(R (R Z6232 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z352 4),Z3823,(R (R Z7758 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1153,Z4714,Z1153,Z1153⟩,⟨(R u111 Z2012 111),Z5673,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2806,Z6550,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4150 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1330,Z5067,Z1330,Z1330⟩,⟨Z2235,(R (R Z5768 u42 42) u106 106),Z2235,Z2235⟩,⟨(R u57 Z2947 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u111 Z740 111),Z4309,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u96 Z1528 96),Z5266,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u111 Z2453 111),Z5859,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7057,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3645,(R (R (R Z7460 u64 64) u95 95) u128 128),(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),(R (R Z4578 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),Z5528,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2717,Z6298,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z415 65),Z3868,Z7835,(R u65 Z415 65)⟩,⟨Z1189,Z4921,Z1189,Z1189⟩,⟨Z2055,Z5699,Z2055,Z2055⟩,⟨(R u117 Z2844 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z644,Z4192,Z644,Z644⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5128 u42 42) u106 106),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2287,(R (R Z5784 u42 42) u106 106),Z2287,Z2287⟩,⟨(R u57 Z3002 57),(R (R Z6916 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z806 u78 78),Z4410,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u96 Z1644 96),Z5289,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5970,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3353,Z7118,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R (R Z7136 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4418,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5296,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2582,Z6002,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z186 1),Z3682,Z7474,(R u1 Z186 1)⟩,⟨(R u117 Z1062 117),(R (R Z4583 u42 42) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),Z5540,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2724 53),Z6318,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3877,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1210 96),(R (R Z4942 u42 42) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2060,Z5706,Z2060,Z2060⟩,⟨Z2859,(R (R Z6710 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z649 u78 78),Z4210,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5134,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2293,Z5789,Z2293,Z2293⟩,⟨(R u121 Z3027 121),Z6930,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R (R Z7201 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z913,Z4500,Z913,Z913⟩,⟨(R Z1736 u42 42),Z5355,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,Z6094,Z2635,Z2635⟩⟩,⟨⟨(R Z276 u78 78),Z3732,(R (R Z7566 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1103,Z4625,Z1103,Z1103⟩,⟨(R u46 Z1929 46),Z5564,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2747 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z515,Z4066,Z515,Z515⟩,⟨(R u57 Z1254 57),Z5005,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2082,Z5727,Z2082,Z2082⟩,⟨(R Z2911 u128 128),Z6743,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4244,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u96 Z1439 96),Z5171,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u46 (R u14 Z2364 14) 46),Z5816,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z3092,Z6980,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3540,(R (R Z7306 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z958 91),Z4538,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1799,Z5393,Z1799,Z1799⟩,⟨Z2672,Z6170,Z2672,Z2672⟩⟩,⟨⟨Z332,Z3783,(R (R Z7687 u64 64) u128 128),Z332⟩,⟨Z1125,Z4682,Z1125,Z1125⟩,⟨Z1977,Z5662,Z1977,Z1977⟩,⟨(R u53 Z2763 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4124,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1310,Z5040,Z1310,Z1310⟩,⟨(R Z2215 u47 47),(R (R Z5757 u42 42) u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2936 121),Z6800,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z722,Z4286,Z722,Z722⟩,⟨Z1505,Z5231,Z1505,Z1505⟩,⟨(R u111 Z2442 111),Z5841,(R u111 Z2442 111),(R u111 Z2442 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3606,(R (R (R Z7369 u64 64) u95 95) u128 128),(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R (R Z4564 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z5413,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2703,Z6246,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z367 68),Z3830,(R (R (R Z7786 u64 64) u95 95) u128 128),(R u68 Z367 68)⟩,⟨Z1162,Z4721,Z1162,Z1162⟩,⟨(R u111 Z2021 111),Z5686,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2817 53),(R Z6594 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z603 14),Z4170,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1337,Z5084,Z1337,Z1337⟩,⟨Z2259,(R (R Z5773 u42 42) u106 106),Z2259,Z2259⟩,⟨(R u57 Z2955 57),Z6886,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z752 u95 95),Z4376,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u96 Z1539 96),(R (R Z5271 u42 42) u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2472,Z5865,Z2472,Z2472⟩,⟨(R u111 Z3254 111),(R (R Z7067 u64 64) u128 128),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R (R (R Z7144 u64 64) u95 95) u128 128),(R u1 Z15 1)⟩,⟨Z869,(R (R Z4474 u42 42) u106 106),Z869,Z869⟩,⟨Z1659,Z5310,Z1659,Z1659⟩,⟨Z2599,(R (R Z6025 u64 64) u128 128),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z208 65),Z3689,Z7495,(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),(R (R Z4587 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1887 53),(R (R Z5545 u42 42) u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2732 53),Z6342,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z436,Z3882,Z436,Z436⟩,⟨(R u96 Z1217 96),Z4967,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2067,(R (R Z5710 u42 42) u106 106),Z2067,Z2067⟩,⟨Z2882,Z6721,Z2882,Z2882⟩⟩,⟨⟨(R u14 Z655 14),Z4217,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5149 u42 42) u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2321 u47 47),Z5793,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 Z3037 121),Z6939,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,(R (R Z7247 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z917,Z4510,Z917,Z917⟩,⟨(R Z1760 u106 106),Z5371,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2646,Z6106,Z2646,Z2646⟩⟩,⟨⟨Z289,Z3738,(R (R (R Z7604 u64 64) u95 95) u128 128),Z289⟩,⟨Z1110,Z4642,Z1110,Z1110⟩,⟨(R u46 Z1939 46),Z5570,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2751 117),Z6410,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4082 u42 42) u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 Z1271 121),(R (R Z5014 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z5733,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),Z6764,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4250,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1470,Z5189,Z1470,Z1470⟩,⟨(R u111 Z2430 111),Z5826,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R Z3099 u128 128),(R Z6992 u95 95),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3566,Z7341,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z973 4),Z4548,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,Z5397,Z1808,Z1808⟩,⟨Z2681,Z6178,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z339 4),Z3789,(R (R Z7726 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1129,Z4690,Z1129,Z1129⟩,⟨(R Z2002 u47 47),(R (R Z5666 u42 42) u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2783 117),Z6526,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4133,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1319,Z5045,Z1319,Z1319⟩,⟨(R u111 Z2221 111),(R (R Z5761 u42 42) u106 106),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2940 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z730 u47 47),Z4294,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1509,Z5249,Z1509,Z1509⟩,⟨(R u111 Z2446 111),Z5848,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨(R Z3180 u64 64),Z7037,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3632,(R (R Z7391 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R (R Z4569 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z5417,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2707,Z6266,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z377 68),Z3841,(R (R Z7807 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R Z1177 u95 95),Z4727,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2032,Z5692,Z2032,Z2032⟩,⟨(R u53 Z2821 53),Z6630,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z619,Z4180,Z619,Z619⟩,⟨(R u91 Z1369 91),(R (R Z5105 u42 42) u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2268 u42 42),(R (R Z5777 u42 42) u106 106),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2977 121),Z6899,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z767,Z4385,Z767,Z767⟩,⟨Z1567,(R (R Z5276 u42 42) u106 106),Z1567,Z1567⟩,⟨(R u111 Z2489 111),Z5869,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3323,Z7077,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R (R Z7162 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z891,Z4488,Z891,Z891⟩,⟨(R u65 Z1692 65),(R (R Z5330 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z6036,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z218 65),Z3706,(R Z7522 u95 95),(R u65 Z218 65)⟩,⟨Z1087,Z4597,Z1087,Z1087⟩,⟨(R u117 Z1903 117),(R (R Z5549 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),Z6354,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3886,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1223 96),Z4975,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2072,(R (R Z5714 u42 42) u106 106),Z2072,Z2072⟩,⟨Z2898,Z6726,Z2898,Z2898⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4226,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5154 u42 42) u106 106),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u46 Z2350 46),Z5797,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6953,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3503,(R (R Z7282 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R (R Z4516 u42 42) u106 106),Z940,Z940⟩,⟨(R Z1764 u106 106),(R (R Z5376 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2660,Z6126,Z2660,Z2660⟩⟩,⟨⟨Z303,Z3758,(R (R Z7642 u64 64) u128 128),Z303⟩,⟨Z1116,Z4665,Z1116,Z1116⟩,⟨Z1963,Z5585,Z1963,Z1963⟩,⟨(R u53 Z2755 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z546,Z4105,Z546,Z546⟩,⟨(R u121 Z1279 121),(R (R Z5018 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z5746,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z707,Z4266,Z707,Z707⟩,⟨Z1479,Z5194,Z1479,Z1479⟩,⟨(R u111 Z2434 111),Z5830,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨(R Z3103 u128 128),(R (R Z7000 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3585,(R Z7353 u95 95),(R u4 Z145 4)⟩,⟨(R u4 Z982 4),(R (R Z4554 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,Z5404,Z1816,Z1816⟩,⟨Z2693,Z6210,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z346 4),Z3801,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u4 Z346 4)⟩,⟨Z1143,Z4704,Z1143,Z1143⟩,⟨(R u111 Z2008 111),(R (R Z5670 u42 42) u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2787 117),Z6542,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4142,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1327,Z5061,Z1327,Z1327⟩,⟨Z2230,(R (R Z5765 u42 42) u106 106),Z2230,Z2230⟩,⟨(R u121 Z2944 121),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u111 Z735 111),Z4302,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u14 Z1519 14),Z5256,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u111 Z2450 111),Z5855,(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7052 u64 64) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3641,(R (R Z7433 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1023,(R (R Z4574 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z5524,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2714,(R (R Z6290 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u1 Z389 1),Z3860,(R (R Z7822 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R Z1181 u95 95),Z4909,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2040,Z5696,Z2040,Z2040⟩,⟨(R u117 Z2835 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z639,Z4186,Z639,Z639⟩,⟨(R u91 Z1377 91),Z5113,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2276,(R (R Z5781 u42 42) u106 106),Z2276,Z2276⟩,⟨Z2999,Z6907,Z2999,Z2999⟩⟩,⟨⟨(R u96 Z794 96),Z4402,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5282,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5958,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3341,Z7093,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3428,Z7181,(R u65 Z25 65)⟩,⟨Z903,Z4494,Z903,Z903⟩,⟨Z1706,Z5336,Z1706,Z1706⟩,⟨Z2611,Z6044,Z2611,Z2611⟩⟩,⟨⟨(R u14 Z248 14),Z3725,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u14 Z248 14)⟩,⟨Z1098,Z4612,Z1098,Z1098⟩,⟨(R u117 Z1913 117),Z5555,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2742 117),Z6370,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4050,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1231,(R (R Z4992 u42 42) u106 106),Z1231,Z1231⟩,⟨Z2078,Z5718,Z2078,Z2078⟩,⟨(R Z2907 u128 128),Z6734,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4238,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1432 96),Z5158,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 (R u14 Z2357 14) 46),Z5807,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R Z3074 u64 64),(R (R Z6970 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3530,Z7297,(R u68 (R u65 Z63 65) 68)⟩,⟨Z950,Z4530,Z950,Z950⟩,⟨Z1788,(R (R Z5381 u42 42) u106 106),Z1788,Z1788⟩,⟨Z2667,Z6150,Z2667,Z2667⟩⟩,⟨⟨Z327,Z3775,(R (R Z7666 u64 64) u128 128),Z327⟩,⟨Z1121,Z4674,Z1121,Z1121⟩,⟨Z1973,Z5656,Z1973,Z1973⟩,⟨(R u53 Z2759 53),Z6470,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4116,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1299,Z5032,Z1299,Z1299⟩,⟨Z2198,(R (R Z5753 u42 42) u106 106),Z2198,Z2198⟩,⟨(R u121 Z2932 121),Z6787,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z713,(R (R Z4275 u42 42) u106 106),Z713,Z713⟩,⟨(R Z1497 u95 95),Z5206,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u111 Z2438 111),Z5836,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7004 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3593,(R (R Z7361 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u4 Z989 4),(R (R Z4560 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z5408,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2698,Z6234,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z353 4),Z3826,(R (R Z7762 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1155,Z4717,Z1155,Z1155⟩,⟨Z2013,Z5676,Z2013,Z2013⟩,⟨(R u53 Z2807 53),Z6562,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4154,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1331,Z5074,Z1331,Z1331⟩,⟨Z2239,(R (R Z5769 u42 42) u106 106),Z2239,Z2239⟩,⟨(R u57 Z2948 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z742,Z4310,Z742,Z742⟩,⟨(R u96 Z1530 96),Z5267,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2454,Z5860,Z2454,Z2454⟩,⟨(R Z3233 u64 64),Z7058,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3647,(R (R Z7467 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),(R (R Z4579 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),Z5530,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2718,Z6302,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z418 65),Z3873,(R (R Z7836 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1192,(R (R Z4927 u42 42) u106 106),Z1192,Z1192⟩,⟨Z2056,Z5700,Z2056,Z2056⟩,⟨(R u117 Z2845 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z645,Z4198,Z645,Z645⟩,⟨(R (R u91 Z1389 91) u95 95),Z5129,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R Z2289 u106 106),(R (R Z5785 u42 42) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3010 57),Z6922,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z811,Z4412,Z811,Z811⟩,⟨(R u96 Z1646 96),Z5290,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5974,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3355,(R (R Z7127 u64 64) u128 128),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3385,(R Z7138 u95 95),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4420,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5297,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2583,Z6006,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z202 65),Z3683,(R (R Z7478 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u117 Z1064 117),(R (R Z4584 u42 42) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),(R (R Z5542 u42 42) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),Z6322,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3879,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z4944,Z1212,Z1212⟩,⟨Z2062,Z5707,Z2062,Z2062⟩,⟨Z2878,Z6713,Z2878,Z2878⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4213 u42 42) u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1394,Z5137,Z1394,Z1394⟩,⟨(R Z2294 u106 106),Z5790,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3028 121),(R (R Z6931 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3469,(R (R Z7214 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z914,Z4504,Z914,Z914⟩,⟨(R Z1738 u42 42),Z5362,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2637,(R (R Z6098 u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨(R Z279 u78 78),Z3733,(R (R Z7577 u64 64) u128 128),(R Z279 u78 78)⟩,⟨Z1105,Z4633,Z1105,Z1105⟩,⟨Z1931,Z5565,Z1931,Z1931⟩,⟨(R u117 Z2748 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4068,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5008,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2083,Z5728,Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z4246,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1447,Z5176,Z1447,Z1447⟩,⟨(R u46 (R u14 Z2368 14) 46),Z5819,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨Z3093,(R (R Z6981 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3542,Z7310,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z961 91),Z4540,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1802,Z5394,Z1802,Z1802⟩,⟨Z2675,Z6172,Z2675,Z2675⟩⟩,⟨⟨Z333,Z3784,(R (R Z7696 u64 64) u128 128),Z333⟩,⟨Z1126,Z4686,Z1126,Z1126⟩,⟨Z1984,(R (R Z5663 u42 42) u106 106),Z1984,Z1984⟩,⟨(R u117 Z2780 117),Z6494,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4125,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1313,Z5041,Z1313,Z1313⟩,⟨(R u111 Z2216 111),(R (R Z5758 u42 42) u106 106),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2937 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z727 u47 47),Z4290,(R Z727 u47 47),(R Z727 u47 47)⟩,⟨(R u14 Z1506 14),Z5232,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u111 Z2443 111),Z5843,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7026 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3611,(R (R Z7382 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),(R (R Z4565 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z5414,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2704,Z6250,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z371 68),Z3835,(R Z7789 u95 95),(R u68 Z371 68)⟩,⟨Z1165,Z4722,Z1165,Z1165⟩,⟨(R u111 Z2023 111),Z5687,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2818 53),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z609 14),Z4174,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1338,Z5086,Z1338,Z1338⟩,⟨(R Z2264 u42 42),(R (R Z5774 u42 42) u106 106),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2973 121),(R Z6892 u95 95),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z758,Z4380,Z758,Z758⟩,⟨(R u96 Z1541 96),(R (R Z5273 u42 42) u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5866,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R Z3259 u95 95) u128 128),Z7070,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R (R Z7151 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z875,(R (R Z4475 u42 42) u106 106),Z875,Z875⟩,⟨(R u1 Z1663 1),Z5311,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2600,(R (R Z6026 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z212 65),Z3691,Z7510,(R u65 Z212 65)⟩,⟨Z1070,(R (R Z4588 u42 42) u106 106),Z1070,Z1070⟩,⟨(R u53 Z1888 53),(R (R Z5546 u42 42) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2735 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z440,Z3883,Z440,Z440⟩,⟨(R u96 Z1219 96),(R (R Z4969 u42 42) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2068,(R (R Z5711 u42 42) u106 106),Z2068,Z2068⟩,⟨(R Z2883 u64 64),(R Z6722 u95 95),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z4220,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5150 u42 42) u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u111 Z2334 111),Z5794,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6940,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R (R Z7256 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z924,Z4512,Z924,Z924⟩,⟨Z1761,(R (R Z5373 u42 42) u106 106),Z1761,Z1761⟩,⟨Z2648,Z6110,Z2648,Z2648⟩⟩,⟨⟨Z291,Z3739,(R (R Z7617 u64 64) u128 128),Z291⟩,⟨Z1113,Z4654,Z1113,Z1113⟩,⟨(R u46 Z1942 46),Z5582,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2752 117),(R Z6414 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4084 u42 42) u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5015 u42 42) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2123 121),Z5734,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z6765,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4252,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1471,Z5190,Z1471,Z1471⟩,⟨(R u111 Z2431 111),Z5827,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨(R Z3100 u128 128),Z6994,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3568,(R (R Z7342 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z976 4),Z4549,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,Z5399,Z1813,Z1813⟩,⟨Z2683,Z6182,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z340 4),Z3791,(R Z7733 u95 95),(R u4 Z340 4)⟩,⟨Z1134,Z4694,Z1134,Z1134⟩,⟨(R Z2003 u47 47),(R (R Z5667 u42 42) u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2784 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4134,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1320,Z5048,Z1320,Z1320⟩,⟨(R u111 Z2222 111),(R (R Z5762 u42 42) u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2941 121),Z6843,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z731 u47 47),Z4297,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u14 Z1510 14),Z5250,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u111 Z2447 111),Z5849,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7038,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3633,(R (R Z7397 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R (R Z4570 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),Z5521,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2709,Z6270,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z378 68),Z3854,(R (R Z7817 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1178,Z4728,Z1178,Z1178⟩,⟨Z2033,Z5693,Z2033,Z2033⟩,⟨(R u53 Z2822 53),Z6634,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z625,Z4182,Z625,Z625⟩,⟨(R u91 Z1370 91),Z5109,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2273,(R (R Z5778 u42 42) u106 106),Z2273,Z2273⟩,⟨(R u121 Z2979 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z783 u32 32),Z4392,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1568,Z5277,Z1568,Z1568⟩,⟨Z2498,Z5871,Z2498,Z2498⟩,⟨Z3327,Z7080,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R (R Z7166 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z895,Z4489,Z895,Z895⟩,⟨(R u65 Z1694 65),Z5332,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,Z6038,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z219 65),Z3719,(R (R Z7530 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1088,Z4600,Z1088,Z1088⟩,⟨(R u117 Z1905 117),(R (R Z5550 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2739 117),Z6358,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z3934 u42 42) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1224,Z4977,Z1224,Z1224⟩,⟨Z2073,(R (R Z5715 u42 42) u106 106),Z2073,Z2073⟩,⟨Z2901,(R (R Z6730 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u14 Z660 14),Z4230,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5155 u42 42) u106 106),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u46 Z2351 46),Z5798,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3052,Z6957,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3505,(R (R Z7286 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z941 u27 27),Z4520,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1765,(R (R Z5378 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2661,Z6130,Z2661,Z2661⟩⟩,⟨⟨Z307,Z3759,Z7650,Z307⟩,⟨Z1118,Z4667,Z1118,Z1118⟩,⟨Z1966,Z5586,Z1966,Z1966⟩,⟨(R u53 Z2756 53),Z6450,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4106,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1280 121),(R (R Z5019 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),Z5748,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2929 57),Z6779,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z708,Z4270,Z708,Z708⟩,⟨Z1481,(R (R Z5198 u42 42) u106 106),Z1481,Z1481⟩,⟨(R u111 Z2435 111),Z5833,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R Z3104 u128 128),(R Z7001 u95 95),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3586,Z7354,(R u4 Z146 4)⟩,⟨(R u4 Z984 4),(R (R Z4556 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,Z5405,Z1817,Z1817⟩,⟨Z2694,Z6226,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z347 4),Z3803,(R (R Z7747 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1146,Z4706,Z1146,Z1146⟩,⟨Z2010,(R (R Z5671 u42 42) u106 106),Z2010,Z2010⟩,⟨(R u117 Z2788 117),Z6546,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4144,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1328,(R (R Z5063 u42 42) u106 106),Z1328,Z1328⟩,⟨(R u111 Z2233 111),(R (R Z5766 u42 42) u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2945 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z736,Z4306,Z736,Z736⟩,⟨(R u14 Z1520 14),(R (R Z5258 u42 42) u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u111 Z2451 111),Z5856,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨(R Z3209 u110 110),Z7053,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3642,(R (R Z7443 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R (R Z4576 u42 42) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),Z5525,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,(R (R Z6292 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z398 1),Z3861,Z7825,(R u1 Z398 1)⟩,⟨Z1182,(R (R Z4911 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2044,Z5697,Z2044,Z2044⟩,⟨(R u117 Z2836 117),Z6654,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z640,Z4188,Z640,Z640⟩,⟨(R u91 Z1381 91),Z5114,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2278,(R (R Z5782 u42 42) u106 106),Z2278,Z2278⟩,⟨(R u57 Z3000 57),(R Z6908 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4406,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1576 u27 27) u32 32),Z5283,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5962,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3351,(R (R Z7094 u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3430,(R (R Z7187 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z905,Z4496,Z905,Z905⟩,⟨Z1712,Z5338,Z1712,Z1712⟩,⟨Z2613,Z6054,Z2613,Z2613⟩⟩,⟨⟨Z264,Z3726,(R (R Z7545 u64 64) u128 128),Z264⟩,⟨Z1099,Z4616,Z1099,Z1099⟩,⟨(R u117 Z1914 117),Z5556,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2743 117),Z6377,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z493,Z4056,Z493,Z493⟩,⟨Z1235,Z4995,Z1235,Z1235⟩,⟨Z2079,Z5723,Z2079,Z2079⟩,⟨Z2908,Z6736,Z2908,Z2908⟩⟩,⟨⟨(R u14 Z664 14),Z4241,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1433 96),Z5167,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u46 (R u14 Z2358 14) 46),Z5808,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R Z3075 u64 64),(R Z6973 u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3531,(R Z7298 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z952 91),Z4532,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1789,Z5382,Z1789,Z1789⟩,⟨Z2668,Z6162,Z2668,Z2668⟩⟩,⟨⟨Z328,Z3776,(R (R Z7672 u64 64) u128 128),Z328⟩,⟨Z1122,Z4676,Z1122,Z1122⟩,⟨(R Z1974 u110 110),Z5657,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2760 53),Z6474,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4118,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1300,Z5034,Z1300,Z1300⟩,⟨Z2199,(R (R Z5754 u42 42) u106 106),Z2199,Z2199⟩,⟨(R u121 Z2933 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z716,(R (R Z4276 u42 42) u106 106),Z716,Z716⟩,⟨Z1498,Z5207,Z1498,Z1498⟩,⟨(R u111 Z2439 111),Z5837,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7007 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3594,(R Z7363 u95 95),(R u4 Z154 4)⟩,⟨(R u4 Z990 4),(R (R Z4561 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z5409,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2699,Z6236,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z361 68),Z3827,(R (R Z7768 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1156,Z4718,Z1156,Z1156⟩,⟨(R u111 Z2014 111),Z5679,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2808 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z595,Z4158,Z595,Z595⟩,⟨Z1334,(R (R Z5078 u42 42) u106 106),Z1334,Z1334⟩,⟨Z2242,(R (R Z5770 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u57 Z2950 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u111 Z744 111),Z4312,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1533,(R (R Z5268 u42 42) u106 106),Z1533,Z1533⟩,⟨(R u46 Z2465 46),Z5861,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7062,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3649,Z7468,(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),(R (R Z4580 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),Z5531,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),Z6306,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3874,(R (R Z7842 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),Z4933,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2057,Z5701,Z2057,Z2057⟩,⟨(R u117 Z2846 117),Z6682,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z646 u78 78),Z4200,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5130,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R Z2290 u106 106),(R (R Z5786 u42 42) u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3011 57),(R Z6923 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4414,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1649 96),Z5291,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2560,Z5978,Z2560,Z2560⟩,⟨Z3357,(R Z7128 u95 95),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3386,(R Z7139 u95 95),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4472,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5308,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2585,Z6010,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z206 65),Z3684,(R (R Z7482 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u117 Z1065 117),(R (R Z4585 u42 42) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1883 53),(R (R Z5543 u42 42) u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2728 53),Z6326,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3880,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1213 96),Z4950,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2064,(R (R Z5708 u42 42) u106 106),Z2064,Z2064⟩,⟨(R Z2880 u64 64),Z6716,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4214 u42 42) u106 106),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1410,(R (R Z5138 u42 42) u106 106),Z1410,Z1410⟩,⟨Z2295,Z5791,Z2295,Z2295⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6934,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,(R (R Z7226 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z915,Z4506,Z915,Z915⟩,⟨Z1744,(R (R Z5363 u42 42) u106 106),Z1744,Z1744⟩,⟨Z2639,(R (R Z6100 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R Z280 u78 78),Z3735,(R (R Z7587 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1107,Z4634,Z1107,Z1107⟩,⟨(R u46 Z1935 46),Z5568,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2749 117),Z6402,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u91 Z525 91),Z4076,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 Z1268 121),(R (R Z5012 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z5729,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z6754,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4248,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1450,Z5182,Z1450,Z1450⟩,⟨(R u111 Z2428 111),Z5821,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3094,Z6990,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3550,(R (R Z7319 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z966,Z4542,Z966,Z966⟩,⟨Z1803,Z5395,Z1803,Z1803⟩,⟨Z2677,Z6174,Z2677,Z2677⟩⟩,⟨⟨Z334,Z3786,(R (R (R Z7704 u64 64) u95 95) u128 128),Z334⟩,⟨Z1127,Z4688,Z1127,Z1127⟩,⟨(R Z1998 u47 47),(R (R Z5664 u42 42) u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2781 117),Z6506,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4126,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1316,Z5042,Z1316,Z1316⟩,⟨Z2219,(R (R Z5759 u42 42) u106 106),Z2219,Z2219⟩,⟨(R u121 Z2938 121),Z6827,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z728 u47 47),Z4291,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1507,Z5233,Z1507,Z1507⟩,⟨(R u111 Z2444 111),Z5844,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7030 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3613,Z7383,(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),(R (R Z4566 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z5415,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2705,Z6254,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z372 68),Z3837,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u68 Z372 68)⟩,⟨Z1167,Z4723,Z1167,Z1167⟩,⟨Z2026,Z5689,Z2026,Z2026⟩,⟨(R u53 Z2819 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z613,Z4177,Z613,Z613⟩,⟨Z1339,Z5087,Z1339,Z1339⟩,⟨(R Z2266 u42 42),(R (R Z5775 u42 42) u106 106),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2974 121),Z6894,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z4381 u42 42) u106 106),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1544,(R (R Z5274 u42 42) u106 106),Z1544,Z1544⟩,⟨(R u111 Z2485 111),Z5867,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3317,Z7072,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z7156,(R u1 Z18 1)⟩,⟨Z882,(R (R Z4476 u42 42) u106 106),Z882,Z882⟩,⟨(R u1 Z1674 1),Z5312,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2601,(R (R Z6028 u64 64) u128 128),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z213 65),Z3692,(R (R Z7511 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1076,Z4589,Z1076,Z1076⟩,⟨(R u53 Z1891 53),(R (R Z5547 u42 42) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2736 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3884,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1221,Z4971,Z1221,Z1221⟩,⟨Z2070,(R (R Z5712 u42 42) u106 106),Z2070,Z2070⟩,⟨Z2891,Z6724,Z2891,Z2891⟩⟩,⟨⟨(R u14 Z657 14),Z4221,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u91 Z1424 91),(R (R Z5151 u42 42) u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u111 Z2336 111),Z5795,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u121 Z3039 121),(R (R Z6945 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R (R (R Z7264 u64 64) u95 95) u128 128),Z35⟩,⟨Z930,(R (R Z4513 u42 42) u106 106),Z930,Z930⟩,⟨(R Z1762 u106 106),(R (R Z5374 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,Z6114,Z2649,Z2649⟩⟩,⟨⟨Z301,Z3741,(R (R Z7626 u64 64) u128 128),Z301⟩,⟨Z1114,Z4658,Z1114,Z1114⟩,⟨Z1947,Z5583,Z1947,Z1947⟩,⟨Z2753,Z6442,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z538 91),Z4088,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5016 u42 42) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2125 121),Z5735,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),Z6769,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z705,Z4258,Z705,Z705⟩,⟨Z1472,Z5191,Z1472,Z1472⟩,⟨(R u111 Z2432 111),Z5828,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R Z3101 u128 128),Z6996,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3570,Z7343,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z978 4),Z4552,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,Z5401,Z1814,Z1814⟩,⟨Z2690,Z6186,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z341 4),Z3799,(R Z7734 u95 95),(R u4 Z341 4)⟩,⟨Z1135,Z4698,Z1135,Z1135⟩,⟨(R u111 Z2005 111),(R (R Z5668 u42 42) u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2785 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4136,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1322,Z5052,Z1322,Z1322⟩,⟨Z2224,(R (R Z5763 u42 42) u106 106),Z2224,Z2224⟩,⟨(R u121 Z2942 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z732,Z4298,Z732,Z732⟩,⟨(R u14 Z1517 14),Z5253,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u111 Z2448 111),Z5852,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R Z3206 u128 128),Z7043,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3635,(R (R Z7410 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R (R Z4572 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),(R (R Z5522 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2710,Z6274,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z379 68),Z3858,Z7818,(R u68 Z379 68)⟩,⟨(R Z1179 u95 95),Z4732,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2035,Z5694,Z2035,Z2035⟩,⟨(R u117 Z2833 117),Z6646,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z637,Z4184,Z637,Z637⟩,⟨(R u91 Z1375 91),Z5111,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2274,(R (R Z5779 u42 42) u106 106),Z2274,Z2274⟩,⟨(R u121 Z2981 121),Z6901,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u96 Z790 96),Z4398,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1569,Z5278,Z1569,Z1569⟩,⟨(R (R Z2506 u110 110) u128 128),Z5872,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3331,(R (R Z7081 u64 64) u128 128),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3425,(R (R Z7172 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z899,Z4490,Z899,Z899⟩,⟨(R u65 Z1698 65),Z5333,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,Z6040,Z2609,Z2609⟩⟩,⟨⟨Z225,Z3721,(R Z7533 u95 95),Z225⟩,⟨Z1090,Z4605,Z1090,Z1090⟩,⟨(R u117 Z1907 117),Z5551,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),Z6362,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z3935 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1226 96),Z4978,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2076,(R (R Z5716 u42 42) u106 106),Z2076,Z2076⟩,⟨Z2904,Z6732,Z2904,Z2904⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4234,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u91 Z1430 91),(R (R Z5156 u42 42) u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z5800,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨Z3072,(R (R Z6958 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3506,(R (R Z7292 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z942 u27 27),Z4521,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1782,(R (R Z5379 u42 42) u106 106),Z1782,Z1782⟩,⟨Z2665,Z6142,Z2665,Z2665⟩⟩,⟨⟨Z315,Z3762,(R (R Z7651 u64 64) u128 128),Z315⟩,⟨Z1119,Z4668,Z1119,Z1119⟩,⟨(R Z1971 u110 110),(R (R Z5653 u42 42) u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2757 53),Z6454,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4108,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1288,(R (R Z5020 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2189,Z5750,Z2189,Z2189⟩,⟨(R u121 Z2930 121),Z6781,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z710,(R (R Z4273 u42 42) u106 106),Z710,Z710⟩,⟨(R Z1495 u95 95),Z5200,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u111 Z2436 111),Z5834,(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨Z3105,(R Z7002 u95 95),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3589,Z7356,(R u4 Z148 4)⟩,⟨(R u4 Z986 4),(R (R Z4557 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z5406,Z1818,Z1818⟩,⟨Z2695,(R (R Z6230 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u4 Z351 4),Z3806,(R (R Z7753 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1151,Z4708,Z1151,Z1151⟩,⟨(R u111 Z2011 111),Z5672,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2789 117),Z6549,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4149 u42 42) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1329,Z5065,Z1329,Z1329⟩,⟨(R u111 Z2234 111),(R (R Z5767 u42 42) u106 106),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z2946,Z6867,Z2946,Z2946⟩⟩,⟨⟨(R u111 Z738 111),Z4308,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u96 Z1527 96),Z5261,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u111 Z2452 111),Z5858,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3211,Z7056,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3644,(R (R Z7452 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),(R (R Z4577 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z5526,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,Z6294,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z405 1),Z3866,(R (R Z7832 u64 64) u128 128),(R u1 Z405 1)⟩,⟨Z1186,Z4919,Z1186,Z1186⟩,⟨Z2052,Z5698,Z2052,Z2052⟩,⟨(R u117 Z2843 117),Z6666,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z641,Z4190,Z641,Z641⟩,⟨(R u91 Z1387 91),Z5127,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2285,(R (R Z5783 u42 42) u106 106),Z2285,Z2285⟩,⟨(R u57 Z3001 57),Z6910,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4409,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1643 96),Z5288,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5966,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3352,(R (R Z7117 u64 64) u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3443,(R Z7193 u95 95),(R u65 Z27 65)⟩,⟨Z908,Z4497,Z908,Z908⟩,⟨(R Z1734 u42 42),Z5339,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2623,Z6062,Z2623,Z2623⟩⟩,⟨⟨Z270,Z3727,(R (R Z7556 u64 64) u128 128),Z270⟩,⟨Z1100,Z4620,Z1100,Z1100⟩,⟨(R u117 Z1917 117),Z5562,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2744 117),Z6379,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z500,Z4058,Z500,Z500⟩,⟨(R u57 Z1242 57),Z4998,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2080,Z5725,Z2080,Z2080⟩,⟨(R Z2909 u128 128),Z6738,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4242,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1435,Z5168,Z1435,Z1435⟩,⟨(R u46 Z2362 46),Z5812,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3086,Z6975,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3534,Z7301,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z954 91),Z4534,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1790,Z5383,Z1790,Z1790⟩,⟨Z2670,(R (R Z6166 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z329,Z3778,(R (R Z7677 u64 64) u128 128),Z329⟩,⟨Z1123,Z4677,Z1123,Z1123⟩,⟨(R Z1975 u110 110),Z5659,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2761 53),Z6486,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4120,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1302,Z5035,Z1302,Z1302⟩,⟨(R Z2210 u47 47),(R (R Z5755 u42 42) u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2934 121),Z6796,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z717,Z4278,Z717,Z717⟩,⟨(R Z1499 u95 95),Z5223,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u111 Z2440 111),Z5838,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3595,(R Z7364 u95 95),(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R (R Z4562 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z5411,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2700,Z6238,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z365 68),Z3828,(R Z7776 u95 95),(R u68 Z365 68)⟩,⟨Z1158,Z4719,Z1158,Z1158⟩,⟨(R u111 Z2018 111),Z5681,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2809 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z599,Z4165,Z599,Z599⟩,⟨Z1335,Z5080,Z1335,Z1335⟩,⟨Z2247,(R (R Z5771 u42 42) u106 106),Z2247,Z2247⟩,⟨(R u57 Z2951 57),Z6884,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u111 Z746 111),Z4373,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1535,(R (R Z5269 u42 42) u106 106),Z1535,Z1535⟩,⟨(R u46 Z2467 46),Z5862,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7063,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3651,Z7469,(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),(R (R Z4581 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),(R (R Z5532 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),Z6310,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3875,(R (R Z7848 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R Z1207 u32 32),Z4935,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2058,Z5704,Z2058,Z2058⟩,⟨(R u117 Z2847 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z647 u78 78),Z4206,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u91 Z1391 91),Z5131,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2291 u106 106),(R (R Z5787 u42 42) u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3013 57),Z6925,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4416,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5294,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2576,Z5990,Z2576,Z2576⟩,⟨Z3359,Z7132,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35751 ok35751)
