import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31638 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3522863) (lf 155659) (lf 155659)) (node (lf 8707709976289488486564) (lf 131955220676686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920481182758551566) (lf 7674566188674247294990) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1859787) (lf 140748629180454) (lf 1859787) (lf 1859787))) (node (node (lf 113261375783055) (lf 3318163) (lf 113261375783055) (lf 113261375783055)) (node (lf 12550824083) (lf 124804099964942) (lf 12550824083) (lf 12550824083)) (node (lf 14564352197) (lf 140749299908628) (lf 14564352197) (lf 14564352197)) (node (lf 141303419314385) (lf 1153030369411907652) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6107389979) (lf 1425454) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504365) (lf 124805576359972) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567305453124927564) (lf 7969849206241004863510) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 16712130791)) (node (node (lf 126455515512999) (lf 139653278580836) (lf 126455515512999) (lf 126455515512999)) (node (lf 1035945575462789314) (lf 7010402336126691033100) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 135805324288199) (lf 7231952427191074488352) (lf 135805324288199) (lf 135805324288199)) (lf 17249067247))) (node (node (node (lf 335897) (lf 3440955) (lf 335897) (lf 335897)) (node (lf 105015240155307) (lf 138553766936676) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712209) (lf 828740402936217614) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 936845485690978352) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940559) (lf 3211625) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 127558583386132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384919) (lf 6789095455934860443670) (lf 14564384919) (lf 14564384919)) (lf 974899)) (node (node (lf 4228079639) (lf 139650460008506) (lf 4228079639) (lf 4228079639)) (node (lf 4228341807) (lf 124806381666352) (lf 4228341807) (lf 4228341807)) (node (lf 139652608213198) (lf 140747555438614) (lf 139652608213198) (lf 139652608213198)) (lf 136905775325369)) (node (node (lf 15637749927) (lf 117659287601196) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 7674566187574735667212) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642341) (lf 1153025968949411872) (lf 66528037642341) (lf 66528037642341)) (lf 9482770506747171700960))) (node (node (node (lf 1812062219) (lf 3227975) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 9150621001731984375886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858316945) (lf 693636807732150292) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449927759) (lf 1153025970560024632) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 3424627) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 1022418280818081818) (lf 8120639513) (lf 8120639513)) (node (lf 12691900403601495359512) (lf 720658409925640214) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1859795)) (node (node (lf 2617548835) (lf 126457528238156) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044462) (lf 891816086956720188) (lf 139650796044462) (lf 139650796044462)) (node (lf 141302345441441) (lf 7010591495007622332442) (lf 141302345441441) (lf 141302345441441)) (lf 9445854496202495295672)) (node (node (lf 12550774955) (lf 8412643134799017001006) (lf 12550774955) (lf 12550774955)) (node (lf 13758980235) (lf 1153049057351761932) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803301) (lf 6936768495413189017636) (lf 136905372803301) (lf 136905372803301)) (lf 3293449))) (node (node (node (lf 112711552835723) (lf 3424599) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030833297) (lf 936825694951440396) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906966672) (lf 882793492458504212) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129454063665) (lf 1153035866433257532) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797335) (lf 3506557) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 1022424878290599968) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9150593986187843141784) (lf 7674638250666331865110) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2072821)) (node (node (lf 99517413531813) (lf 138552827412566) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758963909) (lf 140754334302278) (lf 13758963909) (lf 13758963909)) (node (lf 130307766132933) (lf 6936714450018637217824) (lf 130307766132933) (lf 130307766132933)) (lf 114852565098911132447113276)) (node (node (lf 90673421238059478307651620) (lf 8855464075059188760628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 7674521152677973508110) (lf 114912724082885) (lf 114912724082885)) (node (lf 909411) (lf 792724800056721446) (lf 909411) (lf 909411)) (lf 3408159)))) (node (node (node (node (lf 548883) (lf 3260721) (lf 548883) (lf 548883)) (node (lf 8707709976289488437388) (lf 126458199326806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300559) (lf 6789140487533087719438) (lf 114912858300559) (lf 114912858300559)) (node (lf 1663147) (lf 7674674293757002055728) (lf 1663147) (lf 1663147))) (node (node (lf 2214731791) (lf 3490145) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286629) (lf 124804636262420) (lf 33538930286629) (lf 33538930286629)) (node (lf 16376332498) (lf 1044936275599491092) (lf 16376332498) (lf 16376332498)) (node (lf 9445818464107210014928) (lf 1153049061244076102) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 119857170497674) (lf 113261777895476) (lf 119857170497674) (lf 119857170497674)) (node (lf 1423171021246464044) (lf 1022418281623388198) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 15101255887) (lf 7305793441184017317910) (lf 15101255887) (lf 15101255887)) (lf 16577781975)) (node (node (lf 3288670247) (lf 139653412798566) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 792710503452540940) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394310) (lf 828750298540867616) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 17114718399))) (node (node (node (lf 1253521) (lf 3244349) (lf 1253521) (lf 1253521)) (node (lf 131403519221927) (lf 138555109113976) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192783) (lf 846754801445732366) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 1153040263674527792) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879587985) (lf 3342697) (lf 11879587985) (lf 11879587985)) (node (lf 1098981675520925860) (lf 1022408384944848918) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14430036119) (lf 7674539171474529533974) (lf 14430036119) (lf 14430036119)) (lf 111830139851395718072385586)) (node (node (lf 1288063580436119566) (lf 1785946) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 69823216705583) (lf 140749300523056) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555735073) (lf 6936696432321592819738) (lf 53332555735073) (lf 53332555735073)) (lf 136905641238745)) (node (node (lf 12416589993) (lf 136350985551916) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 1153011673955860492) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642281) (lf 7674737335355692335136) (lf 66528037642281) (lf 66528037642281)) (lf 1157564758855909600))) (node (node (node (lf 13624254603) (lf 3391821) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 138001326563388) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573265) (lf 846759197344448532) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449731119) (lf 1153030368606601272) (lf 7449731119) (lf 7449731119))) (node (node (lf 1243022086067363858) (lf 3375481) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 136901614280857) (lf 1022431474957811738) (lf 136901614280857) (lf 136901614280857)) (node (lf 14564384969) (lf 6936714444521079078934) (lf 14564384969) (lf 14564384969)) (lf 2007157)) (node (node (lf 11476983971) (lf 139651667968076) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 103360737542204) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 7674701303260138422298) (lf 843875) (lf 843875)) (lf 1007675)) (node (node (lf 11745452171) (lf 102266661453876) (lf 11745452171) (lf 11745452171)) (node (lf 14698504387) (lf 828740400520003598) (lf 14698504387) (lf 14698504387)) (node (lf 136904835899561) (lf 7674674287159932289060) (lf 136904835899561) (lf 136904835899561)) (lf 3244301))) (node (node (node (lf 918828891648401546) (lf 3211609) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1080961229026295952) (lf 140752723214348) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107619411) (lf 140748226035732) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363561) (lf 140750105575484) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410069) (lf 3408255) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648939) (lf 124805307924512) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191374922) (lf 7010591492808599076886) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 2007221)) (node (node (lf 1026915284316102818) (lf 131956025983066) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 47834058006599) (lf 140752723771472) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497435301) (lf 1153011675298037792) (lf 130307497435301) (lf 130307497435301)) (lf 9445872513900345131196)) (node (node (lf 103915460059301) (lf 9150666023434607001652) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 6493947546356924235790) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 7674674288259443916838) (lf 811051) (lf 811051)) (lf 3244321)))) (node (node (node (node (lf 1335435) (lf 3473719) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 125358956118106) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040730831) (lf 1153012773601722382) (lf 16040730831) (lf 16040730831)) (node (lf 8389533805) (lf 1153024870511509552) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473613) (lf 3424613) (lf 3288473613) (lf 3288473613)) (node (lf 64325524299797) (lf 124805710135316) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 972880879511109652) (lf 1761367) (lf 1761367)) (node (lf 9445818464106941382832) (lf 140751984623704) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 981886983751221386) (lf 131953475846196) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100905971885) (lf 1022435873809694758) (lf 139100905971885) (lf 139100905971885)) (node (lf 17114554583) (lf 7674737329858134196246) (lf 17114554583) (lf 17114554583)) (lf 13872496543863466164312)) (node (node (lf 3825541157) (lf 138555109113976) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 6789077436038792790028) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 7674692299359418548256) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141304359002337))) (node (node (node (lf 1646745) (lf 3547567) (lf 1646745) (lf 1646745)) (node (lf 96218744414351) (lf 8265123241897275113548) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 855762000700489742) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484269) (lf 7674692312553558081592) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 4228177943) (lf 1022431474689376278) (lf 4228177943) (lf 4228177943)) (node (lf 53332287348809) (lf 1153006177068728342) (lf 53332287348809) (lf 53332287348809)) (lf 2007251)) (node (node (lf 6509830161) (lf 1966192) (lf 6509830161) (lf 6509830161)) (node (lf 1040447) (lf 1022425979412856888) (lf 1040447) (lf 1040447)) (node (lf 15101272273) (lf 7969714100451206758426) (lf 15101272273) (lf 15101272273)) (lf 141303956185273)) (node (node (lf 1400875) (lf 113261375242286) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 7010591487311040937996) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205353373736) (lf 8560226086891635212320) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3416479))) (node (node (node (lf 11476885643) (lf 3440975) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 1022401787203895308) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353741) (lf 1044917583901540372) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194287) (lf 140749837140024) (lf 16175194287) (lf 16175194287))) (node (node (lf 118207768879251) (lf 3473785) (lf 118207768879251) (lf 118207768879251)) (node (lf 1116994424494424216) (lf 1022407286104293408) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043033) (lf 8560027923010472411158) (lf 136903762043033) (lf 136903762043033)) (lf 8389566565)) (node (node (lf 55528894341157) (lf 131955220676686) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 1022431477373730878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 1153025968546758682) (lf 1892579) (lf 1892579)) (lf 2056379)) (node (node (lf 1417261) (lf 123157382692916) (lf 1417261) (lf 1417261)) (node (lf 51132458688525) (lf 140747017977870) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052579048063144) (lf 7969840206738331500580) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162383))) (node (node (node (lf 5301739535) (lf 3342681) (lf 5301739535) (lf 5301739535)) (node (lf 3959857203) (lf 1022401787338113038) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 90166127788052) (lf 1794259) (lf 1794259)) (node (lf 141303419363505) (lf 936853182272372798) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5973155865) (lf 3539327) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276699) (lf 1022408385884373028) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388194831515674) (lf 828744800982728726) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 8121147479)) (node (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (node (lf 12027664488512367419458) (lf 127558583386204) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1892455) (lf 7010555469509138186272) (lf 1892455) (lf 1892455)) (lf 2089087)) (node (node (lf 130304007577765) (lf 139650460008506) (lf 130304007577765) (lf 130304007577765)) (node (lf 936861435992506508) (lf 7674539167076483022862) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1941731) (lf 8560136018197622521894) (lf 1941731) (lf 1941731)) (lf 3195173)))) (node (node (node (node (lf 1597603) (lf 3277113) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122169894) (lf 136354475212896) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893197967) (lf 1153018271159943182) (lf 13893197967) (lf 13893197967)) (node (lf 7315693613) (lf 8560172052492199690288) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 3424615) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995749) (lf 124807186710548) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419007622332438) (lf 140751447654420) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 958547)) (node (node (lf 2214780943) (lf 123157785346106) (lf 2214780943) (lf 2214780943)) (node (lf 138551150198956) (lf 1022425978875985968) (lf 138551150198956) (lf 138551150198956)) (node (lf 123159933796558) (lf 8560226081394077073430) (lf 123159933796558) (lf 123159933796558)) (lf 141303956299993)) (node (node (lf 7046897705) (lf 98967589650476) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1153006176397639692) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498665) (lf 7674701306558673305632) (lf 57731273498665) (lf 57731273498665)) (lf 141304224751857))) (node (node (node (lf 1006739467) (lf 3293509) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 8486511193479468286030) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461298454544) (lf 1153035863346249742) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523751535) (lf 7305766438277950718008) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 3457393) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 140752723296278) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 7010483406417541988374) (lf 66526963769417) (lf 66526963769417)) (lf 2023635)) (node (node (lf 15033704600) (lf 113263388508236) (lf 15033704600) (lf 15033704600)) (node (lf 139650796044462) (lf 1044959920468590648) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101206689) (lf 6936714446720102334490) (lf 15101206689) (lf 15101206689)) (lf 9445854497302812360888)) (node (node (lf 3959775267) (lf 125356003328046) (lf 3959775267) (lf 3959775267)) (node (lf 6107521035) (lf 1153024868095590412) (lf 6107521035) (lf 6107521035)) (node (lf 136905372803303) (lf 140748226527264) (lf 136905372803303) (lf 136905372803303)) (lf 3178761))) (node (node (node (lf 1206988890464952330) (lf 3244369) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 132503030849709) (lf 1022413881831981068) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353681) (lf 738678302235164692) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718415) (lf 891816086486958140) (lf 17114718415) (lf 17114718415))) (node (node (lf 14362542231) (lf 3391869) (lf 14362542231) (lf 14362542231)) (node (lf 94905178124558541550665770) (lf 1022418281220735008) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885001) (lf 1153012774138593302) (lf 16711885001) (lf 16711885001)) (lf 16712114405)) (node (node (lf 95119098552483) (lf 125358687682646) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459221259950293061) (lf 1022435875957178438) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 57731139018789) (lf 140747823874074) (lf 57731139018789) (lf 57731139018789)) (lf 14020088513050675347548)) (node (node (lf 33538393350181) (lf 138550545711156) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 6789077437138304417806) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052578913616040) (lf 7674728330355460833316) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227925))) (node (node (node (lf 113811198697611) (lf 3473755) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550840499) (lf 1022418280012775438) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 846773490995822612) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856689) (lf 1153040264614051902) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416458905) (lf 131952938975276) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 1022420480512458788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817037) (lf 846759199492243478) (lf 53332555817037) (lf 53332555817037)) (lf 1040503)) (node (node (lf 127005338427555) (lf 126459138850916) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 5534662810227242549260) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 8560081971703559094304) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 1720444884832075838)) (node (node (lf 103915460010125) (lf 126457528238156) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027648652) (lf 6789122473134578204686) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1958115) (lf 1153025969352065062) (lf 1958115) (lf 1958115)) (lf 3227943))))) (node (node (node (node (node (lf 286731) (lf 3178801) (lf 286731) (lf 286731)) (node (lf 8707655931444491223180) (lf 138552290541646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920480632667160590) (lf 720654011879129102) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859755) (lf 6936804530807277813808) (lf 1859755) (lf 1859755))) (node (node (lf 113261375774858) (lf 3375457) (lf 113261375774858) (lf 113261375774858)) (node (lf 837768498751226002) (lf 1044959917650018318) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16443449541) (lf 846777889042399252) (lf 16443449541) (lf 16443449541)) (node (lf 141303419314353) (lf 1153035866970128452) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 120409073868947) (lf 113261375242286) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570860085) (lf 1044959919126413348) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101288663) (lf 855766398747000854) (lf 15101288663) (lf 15101288663)) (lf 16712130775)) (node (node (lf 126455515504802) (lf 131956831289446) (lf 126455515504802) (lf 126455515504802)) (node (lf 1035945575865450695) (lf 7674485122781442850828) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 135805324288167) (lf 7305739403486046912544) (lf 135805324288167) (lf 135805324288167)) (lf 141304358887615))) (node (node (node (lf 598041) (lf 3473723) (lf 598041) (lf 598041)) (node (lf 97318524510351) (lf 131956831289446) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 8560117990604973473806) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980517101) (lf 8560226095687728234544) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715085) (lf 3228009) (lf 10805715085) (lf 10805715085)) (node (lf 1098981675520925874) (lf 17181728788) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 119311441649815) (lf 6936669408524805292054) (lf 119311441649815) (lf 119311441649815)) (lf 811091)) (node (node (lf 4228079631) (lf 1671244) (lf 4228079631) (lf 4228079631)) (node (lf 516155) (lf 1044959919931719728) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 1153049058022850582) (lf 1843297) (lf 1843297)) (lf 141303956283625)) (node (node (lf 11879653541) (lf 119858310889516) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 8560009903114404757516) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227529) (lf 7674728328156437577760) (lf 62129454227529) (lf 62129454227529)) (lf 1157564759124410608))) (node (node (node (lf 9597722763) (lf 3260743) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 8486529217773582450784) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085573321) (lf 720658405899026452) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449927727) (lf 7674728341350577111096) (lf 7449927727) (lf 7449927727))) (node (node (lf 945853788618670227) (lf 3506547) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 66524279119913) (lf 846761398985261082) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297584074776) (lf 8560009908611962896406) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1859763)) (node (node (lf 11208532131) (lf 131955086458956) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 936852083230507068) (lf 4765294659) (lf 4765294659)) (node (lf 141302345375905) (lf 1153022670011826202) (lf 141302345375905) (lf 141302345375905)) (lf 1024123)) (node (node (lf 11611234443) (lf 8486430111093989425198) (lf 11611234443) (lf 11611234443)) (node (lf 13893198019) (lf 675618010907705358) (lf 13893198019) (lf 13893198019)) (node (lf 132506789388489) (lf 1153018272636338212) (lf 132506789388489) (lf 132506789388489)) (lf 3326217))) (node (node (node (lf 112711552868493) (lf 3473751) (lf 112711552868493) (lf 112711552868493)) (node (lf 797232803100295312) (lf 1022431474018287628) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8855446076609906933904) (lf 936836688792256532) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510992464) (lf 972880879779774524) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410071) (lf 3539325) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559987) (lf 1022425977802244128) (lf 105016045559987) (lf 105016045559987)) (node (lf 1794139) (lf 792716003963699222) (lf 1794139) (lf 1794139)) (lf 16980549813)) (node (node (lf 125905692598437) (lf 139652339056726) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369609413) (lf 1022435876628267088) (lf 15369609413) (lf 15369609413)) (node (lf 130307766132901) (lf 7674584212968361459744) (lf 130307766132901) (lf 130307766132901)) (lf 141304224719037)) (node (node (lf 97318390292645) (lf 9150611980239078457396) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 675618015605342222) (lf 114912724082829) (lf 114912724082829)) (node (lf 909387) (lf 8560081975002093977638) (lf 909387) (lf 909387)) (lf 3490079)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 6936714440123032567822) (lf 14027448519) (lf 14027448519)) (node (lf 9224444023323630321834) (lf 8560118009296671146032) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473615) (lf 3514795) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286613) (lf 124804904730644) (lf 33538930286613) (lf 33538930286613)) (node (lf 134154915823812) (lf 140749836845076) (lf 134154915823812) (lf 134154915823812)) (node (lf 9445818464107210014896) (lf 1153040265822011472) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 119859250946194) (lf 123157382692916) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399665325) (lf 846767996055027750) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114603735) (lf 7674728322658879438870) (lf 17114603735) (lf 17114603735)) (lf 1144050661371723990)) (node (node (lf 3825541159) (lf 136355548954736) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 5903633720499123699724) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394278) (lf 8560118000500578123808) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 9445881521099734106302))) (node (node (node (lf 1384593) (lf 3277117) (lf 1384593) (lf 1384593)) (node (lf 105015240155279) (lf 8412643151291691417676) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843418185) (lf 1153024868229808142) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906676941) (lf 140749300269104) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 3359083) (lf 14027071633) (lf 14027071633)) (node (lf 4228325415) (lf 846759199962005526) (lf 4228325415) (lf 4228325415)) (node (lf 16577650839) (lf 7969687076654419230742) (lf 16577650839) (lf 16577650839)) (lf 2023669)) (node (node (lf 1288063580033433614) (lf 1835104) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 8523341883) (lf 140754334122032) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 7010483408616565243930) (lf 53332287299617) (lf 53332287299617)) (lf 136905641238713)) (node (node (lf 15637815465) (lf 138550008840236) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 1153012773467504652) (lf 15638077641) (lf 15638077641)) (node (lf 108807456308923179341512744) (lf 8560181050895361425440) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1157563659344281824))) (node (node (node (lf 10403045515) (lf 3457357) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688721) (lf 1022395190134030348) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595473) (lf 855766396733407252) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194343) (lf 8560226100085774745656) (lf 16175194343) (lf 16175194343))) (node (node (lf 151736094490645) (lf 3408249) (lf 151736094490645) (lf 151736094490645)) (node (lf 101716906541208) (lf 124804905271322) (lf 101716906541208) (lf 101716906541208)) (node (lf 16711885015) (lf 7010501420816051503126) (lf 16711885015) (lf 16711885015)) (lf 8389599349)) (node (node (lf 12013854883) (lf 123159127523406) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 1044938474623098940) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 7969849208440028119066) (lf 811075) (lf 811075)) (lf 2072827)) (node (node (lf 12550758563) (lf 112162266251316) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 846754799297921038) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803273) (lf 8560118002699601379364) (lf 136905372803273) (lf 136905372803273)) (lf 3260685))) (node (node (node (lf 112161729912970) (lf 3227993) (lf 112161729912970) (lf 112161729912970)) (node (lf 1080961228892078224) (lf 140754333827084) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107586627) (lf 792723697592205332) (lf 6107586627) (lf 6107586627)) (node (lf 132507192074449) (lf 1153049060572987452) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972893717) (lf 3441023) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648923) (lf 1044959918857977888) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388745191374874) (lf 7231952421693516349462) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2023543)) (node (node (lf 1026919682362613922) (lf 136354072559706) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 56630151028807) (lf 140754334384208) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074085041039229124) (lf 747685505248051232) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 1153060609606975676)) (node (node (lf 103915460059277) (lf 126456320278586) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 6789095451536813932558) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 8560118003799113007142) (lf 614443) (lf 614443)) (lf 3277089)))) (node (node (node (node (lf 1597579) (lf 3522871) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 131956025983066) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448463) (lf 7010555459613533536270) (lf 14027448463) (lf 14027448463)) (node (lf 7584194637) (lf 855780692398161968) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 3457381) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 124806381305876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1044938474622779412) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818463007429755056) (lf 140753058463836) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2214813719) (lf 139650057355316) (lf 2214813719) (lf 2214813719)) (node (lf 103916332548268) (lf 1044959919260631078) (lf 103916332548268) (lf 103916332548268)) (node (lf 17114554575) (lf 891795195766030358) (lf 17114554575) (lf 17114554575)) (lf 13872496543863466164280)) (node (node (lf 7046766629) (lf 139654620758136) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 7010438364923710062604) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 7969840204539308245024) (lf 1908841) (lf 1908841)) (lf 141304358969585))) (node (node (node (lf 1646761) (lf 3178821) (lf 1646761) (lf 1646761)) (node (lf 105015105904783) (lf 8412724216084984234060) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901350691461298487368) (lf 1153025967741452302) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 15906480301) (lf 8560136028093227171896) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 3375473) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544570687526) (lf 124804636835862) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 66526963769431) (lf 6493974572352735019030) (lf 66526963769431) (lf 66526963769431)) (lf 2007219)) (node (node (lf 1297089471455625232) (lf 2031736) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8523341871) (lf 936849884207251512) (lf 8523341871) (lf 8523341871)) (node (lf 17248821465) (lf 720660608948895770) (lf 17248821465) (lf 17248821465)) (lf 141303956054201)) (node (node (lf 3154485291) (lf 117659421818926) (lf 3154485291) (lf 3154485291)) (node (lf 6107537483) (lf 7674674273965792755724) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404901) (lf 1153035864554209312) (lf 132506789404901) (lf 132506789404901)) (lf 3514795))) (node (node (node (lf 13624369291) (lf 3457359) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914660876304) (lf 1022405085738827788) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556881) (lf 140747554865172) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718439) (lf 855787289467928636) (lf 17114718439) (lf 17114718439))) (node (node (lf 10201784466) (lf 3187075) (lf 10201784466) (lf 10201784466)) (node (lf 136351858360472) (lf 1022408385615937568) (lf 136351858360472) (lf 136351858360472)) (node (lf 15101272265) (lf 7010510428015306260502) (lf 15101272265) (lf 15101272265)) (lf 8389566517)) (node (node (lf 10773132750418941878306) (lf 136353267253326) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1613893) (lf 140754334236734) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 7969930273233320935450) (lf 1859779) (lf 1859779)) (lf 2072701)) (node (node (lf 33538393350187) (lf 125356405981236) (lf 33538393350187) (lf 33538393350187)) (node (lf 51132727140421) (lf 5682272792713718054926) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855486620552901755048) (lf 846766896073637924) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211535))) (node (node (node (lf 5301985295) (lf 3359067) (lf 5301985295) (lf 5301985295)) (node (lf 483379) (lf 1022405085873045518) (lf 483379) (lf 483379)) (node (lf 1728707) (lf 1044925280483049492) (lf 1728707) (lf 1728707)) (node (lf 132507191877809) (lf 8560226103384309628990) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805780631) (lf 102266124582956) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 1022413883442593828) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698569883) (lf 8560117995003019984918) (lf 14698569883) (lf 14698569883)) (lf 991351)) (node (node (lf 6912598055) (lf 126458870415456) (lf 6912598055) (lf 6912598055)) (node (lf 12027736546106405347394) (lf 17181728860) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 57731273252903) (lf 7674638256163890004000) (lf 57731273252903) (lf 57731273252903)) (lf 1720444884832141422)) (node (node (lf 103915728511117) (lf 113263388508236) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 693632414114856974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056429) (lf 1153024869840420902) (lf 2056429) (lf 2056429)) (lf 3260709)))) (node (node (node (node (lf 106663500726410) (lf 3309881) (lf 106663500726410) (lf 106663500726410)) (node (lf 91277957943850287122169870) (lf 138553498501216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893165199) (lf 6936804512115580141582) (lf 13893165199) (lf 13893165199)) (node (lf 8389501005) (lf 1153029268558086192) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956877) (lf 3457383) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 124807857881108) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384979) (lf 140753058463764) (lf 14564384979) (lf 14564384979)) (lf 958515)) (node (node (lf 4228128791) (lf 125356808634426) (lf 4228128791) (lf 4228128791)) (node (lf 1135011022429913260) (lf 936845486160740400) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139653010899158) (lf 1153035863883120662) (lf 139653010899158) (lf 139653010899158)) (lf 141303956299961)) (node (node (lf 11342766245) (lf 102266124582956) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 6493974566855176880140) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 7969849211738563002400) (lf 66528037642343) (lf 66528037642343)) (lf 141304224751841))) (node (node (node (lf 1812045835) (lf 3342661) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 8855446074954330406990) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461164236816) (lf 1153040261392826382) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211023) (lf 7674701319752812838968) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 3825639465) (lf 1022405086678351898) (lf 3825639465) (lf 3825639465)) (node (lf 12691900407449987498056) (lf 7231844335302459260950) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 2023603)) (node (node (lf 15033704592) (lf 119860458373196) (lf 15033704592) (lf 15033704592)) (node (lf 17047216314) (lf 140752723574840) (lf 17047216314) (lf 17047216314)) (node (lf 17248821409) (lf 1153012774407028762) (lf 17248821409) (lf 17248821409)) (lf 9445854497302812229816)) (node (node (lf 3959775243) (lf 136351119769646) (lf 3959775243) (lf 3959775243)) (node (lf 13893214411) (lf 1153029266142167052) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 1153049058693939232) (lf 132506789404873) (lf 132506789404873)) (lf 3211529))) (node (node (node (lf 1207006482650996746) (lf 3260753) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 132503030849705) (lf 1022418279878557708) (lf 132503030849705) (lf 132503030849705)) (node (lf 8855446076609906966728) (lf 792721498568917012) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718383) (lf 1153030368875036732) (lf 17114718383) (lf 17114718383))) (node (node (lf 14362534034) (lf 3416479) (lf 14362534034) (lf 14362534034)) (node (lf 94905178124558541550665754) (lf 846764697520144416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 6789194535126662774806) (lf 16711884953) (lf 16711884953)) (lf 2040053)) (node (node (lf 99517413499043) (lf 126458199326806) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931139) (lf 124807858061382) (lf 13758931139) (lf 13758931139)) (node (lf 107598678076773038304280644) (lf 1153049058291286042) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 14020088513050675347516)) (node (node (lf 26941055082509) (lf 8486430114392524308532) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 6936651389728249266190) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909421) (lf 1153030367264423972) (lf 909421) (lf 909421)) (lf 3277077))) (node (node (node (lf 95667176464522) (lf 3490139) (lf 95667176464522) (lf 95667176464522)) (node (lf 12148170915) (lf 846754801915494414) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 882802288551657492) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347153) (lf 140750239793214) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14563942553) (lf 136350985551916) (lf 14563942553) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 1022424878559035428) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725987057755) (lf 1153024868766679062) (lf 68725987057755) (lf 68725987057755)) (lf 7986798679)) (node (node (lf 95668787273890) (lf 131956697071716) (lf 95668787273890) (lf 95668787273890)) (node (lf 127008023109831) (lf 5903597691702104670220) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726957799) (lf 1153018272367902752) (lf 135805726957799) (lf 135805726957799)) (lf 14093884496544902529086)) (node (node (lf 130304812884133) (lf 131955086458956) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 6936696425724523053070) (lf 1695823) (lf 1695823)) (node (lf 2056431) (lf 1153030367398641702) (lf 2056431) (lf 2056431)) (lf 3326247))))) (node (node (node (node (node (lf 548875) (lf 3211569) (lf 548875) (lf 548875)) (node (lf 8707709976289488486540) (lf 123159664394326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300615) (lf 8560009904213916385294) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056395) (lf 7010591507102250238000) (lf 2056395) (lf 2056395))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 140752723230734) (lf 1482805) (lf 1482805)) (node (lf 134154915823812) (lf 936849882931986452) (lf 134154915823812) (lf 134154915823812)) (node (lf 132506789224625) (lf 140750642446404) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120409073868939) (lf 102266661453876) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570860077) (lf 140752723410980) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101288655) (lf 8560145016600784257046) (lf 15101288655) (lf 15101288655)) (lf 17114783975)) (node (node (lf 1384489) (lf 136354877866086) (lf 1384489) (lf 1384489)) (node (lf 1035945575865442498) (lf 1152999579327774732) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 128108608413863) (lf 7674674284960909033504) (lf 128108608413863) (lf 128108608413863)) (lf 17249067199))) (node (node (node (lf 598057) (lf 3506491) (lf 598057) (lf 598057)) (node (lf 105015240155303) (lf 136355548954736) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434573) (lf 1153022669206519822) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177933) (lf 1153035865627951152) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 3260777) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319140) (lf 1022401787874983958) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804250415255) (lf 7010456384819777716246) (lf 135804250415255) (lf 135804250415255)) (lf 811059)) (node (node (lf 4228046863) (lf 1687630) (lf 4228046863) (lf 4228046863)) (node (lf 8523341883) (lf 140749300326448) (lf 8523341883) (lf 8523341883)) (node (lf 53332555800657) (lf 6493974574551758274586) (lf 53332555800657) (lf 53332555800657)) (lf 141303956283609)) (node (node (lf 12416524453) (lf 123156845821996) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 1153009474932572172) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738601) (lf 8560172043696106668064) (lf 66527500738601) (lf 66527500738601)) (lf 1157564759124410592))) (node (node (node (lf 10403029131) (lf 3293511) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 8855464099248444571744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595529) (lf 738672804676943892) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735119) (lf 8560172056890246201400) (lf 8523735119) (lf 8523735119))) (node (node (lf 1243022086067363858) (lf 3539315) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 11511308765289616048152) (lf 855768598240018458) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691900407449987383320) (lf 1153009475603660822) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1728691)) (node (node (lf 11476967587) (lf 136353133035596) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 1022431477239513148) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214162190496) (lf 7010609509406131847194) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 1040507)) (node (node (lf 11745452195) (lf 8855364992568851546158) (lf 11745452195) (lf 11745452195)) (node (lf 14698537163) (lf 693632409685622798) (lf 14698537163) (lf 14698537163)) (node (lf 132506789388457) (lf 6936804524210208047140) (lf 132506789388457) (lf 132506789388457)) (lf 3178765))) (node (node (node (lf 94567664820362) (lf 3490135) (lf 94567664820362) (lf 94567664820362)) (node (lf 1080961229026328744) (lf 1044959917515800588) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8855446076609772716176) (lf 87967104499732) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992432) (lf 1153040264479834172) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893719) (lf 3359103) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559979) (lf 1022431475360464928) (lf 105016045559979) (lf 105016045559979)) (node (lf 51133398212635) (lf 1153018271696814102) (lf 51133398212635) (lf 51133398212635)) (lf 2007269)) (node (node (lf 125906229502117) (lf 123159932829786) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649893058) (lf 124808529150032) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 134705812644037) (lf 738678305993293856) (lf 134705812644037) (lf 134705812644037)) (lf 141304224653501)) (node (node (lf 103915728511147) (lf 8855473082258443518004) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 1153003977508569102) (lf 112713566560397) (lf 112713566560397)) (node (lf 909355) (lf 1153018272770555942) (lf 909355) (lf 909355)) (lf 3522847)))) (node (node (node (node (lf 1161964990027153418) (lf 3424565) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 26941189349415) (lf 136353804124246) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967751) (lf 8560027918612425900046) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 1153022671488221232) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 3375461) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 124805307432980) (lf 31339638464533) (lf 31339638464533)) (node (lf 16376283332) (lf 855787287454646292) (lf 16376283332) (lf 16376283332)) (node (lf 8892402629997261095088) (lf 140751447752784) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 119859250946186) (lf 125356405981236) (lf 119859250946186) (lf 119859250946186)) (node (lf 139100906021045) (lf 1022425978204897318) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114603727) (lf 882787996511272982) (lf 17114603727) (lf 17114603727)) (lf 2039929)) (node (node (lf 7046766631) (lf 138554572243056) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 6051207673089068548108) (lf 7047028807) (lf 7047028807)) (node (lf 8781695141208057757862) (lf 1153022670414479392) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 141304359002361))) (node (node (node (lf 1646737) (lf 3309885) (lf 1646737) (lf 1646737)) (node (lf 131404458762415) (lf 9150512914241415659596) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192781) (lf 7674701296663068655630) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676909) (lf 1153049059767681072) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 3391851) (lf 14027202705) (lf 14027202705)) (node (lf 4228325399) (lf 1022421579084578838) (lf 4228325399) (lf 4228325399)) (node (lf 9076770979996205891734) (lf 693636812161368086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056437)) (node (node (lf 1318945) (lf 1867876) (lf 1318945) (lf 1318945)) (node (lf 516143) (lf 846777891659677752) (lf 516143) (lf 516143)) (node (lf 1585320401323098192) (lf 7231844337501482516506) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 136905641107641)) (node (node (lf 15637881001) (lf 98967723868206) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 7674638245168773726220) (lf 15638143177) (lf 15638143177)) (node (lf 108807751456828358694338600) (lf 7969930276531855818784) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162371))) (node (node (node (lf 11476787339) (lf 3359055) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672337) (lf 124803965157388) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556937) (lf 936831191234035732) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 1153035866164822072) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 136351858458792) (lf 1044959918455324698) (lf 136351858458792) (lf 136351858458792)) (node (lf 14564384921) (lf 7674584207470803320854) (lf 14564384921) (lf 14564384921)) (lf 8121131109)) (node (node (lf 8338730055520019054755) (lf 125358150811726) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 140750105632828) (lf 14161600707) (lf 14161600707)) (node (lf 811043) (lf 855768597770256410) (lf 811043) (lf 811043)) (lf 2089211)) (node (node (lf 12550758539) (lf 117659824472116) (lf 12550758539) (lf 12550758539)) (node (lf 8043708269824413548682) (lf 855761998686879758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803241) (lf 7010609514903689986084) (lf 136905372803241) (lf 136905372803241)) (lf 3293453))) (node (node (node (lf 112161729937549) (lf 3277145) (lf 112161729937549) (lf 112161729937549)) (node (lf 1466419) (lf 124804099375118) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 828752495148040212) (lf 6107586579) (lf 6107586579)) (node (lf 132507192074417) (lf 1153030369009254462) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825475609) (lf 3473791) (lf 3825475609) (lf 3825475609)) (node (lf 103916399583387) (lf 140752723378208) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388745191309338) (lf 7674674279463350894614) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 8523817079)) (node (node (lf 1026919682631049378) (lf 138553095848026) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 124809066020952) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229092) (lf 1153012774809681952) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 1153060609606910140)) (node (node (lf 103915728511141) (lf 131953878499386) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 7010456380421731205134) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288176133264657432618) (lf 1153022670817132582) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3326241)))) (node (node (node (node (lf 1335443) (lf 3211577) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 136354072559706) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 7674638246268285353998) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194605) (lf 1153025970023153712) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288604689) (lf 3359079) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447603) (lf 124806918242324) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104419557713788998) (lf 140750105313300) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 974965)) (node (node (lf 2214813711) (lf 1523770) (lf 2214813711) (lf 2214813711)) (node (lf 1135011022429913260) (lf 1022418282294476848) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17114521807) (lf 8560181045397803286550) (lf 17114521807) (lf 17114521807)) (lf 13872496543863466033208)) (node (node (lf 3825606697) (lf 139654889193596) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 675616916093714444) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243941) (lf 846764697050382368) (lf 62129454243941) (lf 62129454243941)) (lf 141304358969569))) (node (node (node (lf 109962438312080) (lf 3195205) (lf 109962438312080) (lf 109962438312080)) (node (lf 105015105872015) (lf 9371954907919625748556) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553310987325458780586000) (lf 1153029266276384782) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9298240007367613317292) (lf 1153024871048380472) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812111379) (lf 3408241) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544570687510) (lf 137998776369174) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 53332287348761) (lf 6789122477532624715798) (lf 53332287348761) (lf 53332287348761)) (lf 2056439)) (node (node (lf 10805772432) (lf 2064508) (lf 10805772432) (lf 10805772432)) (node (lf 140200551866543) (lf 1022431476971077688) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101272225) (lf 8560009910810986151962) (lf 15101272225) (lf 15101272225)) (lf 136904835801273)) (node (node (lf 3959791659) (lf 119858445107246) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 1153022669072302092) (lf 6107553867) (lf 6107553867)) (node (lf 136904835916005) (lf 1153040262600785952) (lf 136904835916005) (lf 136904835916005)) (lf 3547567))) (node (node (node (lf 7453250302387237781643) (lf 3490127) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524526761) (lf 1022407284762116108) (lf 97318524526761) (lf 97318524526761)) (node (lf 132505178579089) (lf 720660604922314772) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911055) (lf 1153025970828460092) (lf 16040911055) (lf 16040911055))) (node (node (lf 117657945956498) (lf 3219847) (lf 117657945956498) (lf 117657945956498)) (node (lf 1116994424494424216) (lf 1022413883174158368) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16711950553) (lf 7674593214670058078230) (lf 16711950553) (lf 16711950553)) (lf 7852564533)) (node (node (lf 10773348923201055662114) (lf 138552290541646) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1459208065542299714) (lf 140754334285892) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1859747) (lf 936833391063072794) (lf 1859747) (lf 1859747)) (lf 68727329366077)) (node (node (lf 33538124898341) (lf 131953475846196) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388872717) (lf 5903633721598635327502) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 8560136017098110894116) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178773))) (node (node (node (lf 9961593105863934074890) (lf 3391835) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3959840803) (lf 1022407284896333838) (lf 3959840803) (lf 3959840803)) (node (lf 1728659) (lf 846767993437601812) (lf 1728659) (lf 1728659)) (node (lf 141303419347177) (lf 1153035866567475262) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12416393367) (lf 1409068) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 1022418281489170468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14698504347) (lf 1153022669743390742) (lf 14698504347) (lf 14698504347)) (lf 8523800679)) (node (node (lf 10847144907794660253730) (lf 131956428636256) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12027736550504451858498) (lf 140753059471464) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 108203214782563847118798918) (lf 7969786161343779700768) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 14093884496544902529086)) (node (node (lf 130304812916909) (lf 117661435084876) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062963875027697804) (lf 1153006176531857422) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941707) (lf 7674701309857208188966) (lf 1941707) (lf 1941707)) (lf 3309861)))) (node (node (node (node (lf 335889) (lf 3359035) (lf 335889) (lf 335889)) (node (lf 91277957943849737030778894) (lf 126459138850916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040714383) (lf 7010591488410552565774) (lf 16040714383) (lf 16040714383)) (node (lf 8389500973) (lf 1153030368069730352) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715087) (lf 3506535) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025317) (lf 124808529051668) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384967) (lf 5903651740395191353366) (lf 14564384967) (lf 14564384967)) (lf 974947)) (node (node (lf 4228128783) (lf 131953878499386) (lf 4228128783) (lf 4228128783)) (node (lf 138551150149804) (lf 1022431476434206768) (lf 138551150149804) (lf 138551150149804)) (node (lf 139653010899150) (lf 1153040261929697302) (lf 139653010899150) (lf 139653010899150)) (lf 136905775456473)) (node (node (lf 11879653543) (lf 112161729380396) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 6789122472035066576908) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243913) (lf 855771896305139744) (lf 62129454243913) (lf 62129454243913)) (lf 141304224686305))) (node (node (node (lf 2885787659) (lf 3162439) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715651750) (lf 9371954909019137376334) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573325) (lf 140747018567694) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584210991) (lf 7969849224932702535736) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 3506545) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 1022407285701640218) (lf 8120639541) (lf 8120639541)) (node (lf 12691792317210438467608) (lf 7674566193072293806102) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2056403)) (node (node (lf 123156108083344) (lf 123158993305676) (lf 123156108083344) (lf 123156108083344)) (node (lf 139650796044462) (lf 855787289937690684) (lf 139650796044462) (lf 139650796044462)) (node (lf 141302345441489) (lf 7010555466210603302938) (lf 141302345441489) (lf 141302345441489)) (lf 9187586568371679461560)) (node (node (lf 11745468587) (lf 138550143057966) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 1153035863212032012) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404841) (lf 6936723459416915230756) (lf 132506789404841) (lf 132506789404841)) (lf 3227913))) (node (node (node (lf 1207006484530044938) (lf 3293521) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 132503030849681) (lf 846753702403866636) (lf 132503030849681) (lf 132503030849681)) (node (lf 8265082710607389065360) (lf 828750296124751892) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040714415) (lf 7969930291925018607676) (lf 16040714415) (lf 16040714415))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 1022420480244023328) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930377) (lf 7010555464011580047382) (lf 136904298930377) (lf 136904298930377)) (lf 16712114357)) (node (node (lf 125905692565667) (lf 131955757547606) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 1044959921408114758) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 6493992592248802672672) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 14020088513050675216444)) (node (node (lf 33538393350157) (lf 8486511179185817124916) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827885064449117683724) (lf 7010438366023221690382) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893003) (lf 8560226089090658467876) (lf 893003) (lf 893003)) (lf 3293461))) (node (node (node (lf 113259362508938) (lf 3539291) (lf 113259362508938) (lf 113259362508938)) (node (lf 12148170899) (lf 1022425976594284558) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 936845484885409812) (lf 14698569923) (lf 14698569923)) (node (lf 141303419347121) (lf 1153049060707205182) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14564139161) (lf 138550008840236) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 1022425978070679588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 7231979443291280621590) (lf 68725718605901) (lf 68725718605901)) (lf 974935)) (node (node (lf 1035923583082487970) (lf 136354743648356) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 963883583378350274) (lf 6493893502061884063756) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 131407277777095) (lf 6936804522011184791584) (lf 131407277777095) (lf 131407277777095)) (lf 17249067255)) (node (node (lf 130304812884109) (lf 138552156323916) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 7010483402019495477262) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958091) (lf 1153035864956862502) (lf 1958091) (lf 1958091)) (lf 3440941))))) (node (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (node (lf 8707709974640019669132) (lf 125358687682646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 1153009475066789902) (lf 14027448523) (lf 14027448523)) (node (lf 2056363) (lf 7231952435987167510576) (lf 2056363) (lf 2056363))) (node (node (lf 1140973581) (lf 3473761) (lf 1140973581) (lf 1140973581)) (node (lf 33538661834789) (lf 140754333843470) (lf 33538661834789) (lf 33538661834789)) (node (lf 14497235140) (lf 101161244229652) (lf 14497235140) (lf 14497235140)) (node (lf 141303419117745) (lf 1153035867104346182) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 102264984453258) (lf 1474612) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810925) (lf 1022413883576811558) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114603739) (lf 1153025968278323222) (lf 17114603739) (lf 17114603739)) (lf 17114783959)) (node (node (lf 2751782949) (lf 138553901154406) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 720652908340871180) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 7969822190140798730272) (lf 131407143297191) (lf 131407143297191)) (lf 17114783935))) (node (node (node (lf 1188989886728962064) (lf 3522875) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 97318524477583) (lf 138554572243056) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523155985) (lf 7010609502809062080526) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175177901) (lf 972874282710007856) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940557) (lf 3309929) (lf 14026940557) (lf 14026940557)) (node (lf 1098981675319574692) (lf 1022405086409916438) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430134423) (lf 7231817313704694988822) (lf 14430134423) (lf 14430134423)) (lf 679987)) (node (node (lf 1288063580436119574) (lf 1753174) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 4228341807) (lf 140752723509296) (lf 4228341807) (lf 4228341807)) (node (lf 53332555800609) (lf 6789122479731647971354) (lf 53332555800609) (lf 53332555800609)) (lf 141303956283577)) (node (node (lf 15637749925) (lf 125355869110316) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 7674584201973245181964) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 1153029267484344352) (lf 66528037642313) (lf 66528037642313)) (lf 1157564759124345056))) (node (node (node (lf 11476770955) (lf 3342663) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 8855473106447699329120) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 828744798566531092) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735087) (lf 1153029269094957112) (lf 8523735087) (lf 8523735087))) (node (node (lf 151734215417874) (lf 3252619) (lf 151734215417874) (lf 151734215417874)) (node (lf 136901614280873) (lf 1022425977399590938) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101272279) (lf 6789140491931134230550) (lf 15101272279) (lf 15101272279)) (lf 9224480056518695862450)) (node (node (lf 12013838499) (lf 138552156323916) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 972880880249536572) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 1153024869035114522) (lf 827491) (lf 827491)) (lf 1007707)) (node (node (lf 12550791339) (lf 8486511175887282241582) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 720654007852498958) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899593) (lf 7010591500505180471332) (lf 136904835899593) (lf 136904835899593)) (lf 3195149))) (node (node (node (lf 112159850864778) (lf 3178841) (lf 112159850864778) (lf 112159850864778)) (node (lf 1080961229026328720) (lf 140746884407308) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728595) (lf 1044923081459761172) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 1044938474623041596) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797333) (lf 3383707) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559963) (lf 1022435873407041568) (lf 105016045559963) (lf 105016045559963)) (node (lf 50033349713947) (lf 6936804516513626652694) (lf 50033349713947) (lf 50033349713947)) (lf 16443547829)) (node (node (lf 810742502202319010) (lf 126458467762266) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630279) (lf 1044959922079203408) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 8560027928508030550048) (lf 128108474179749) (lf 128108474179749)) (lf 1153060609606975724)) (node (node (lf 97318390292621) (lf 9150620987438333214772) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 5903651735997144842254) (lf 130306155323589) (lf 130306155323589)) (node (lf 811083) (lf 6936804525309719674918) (lf 811083) (lf 811083)) (lf 3211553)))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1204363) (lf 1204363)) (node (lf 26941189349391) (lf 138552827412566) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858267791) (lf 747675609643401230) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194661) (lf 846773493143404592) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 3391845) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 124805575901204) (lf 33538661720085) (lf 33538661720085)) (node (lf 16376332484) (lf 936852081955274772) (lf 16376332484) (lf 16376332484)) (node (lf 9445818464107209818288) (lf 1153049061915164752) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 981886983751221386) (lf 126455917625396) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021037) (lf 1022431475763118118) (lf 139100906021037) (lf 139100906021037)) (node (lf 14698602703) (lf 1153029266813255702) (lf 14698602703) (lf 14698602703)) (lf 66527500640313)) (node (node (lf 3288670245) (lf 139654083887216) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 6493929530858903093260) (lf 5436416069) (lf 5436416069)) (node (lf 9076843046387410583718) (lf 7010609512704666730528) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141304359002353))) (node (node (node (lf 1384601) (lf 3350935) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 9371873843126332932172) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418129) (lf 7969849201842958352398) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484301) (lf 7010609525898806263864) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 3457387) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825524759) (lf 1022425977131155478) (lf 3825524759) (lf 3825524759)) (node (lf 1777753) (lf 8559982887014198624278) (lf 1777753) (lf 1777753)) (lf 2007267)) (node (node (lf 6509830169) (lf 1884262) (lf 6509830169) (lf 6509830169)) (node (lf 8523341871) (lf 1022420481854636088) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323032608) (lf 7674566195271317061658) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 141303956185305)) (node (node (lf 8560118009301034123428) (lf 102266258800686) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 1153018271025725452) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 936836689597956128) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260675))) (node (node (node (lf 13624270987) (lf 3408207) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 1022399588180606988) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579145) (lf 82469546278932) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194319) (lf 1153040264211398712) (lf 16175194319) (lf 16175194319))) (node (node (lf 712727) (lf 3449251) (lf 712727) (lf 712727)) (node (lf 136351858458776) (lf 140752723329050) (lf 136351858458776) (lf 136351858458776)) (node (lf 136904298930391) (lf 738672808435154966) (lf 136904298930391) (lf 136904298930391)) (lf 8121131061)) (node (node (lf 1351717) (lf 126457662455886) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 140754334220348) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 8560145018799807512602) (lf 1876195) (lf 1876195)) (lf 2056411)) (node (node (lf 6862972516324592599178) (lf 119858847760436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 1044913185855012878) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 7674692301558441803812) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3326221))) (node (node (node (lf 1171471) (lf 3293529) (lf 1171471) (lf 1171471)) (node (lf 434227) (lf 1022399588314824718) (lf 434227) (lf 434227)) (node (lf 1761491) (lf 936838887815544852) (lf 1761491) (lf 1761491)) (node (lf 141303419363537) (lf 7969930293024530235454) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5972959257) (lf 3506559) (lf 5972959257) (lf 5972959257)) (node (lf 105015911276715) (lf 140754333990944) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584816600607743361050) (lf 7969822184643240591382) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 8121147495)) (node (node (lf 1026919682631073957) (lf 139652607492186) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 56630687948871) (lf 140754334449752) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 6789194540624220913696) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1139548161054703804)) (node (node (lf 97318390243469) (lf 138550948364346) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697860) (lf 7231817309306648477710) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958125) (lf 846767995585265702) (lf 1958125) (lf 1958125)) (lf 3178789)))) (node (node (node (node (lf 1597587) (lf 3227961) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 131956428636256) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893198023) (lf 792711605917188110) (lf 13893198023) (lf 13893198023)) (node (lf 8389501029) (lf 7674728336952530599984) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436088337) (lf 3408231) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740197) (lf 103360737280020) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419557713788950) (lf 936853181466918932) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 958563)) (node (node (lf 4228128795) (lf 117660227125306) (lf 4228128795) (lf 4228128795)) (node (lf 138551150198964) (lf 846773493613166640) (lf 138551150198964) (lf 138551150198964)) (node (lf 1144037465285902542) (lf 936831192039817238) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 141303956300009)) (node (node (lf 7046832169) (lf 95669054717996) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 1153003977374351372) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1153024869437767712) (lf 66527500755045) (lf 66527500755045)) (lf 141304358904033))) (node (node (node (lf 1138699) (lf 3260741) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 8412724217184495861838) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461298487312) (lf 1153030365788028942) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584211047) (lf 7231979461982978293816) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 3441009) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544167936022) (lf 1044959918186889238) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 66526426882073) (lf 6936696430122569564182) (lf 66526426882073) (lf 66526426882073)) (lf 2023651)) (node (node (lf 123156108083344) (lf 2080894) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819316910) (lf 124806918537272) (lf 12819316910) (lf 12819316910)) (node (lf 17248821457) (lf 1153009475872096282) (lf 17248821457) (lf 17248821457)) (lf 9445854497302812360920)) (node (node (lf 3959808043) (lf 123156980039726) (lf 3959808043) (lf 3959808043)) (node (lf 6107521091) (lf 846753701934104588) (lf 6107521091) (lf 6107521091)) (node (lf 128108608659625) (lf 1044923081460252704) (lf 128108608659625) (lf 128108608659625)) (lf 3383707))) (node (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 97318524526737) (lf 1022408384273760268) (lf 97318524526737) (lf 97318524526737)) (node (lf 132506252353737) (lf 936833390257324052) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911023) (lf 1153029269363392572) (lf 16040911023) (lf 16040911023))) (node (node (lf 117657945956498) (lf 3375485) (lf 117657945956498) (lf 117657945956498)) (node (lf 1531963) (lf 828750299010629664) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 747680007689912342) (lf 15101272217) (lf 15101272217)) (lf 16980582645)) (node (node (lf 10773348927599102173218) (lf 123159664394326) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1459221259681833026) (lf 1022431477910601798) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1876069) (lf 1153035864151556122) (lf 1876069) (lf 1876069)) (lf 68727329235005)) (node (node (lf 33538124898317) (lf 136351522422836) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132727140365) (lf 6493929531958414721038) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052579047833768) (lf 1153024869706203172) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3195157))) (node (node (node (lf 113811198713999) (lf 3440987) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959840787) (lf 1022408384407977998) (lf 3959840787) (lf 3959840787)) (node (lf 14698602707) (lf 828759092217905172) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856721) (lf 972881979291402302) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563877015) (lf 126455380754476) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 846766896543399972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020317460381850) (lf 7010609507207108591638) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 8523800663)) (node (node (lf 127005338443943) (lf 139653010145376) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504854519879) (lf 140754334580840) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 108203214782563847118798886) (lf 792721501521838112) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1720444884832141374)) (node (node (lf 130304007577741) (lf 125358016593996) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 6493974567954688507918) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941675) (lf 855775194840023078) (lf 1941675) (lf 1941675)) (lf 3162407)))) (node (node (node (node (lf 598033) (lf 3391803) (lf 598033) (lf 598033)) (node (lf 97318524510375) (lf 136354743648356) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781587041621250719886) (lf 7674674275065304383502) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315497005) (lf 7969930285327948841008) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456911) (lf 3178857) (lf 11879456911) (lf 11879456911)) (node (lf 846777897163571364) (lf 15234465812) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16577667287) (lf 6493947550754970746902) (lf 16577667287) (lf 16577667287)) (lf 974931)) (node (node (lf 1812127759) (lf 138550948364346) (lf 1812127759) (lf 1812127759)) (node (lf 1564735) (lf 1022435874480783408) (lf 1564735) (lf 1564735)) (node (lf 139653010866382) (lf 1044917583902113814) (lf 139653010866382) (lf 139653010866382)) (lf 136905775456441)) (node (node (lf 12416524455) (lf 113261241024556) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 7231844329804901122060) (lf 14564270279) (lf 14564270279)) (node (lf 66527500754985) (lf 8560145022098342395936) (lf 66527500754985) (lf 66527500754985)) (lf 141303956250849))) (node (node (node (lf 5033271307) (lf 3211591) (lf 5033271307) (lf 5033271307)) (node (lf 8781442908838841073806) (lf 9150611994532729618510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595533) (lf 1153049057485979662) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735143) (lf 855785090444673080) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 3391859) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 1022408385213284378) (lf 8120639529) (lf 8120639529)) (node (lf 12691900407449987498008) (lf 7969714098252183502870) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 2056371)) (node (node (lf 123156108083344) (lf 125358016593996) (lf 123156108083344) (lf 123156108083344)) (node (lf 17047216302) (lf 882808887701962812) (lf 17047216302) (lf 17047216302)) (node (lf 123709622460577) (lf 1153018271965249562) (lf 123709622460577) (lf 123709622460577)) (lf 9445854497302006923448)) (node (node (lf 11611234467) (lf 139649654702126) (lf 11611234467) (lf 11611234467)) (node (lf 14698520779) (lf 140746884349964) (lf 14698520779) (lf 14698520779)) (node (lf 136904835915945) (lf 6789194542823244169252) (lf 136904835915945) (lf 136904835915945)) (lf 3260681))) (node (node (node (lf 1207006484530069517) (lf 3342673) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 132503030833321) (lf 1022425976460066828) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855378520966094717072) (lf 846764694902669332) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 936852082760745020) (lf 1974385) (lf 1974385))) (node (node (lf 1677910037) (lf 3473789) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 1022421579755667488) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930329) (lf 7231916392896497319958) (lf 136904298930329) (lf 136904298930329)) (lf 16980549861)) (node (node (lf 125906229436579) (lf 136353804124246) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 140752723689542) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076771388835266596) (lf 6789140497428692369440) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 14020088513050138345532)) (node (node (lf 33538124849165) (lf 8486529193584326639668) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 7231799294908138962958) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 892971) (lf 6789194543922755797030) (lf 892971) (lf 892971)) (lf 3326229))) (node (node (node (lf 927837190414786698) (lf 3277149) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12550824099) (lf 1022431474152505358) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1044931877552914452) (lf 14698569875) (lf 14698569875)) (node (lf 132507057660081) (lf 8560181070686570725444) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 139649520484396) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1022431475628900388) (lf 1548349) (lf 1548349)) (node (lf 68725987057741) (lf 7674701301061115166742) (lf 68725987057741) (lf 68725987057741)) (lf 17114800375)) (node (node (lf 126455112851618) (lf 138553766936676) (lf 126455112851618) (lf 126455112851618)) (node (lf 1035941177416278210) (lf 6789041407241773760524) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 131407277777063) (lf 7010591498306157215776) (lf 131407277777063) (lf 131407277777063)) (lf 141304358953151)) (node (node (lf 6936768500368374268044) (lf 117661569302606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920481182758551622) (lf 7231844330904412749838) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958059) (lf 1153040263003439142) (lf 1958059) (lf 1958059)) (lf 3457327))))))
set_option maxRecDepth 524288 in
private def p31638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fde4358ff5918e21627f9c1a9015a0ea47f74ff1814200d27f7c0fd006904363a7875102170434007810a9fdb06d418282dc9fd709643288240891f0b747f284f0890f121c358848e9fd30a0413f8f6c9ef71d3432d8f7a9fcf1d1c13981011d7613ac7f2c827106221f27f1c74d0e0a194c3c54fbf8e920c947c84fa78dfa3efa79cc74f1e713d563a58f3891573e9c3c54861919e21822f6c5ed0cc63d5445548ad8c7610942f688ad07fd3f8644588549fbf03f47eec1a91fb702b401a4fd99062209a7ebc1151aad226e45d889a9e771d241928f3a9fab1d24139832305b12396472881d0eeb1d143ba86a105b13f4e1e783b108b6100408e8e709fa33b4446b4fcf88d213a27e6c749020213b27e5c03304d53f267af860a9f8f236c4424f678ea20cd432d860b09ea0f2c1e48f6705f93f1646b884d91ce213279fc5491e7d3f0e37a863f0ee53f0604f807c9ecf09fc7b34fbf819e0ada7cdc36f0ae922264448f9a9f7b1acc13f84851f770d6c00d4fb983520b527dbc3bb07dd3ed61d380349d331d4423f82fb1d3209fc7d9c2811edd3ec631187a89f5f1efc013447f8ea218240e581cd08fd205e46388169f5b069c2eb48ad915a236c4274fab90de206e440881a9f53189434448738c7221ca7d3c6bb05e93e9631c8772915f22bc2f64fa38c4e3e1e1e28f868f631ec446c4f518e8e0ecc30d8f508f6f1edc46b875a9f43071c3054f9f86c60fba439c747111221cc7cd4f859f0a2182439c8730ee61edc34a88d70eb13e7647388729f371d1c27684eb0bc63d823bcc7450ef13e663a881cd020a0bea7cbc02d006204da7cac6450ef13b163a88ec49d973b2c4264f938c9e3c327c8c6f90eed22263a188e511d21edc3d888d710ea3e423d9c7b311113e4627684eb0bba1a643ac4f8f8172036a7c6c6391dad3e2e370848884cf11cc23a801a84cb099c015826499a7033c196817319a53e2632387450df20cbc3ba4f878c9e182a7c2c8cf11d50f0e1e383c300353e0e3a2875910023e063a286f50c7e1dd22bcc5490af13dfe2a8865506f61c242c84f7d87763d4a7bdc3350f153de60d0819b0ad93dde2a8855502f93dd63db88ab0bd921ee3d9887a9d7f186c27e87451eea1d6446b87b710e6239475f4f75876a19143a286950d321dcc23084e89ee7236c43a4f6f87963dba7b8c05302063dbe1e4801a9edb0f041de801a88c3118443a4f6b802e04227b4c6c7069f014c1a780c100353d9e140801a9ecb08941344f639e8623aa7b0c69f0ee53d7e2a9855500353d7637b8772909722ec4254f5b8cca3d6646c88db11693d5e74f88b29eab239c4594f538c663c327a8c8e90f6221d447287b711ae13f43ac869909d13d3e31c8f4d8e8a1dd27a5c54f0dbe18a42b64f498296060a7a3c1c704813d162a7862d1e19200679a88e48f6b1ed44004f43919e22627a0c1b704310b3e16785ec9e7f0dbc2bc4f338ef63ccc10c4f3d8bda21e445d88ae9e7709cc16c420f8bbe17ac333820f08011dce3a287729e731b843b34f3790e63cd647388d68fff22ec3ff4f338ffe22ec47640d581060204007802901a93cc60bd865702fd3cbe0bd865710791efe45887be8aff0d141bf42298afe08a40be42a98336050c0b5429f853e1acc1544f2d815204fa795c19d044a05ea794c1f300c93c9e3eb88d50fcd3c9613c82f49e4714ec29c868e9e43126c24f86c69e3f3c7c6b781991af13c7e0ca81971b15161e2a885870c153c760a181689e371ba41514f1986960eec1be4f178a9e154c1b24da5833a066c1004da39b4636941c78db09e2b18ac31285d29e272b8c1c48ae4882f105c788c34b06f9368e1cb83931b453a5e74b8f0f07060e04205834507dd3c3e1cd839d07dd3a5e20b8e969e1b1d440e0860a9e171954784c3bb0c153be60de8ef89e0f067c01a4f05820e04241798f0389ea182a780c1bd0c663bfe1df860a9dfb03e409a4efb873a102c2314ef98cae08fa77bc3a100693bd66dd86611b653bce0f9826a9de31e146b44eef818211c40844eed8ea20cea775c5510e9a1c143634ee983f20192773c2d305961b741534ee580ca019c31982009dc7028c09a4ee187561cc434085d68fe323543f8483d833620f276fc0f9027920f60a1817e903f234c41e444d889a00d23f0c2e10256207c46d87e09dbb1d0c40e88250f6e1ecc46b887b09d613b434c85dd0ec13b6e05280669db31d2c31486df0ed13b5e3a286f906621dea76ac3ab00693b4e46088cf10413b46473881c9d9f1d1413986f905c23ac43ba4ecd9d7214b2765c8e7110511863d888e888b7116c01684609d57151c36a86191d553b2613c82a69d8f153c2b54ec585ee0be435985f70edd3b0e2388ec18e9e0efc27b4ebf8e8a19141da87730d3e13a275ec3a50e6d3aee08082e09d733a7c4414127819e049a75bc1651d6b153c1b1856e9d671b4c30e83070eb53ac64748eaf91b6207a756c27105b13aae0a8855e9d530e9c2eb4ea78e8a21cc43a87b70f62235c47487590bb61dca752c101036e13ac35382e0859f236c45642cd859e00bc1664ea38d96186c3ad4ea18e8e040416e4e9f91ce239274ec6e10edd3a6e3d988ee9d3313dc36282fa88ff13dc23e813b88fe006a09cc139005204ea74bc34b07093a561d8836f07fd1746014802f04d5173e2e780330ba1) (ReplayFast.packedGroup 6 0x3a562a790429a5b101c81f48e788ae4032472c3231fcd15ae2a7856a91b71bec7cd48ab8e9a22aa46ac7491d75234e1928ece919f190474a48cd8e9e34b2463c7511fe923163a48eac8d6b152435a48c38e8a239245dc7491fd922e63a38fce916303d416548af8e8a3e42452c0451ddd228e0528ef285bb1d2416e455b8a8e156a2bac5490ae91dde3a287768aef15242bb484991b62122447c8db111d22564738894801b22c40064837916220da3f9c8b10fe51f2e45887ca911722c445248099162202242dc8b110b5210e45888429083231c45147f9918e1fe23ecc8c70fb120c64638840902720c440947e590621f92432c88b10c91f8e44587e2915322ec45748a7917622e2448c8cf11992036467880c9077233c448482f905e20ea440c82f115121c6417887090bf20bc42f4847905e211a41ac881114d20b6440882c9017220440547f591021fd23fbc8d510691eb646987ac8f87234c3fb46a9918a1aa23e0c8c30d51009e3e180268f771f0401347b98f76009a3d7c7b9004d00363d7800c904f209c41888f11e9921d6195810105b61a9c3a282dd0bd61a842f28f4d11d2236c43a84f09f2b1d147ca42d98e920b62170c74905c10b6e3a482da85bf1d2416f47598e861d623b0c7430ec11d7e3a1875e9d471d0c75144ed8e8e13b2278c74709e113a63a384e889d71d1c27544ef8e8e13ba2aec5470ab9157e2a3855ea0571d348154aef8e9a2bba543c551150d40d631290349fd706f47f54229833a08a2797c19b1e5d3ca60528f289d3b1d2c74e4f798a9e3de282fc6451eb93c963a88f249e3b066c78e4ee1835a3b823c5c74d0f150bf63a882fc89ef1d3c27b476b8e961daa0a6c55502990d462a983508b2315442c8456d8a9e15b22c7c5510b1d16362a8858c8b1715442c545898aa2162217ac75105e90bde3a882f685f31d4417c42fb8ea20bea759c7431d6515be2a7856e8edf1d2c3b7476d8e961db23b4c74b0ed11d9e3a58766933718844cd4ea1860a040476e8ea0975307740ec8ba88f5b1eb4006505d819e282a82dc07b009a4166027860aa0af141c0854d3b9a7635b408a8c10a0ab30fc08a8d5aa0a712cc68e4a27944e26f412489aaa0a30e042a9834d0d8d413e36380c310a911e630181cd03961b1c23c847b00353a6e6cb8e610a56399242ac6030c0201547af477b8e8a1914200877b1d362152826c0a108124122202c1bd0142029c11f883d04050d2e202834b06fd412e35786b70e6d4126027807ca08f1b642a7856d0e72069481c50458db2170439b41e18c3205440f050438aaa180c0b58202a0830ec421184009ff71b6c7fd4ebd9866084c6fc456b8db23af42b5503f88a2140c1e6503d8e061b6c265873a90d711bc24547418db621aa39fc73f0d561d0226ec4dd0a893fe607d813e89bb13747fc503b81ee03d439d50398e6e1ce407e82ca9a5b1b6c65dc4710d8d2ffe5ff8cbb023e34b281bcd331982047c60150358c9e10fc34750338db6136439b50318c9e112c347502f8c9e172c22286888f6f1d0c3db4fc79d3e223246ccfc711b1214e3a18852a05b1b4430b875b8e861d6a813c551204d40ae37f8aee9b8b1bfc7bd4dbd9b8a33241578dbca053375c64a828d1c691d763a1875c9d5b06dc75650278b721c04543502583ca182a10cd02102e2091c10c50238c9e111c34750218b723cd6325868a91cb11a427548538eb63cd4472481d9176214a3dbc7b710390a0e14186c6a0331d240db832105b11ff644888cf0ff9400e2ff868e9183233c23388c09da73b4c3544fff830e2c4a7fed019004d3fd6111822b05f92dbe013901900bd2dae32784470d112bbe326878a950f192c2c5499b8a9e266a44cc899119e21424cdc6d90b8215aa449c8bb112521ae26a848a8f7b1d343a8822b06791ad631f85748bf7231c3de8026898710e47fa80268673130c35686b520063ffc2e685fb13361a3c5b0865f15de21ac19c901094d71b4430b8547054a0a8c0a782ff0aba1d6c4e4c891119e237219cc09f04ba2a1c3a68751023a0ce2435cb6b0d5a1ad45b08aef012e1c345b7839501de14ac21c885909bf231c43584c489871ab435a90031ffe17342fd899b0d1e2d842dc865f0e1a0fec5b58aef012e137c39d8b6f01de14ac7fe8b6b16de0e541fd86bd0d6a1244261886b118e216421d8a6b139212b404f8b5581ea00d2535c3cf06fe15fc0098b5507aa3b6c53544df89be134401a809f093a272226fc3fb0e9e1d341c189c9013e00d426f8516a02708940be4b61a00a2d8439d4ffd8e9e1d342904ff989be00d25b0c0f91ff922fe46d88bf0d5127265b58b6107fa2a1a4cdcfff2006404c7fc49999392266c181899893930c1418389c8a03f009c3de88c7100e094280ec8690faf23543eb501b8722131280cc7c70f75405e43588c7202b1fa40995013a0261164225874f0e9a1472809c5cd2023136c01a500f81ee034a806c4df2017116401a480f919e203a776c74d1dd9402636a9007919e230646086a896a7231c43547d191a61f4219cc33916a5215e42b87c791aa1f1a802c0fb1ff93ffe80186b50bf61ab434586890e723ffc7ee50038d6a17ec35685cb0d120ea439b5001815600d27ffc6b50d5a1cdc07e87389ffb02a401a4ffb89b61cea3dfc0270f7e21b27fcc6bd0d5a12227facff50f79)) (q (ReplayFast.packedGroup 6 0x47f61d08382a3f71aac35c8488a21f03ec88791f2a3f317bc2fe83f4a3ef18cc8a551f5905e1f7a8f9c0fb09c147c6019802b08c547be05c900e826f02a409b8268a3db028c7fc4f5b8c223d6a8f5c38d0bf547a60198268a3cf18c4371876ea3cb0f8c1f5860aa3c706440718faea3c3138436d87010d8d477e24084830d8d47762b08364a3b71f0c0ba51d9817e1b1a8ebc0b3018d47560a3816aa3a7066c0bd51d18ace17628e7c023003e00940a987f50fba1f34062800100b1001e011801f0006001c8e742d18e6a0b428e7c059239b45e406351cb816a031a8e4c40b09520df28e3c04500cd47160288108a3871f0c3f751c18fea1f728dfc03900e946f6021809b00f91dd63a4869d1152208c47687748d3b1a7435291bb9e9a46e675882d8a36f068c0b54f5b9eb61d628dac4fd127946ce0548ede93df27644d5c9ab060227ba8d8c8910e2546be374826709151a8635082d8a35b022c0448d72886f025c0468bf6886710cc00f8436a3571d3c28d45b18f7620d42d851a9806200cc16951a5805646928d3c0f505a535de6bb8e270a5638827c0c6f51f023d8c35a51a580520b4a7b3c39b1ecd468e44888eaa34305040a9519f83de05a28cec915060223d28cdc6d11f05466637c913e9d731de475c852e93f727ec8cbc4231401465613c90eb85f643ac17b46dd8ea209e436e82fb0c061b1a8c9c1c105f146461c48ff4a31f03cc06c518d813a02028c5c6550c1546260228108a30f012c0845185813601b28c1c6471e992ff608f8bfca303064c7d7517f866a071c7bd86bb05f945f6365875ca2f70bdc17c86bb0bfe1e2a8bcc7cb0fb545de0148268a2eb071c17e51719f5e45c28b9c0ff05f53da619a8f68a2e321b4260516f8dae1cda8b6c631061e1da28b5c61b0ebd45a605c80d6856b09bc15a5167819e0ad28b2c3370f15458e3188768a2c31bb489f515f8dd21b1a756c6471d590dee32a870906f616228aec3ad0bb1456e0a886d50ab9456619888aea2af09bc803515586661dda462c3031189454e3718768a2a30c9c0db887d1fb223528a7c1bd040945360de8240a29706f4305514982020b7a8a3c6ff09aa1cda8a2c2eb0d8d44c613983232261450e1d98fcca2830f0c3054817900e205c16250938dce424a89fc75910021dda89ec47905f544ee38486c6a2731b9c763512d8da6187489651378c3a1d6289ac7010b2144ce3228ed6a26321f443d8fd911de23542f28ed6a25f05942b64ea186463a82896c3070ec144ae13c82f69f2319247c85129839a0be2893c32304e6040417085eb1f993ade3728eb6a24b224438a421b80e6192410d51238226045c680512181b63e3c05d82f6a23f177c3ac504180e61924820511d8d9641fa88dc6090409446613982daa22f3b7416d511581ee0362889c3bb0a3144460cf8180826f00bc09b4fc98d561acc3c585ff05e93da632d81c711551e0e082810305e63f223bfc7830efe3da4786510f805a04f2886c489090e442e3728364a21311bc244510781f20b4a882c35b0909440e0148464a20309e415150ff85ce042a87ec1fb0c1543be07980d29f2b19147ca842321de410287dc7d70f7143e60b290f78c5a15ba87ac65d0c1543ce173833aa1e3070417a50ef823a14ba876c2790d8d43ae0e3833ea1d321ec4778776a1cf23a43d88758a1cb185c3688758a1c7013404150e183823c9286fc1cb21bb073413350db808e01927c2c15b04013a9e75384e90bba178c3ac88010ee5125e7c28496a1b31ec474f87590bb61dca86bce9f09d2178c3b950818766040484050d58b261cda869c59306ce1622868c4710909433e400875aa19b195c2c450cb828e059a864c34506f9431e23890c586c61232834c4ff20fe108c83488e0a1871d6c7e882daa18301cc61250bf8ca61c141cf83ad0b1142f632987050b2216240d085d8a177044c68350b9834205ea85bc14b02f542d67b984e8a1670d544178026a163416c20f50af91b61c4444a88c88ad7171c2b550ad917e23a2855c2b905411f0643d87c09fcf18a47f350a9809601ea853c7b1119542960d282d2a1470c3419b50a18172427e07a80d2a13b06b42e9489d8ba2225e0d482ca90cb0ed42348897113a3dcc7f0886509e2100c08f8498a137202c3dd5099831a17ea84bc1c705e93cde79b84eca12b012c041509382ca0a82848cd07092639e279bcf370ec1423e2388363090942363728ec69fcf1b7c76344d18e0600bc268873f1fce1cea845c36308de131c3728484a11310f41dd8f9f8c563e7a843c04b1f814216025807ca10702e40835081836a123a45cc4f9076622e2832c4f920c941fe27f907d8c361d6283dc62b0dca0d8c76348cf8846233a83cc6291ea941de36590758c3613f48338f370eb141ce0508080a0e318bc3b3506f815604da836c1150a5d41ae24e84e0a0d31ecc296506788d213f4832c3b309d1418e603811b17c941860d1816ea08706ac2e9503f876a13a2806c0b901a53fd63dd880b04a53fb630d84ff1f053f9e36c85d29fa712cc3884fcf836e0b827dec1ab0bad3e6e04f80809f2306cc4544f67868a0e02799c7ad0f5d3bce1fd8fd29d9f0a047de4a6b8e8629aa75dc1c71ecd123e3a4848e915b0ec4456420f8c92083a756c7451e651f863a487e09d4b0c9c7524ea1836a3a82202c2570809) (ReplayFast.packedGroup 6 0x243a570c3e90919243e2a78551256e243c2cb890c86db15441b692df0b3624ba1b6ca5315b2066457483a90a9e154c0e8868715aa02441b6836515c20e4c1ec82c116dd0db65298199075215442a983cf087e0dfc5468ae301d20e345b7436b8d5e18c43b389d5256a0ea485b870d0622153c2a885550aa64b8478b83e906d613841c08927005e03f40b58e950d0e4b3c5508b03259a29945ae8b390322487c1b6890e86d70c4495a89d525c20ea478b83e90d5e18c43b392d5216e153c2a8855303a24abc32f8687087e3a541bf8185125a24bc4928597025e04c45918b5d06d63fd2970c6af0d821232957c70d08c62db628a87a893f318c418889d525aa27da4eac3110c62275495789f79ff24ad24ead0b70e1a18c45b689d513ee1c342a8854f0b9e4b3c5ba49f78bf2153c2a886890d1e097c1d685d493ab2db485b870d0622153c2a8863103a227544fb89f925c224ba967d2cf25bd4b862cb892ca5bf153c2a889830b2e25ea967c54f0aa246462cd85a1143927e65b8852916cd27de2a785510b9e1a0c1d685d50cbe00bc0c281ad034213844fb8b370a522cd24fbc0ed13ee2c3c25082af156127de04b852916424b4c8c88b5a93ab1c342a7855103a22b9496792d31e2627542e786830baa197c56a802f030a06b404c84e115b2128455380e31fe927569678ae50e1a17e43008aeb059a27dc78b83f503f207cc95b868d15aa19844ea49f795ca2ba4300854f0aa20fbc57083d313ee165c4fc52cf95ca2ba4300854f0aaa00cc1d683a502d62bac1f78ae115a215641e989f696db2db457492cf15cd2db696f852b0a522db296fcb650a4e2d8a96ec54f0aaa069c0b552db834e080a96cc41323794b5e23484eaa5ab00ac05380ad1d294b4e2a88553093a0e02968c3a306c942de35786310ece42dc3cc8932a59f149457250b7a16e24ca966cb0315420a3459c498b8a9e15444be898b259316544c250b78d5e18c43b3878d12560c4485b49118a9e1544488890f0b2a2432958c3a3014e0fa423250b7926e4ac42a78551125e24c449685950c1e42dc5b8872f259142de31f92cd15d61cbc5738525216d4b3631f8529216d4b2e3978488a59318e45748b6d0a5642de85b8fc2a56b1b043578488a5634ad435b86af255e4b2409f92b10e794b269578ff8a58f25cc2ca8974a58b05fc11e52c3a136093a95fc0fd006a06a495f52c1855208f295fc1a504054af62e58688a57706940b552b98c621d9a95bcad915a20a3454652b5a55e3b7a959c2590d154ac62a78551006200bc2e952af805602a40518e9489db0ed427652ad87561a14955c0ad08c54aa636f876ea54f18e43768f4ca25f1b9c89752a58f7e12f2951c5ef0bee0902950c62d1d8d4a7e237847501ad4a7641b886ca537067c0bf52998286059a94bc6e120e14a560528064a52709fc0e582f4a523164485c8588a51f15bc0d38ec6a51b18cc1035129820a44a2945c6c50d660d6c246523f8d9a48fa944c0a5015a0fca943c71b0e4e1b1a942c62508aa4a0e05183f4a5030274854527f8cfe19cc3055173a2e613c293ec0a91ff1449689288eaa46b48d4464516d8dae45b293dc64b0b721a2293cc5510e12457a93bc62322a70c348a9515f88de457a349c6f708d21a4a753d0cf0ee51a4e27d8ea68d231a4c2f7869091b7152446d4bfb824a2fea93ac6c509e611fc17e50a78de213ec2598759214e1c42836c429076a18ec30884fb0eb2237c46b88e1103a3e743d9840120da13b2939c6d70f1a41c2857c63b0a92166c857527181ea0362937c89511ad49b62798e98a02b17ec80a526b8c5a0812934c3b107fd499e2d08710a4cb0a242ae4f0b8aa23c2a931c3530ab53ad63728eb48ed31e3c3b448058122093c02c87c7100948f691e8710a4c33d342f282d8a4bf224445b525d8b66192c344525b834e05ba92cc6b908e61cdc92bc3a706c949562da873ca4a70dbc82f88ed103a0ffa928c4fb207e21ec470875ea49f144c22d524d8c72184c216866293370d8c4cd524b8c721bb42d090b71e994376362881b21ba0bea924c43d1f6d3ade3198eb6a48f0efc1e48364824f0cc409350ab91da23ac44988910aba1c4c0a790aaa48b1aec1505237a46e23b2921c1650c5a0802447c88f116946c68d888eaa48316842ae923d0e2548fe2d0855aa47b223c465523b81f641ba2e3c62b07de0fdc76380a70b92171c01a5239841208140ad81c3003548de4538664a46b3a7c3b952338da60c0c3ad52319eae1dca897c62d225d42de7ab86628b7f16fc85b85908e3b1ca438e86c6a45f0a340a9518b87020df478c918aa45b035c05ec0bd01761b1a915c0430136019403391bd00f648a61dd865d23ed489e04e8134a26b02cc06443f98ba644d42ec43f187f217d41f8481b84fe072c17d47dd90361f7241cc7f5107148962b98174a44718b42b65221812e216421a83fb2379487e04780e721f743ec06547fb8ae605d41bb88470ff5487604987aea43715841f38364a433023c90bc0b3242b1ee43eb80c6a42717dc30483f48cd70eac23286770cd6182a908c0250042007480bd017097947761d3862523b9483e31085d4a3b7476c3f7520d86aa1f3e41787cea417175c904c02f09c1481e0568464a40b00a42705203814e118a900d1e508c945de0179176a3ff09a40d481ab0e7d))) (q (q (ReplayFast.packedGroup 6 0xe9c988535383424d4a8d0c187234148fe307923e91b7190446d525d8c4249728dfc087237d467e0d1919ea35b02348d64437813210da847c6e5211d1ad637a86b4a027067480948a38352228a9e7c09b279d4e763cd939ca40b1e74902530780864c1a977c09f25dd464604d9190a1f31b9c87c50c98c5e3a722f9c39b21910d2e1ce834a867317cc19c4f2f82863cba2bfc39b0afd209e19288271e754f8e0da832505b14f863829290a7bf47640298110a1cf439c3bc53b184fa4ec29eec259229d46ee2ed85df23753fbe0d48feea7b7195c2c653d986ca004c03453d7834607bc135529d8356176225fc0e50686124c1ab929d098112ee25d8023097d4f56053806c90730e4c2ac806700ca0f3c0e88359107205529e9c62f0edd4f461ce840b07054d5e1d393568f9f024c1ea83590f9e017a9e7c043237a197403d513982ce44e40b44155831a15640a08154a0b31b642b64237839208dc82c53cd8b0a0dfa9e5c0a1082642129e4c65d083d4f1e2b3816aa78b02d407580c6a78703c42fd53c18c4e1a329dfc0f10e1e13129dec0a52715473e04f90a8800f001c8e753bb851a032a43fc7cb10fd4ee685e85cea76f17bc2ff8200a76b20243f54ed583563b529bfc05300a2182a2bec6e526fd10362be840d06fd4ece3428fbca6df029c9b753b184f6006a9d7c01902d1474e0a191d2a75b104c050845ca757193c1dd93a98c4a182a9d3c10300354d5630d83b309fa0f6a800c0f320010d569aa8354a74b1c1c57750ed8ea243b29d1c2232743027c82d539f87620f6a9cec6d720e14e6e35886b90e7548163118f54848700b4902423b848617fc11d52a98c524aa29cccf250dc64e5e2fb876ea72b23c43bc511991d23abc88c47e580e62f32093c1270fca23c476b538f82ba0532094d38f02514e4e04e9084a53f4a7c8b484f6a7234564093938f8fc623ba23ec013002e11f408384f6a71b028c9c5c04500c94e263089232a70f1b2c753538580c2070c02a5383836e234a8ebc0df23ad4e0625480d6a6ff18842b647fb80fa01ec1fd820b0ff519561be86550701476606091d8a6fb0f5c9bcc03926f14dee2e78eb58c563ad29bcc08700b54dde017802b02694dd68f28066a6e70e7c01a51c9873a47229b8c41b2379211e4238026a6df0fa4033536d846a42a29b5c413014201f29b4c7250e3202f28f0c39f01f612741c0853523c148361ea920d268d19de1d5862d0cee17629b3c40f00f94d96133848884131c3416641ff83fe17dc1045363816248528d7c00f002a46ba9b0c0fb26094d7e13e8f1aa6bb1b6c244535b84ce4d663748488a6af159c2ea5355a53a12f2168c0fd05a14d4e2c2817ea6a303f4169534f87420e029a6c0a300cd4d2e24880d8a693028c032534781260f5402d534587ae016a9a1c03b00b54d060d68034a67f11c427b533d81f64cee04e813ca6731704310868aa66f03f4783502b8f2640aa99ac39f06f94cce3f38132a6630f4c1aa532f8086026c03353298f8e1fdc994532d835a0b52995c3a90a7e1382994c3d906aa001402d429d808a3b9214bc29d052e1b1a3eec7dd01954c9e004800107b2483402d5325805200ac14a82caa64702f48075321868e0d9298fc34321654c762e881bd22ed4c6e14b816aa63306b42ea5317868a3d9c1be86558caa162a98ac0e72395043e0608471021d4c4e02380490c153eae2628fab05894c462b38364a533066c94c530f81d60e5490a530d83ea0992985c6e10ed54c2607b9168a60f026c0325305814600d2204c409082a182a981c3a90a7a119241fc7f7107d479e18891e68447088c117860aa60302d414680c4a5ff00bc01885850bad47461d391d0a5fb02d480ec0eb018e407425e52fb8832412203fc383070a00b4009807ea5f3106c1be52f7830e05040ab52f5835a06942b652f388364212978c46f09961b6c24552ef809a088c03f52ed8736106c8644ed5815a3b52975c22702fa004403f52e987223eba76dc2011db6081a973c08f00bd4b960258f5ea58f24b47ffc595125d2cbe963897095eb0cc419189f095332a6457a8b2f051e2a52581c08914fd28763308ae493b715cc4ed49e3851603a406249e18b3628724efc54f0aa2277c4f1859b13c12bc65788fff16054b8e3ed80c6a5bf026c96ac04300f54b4e3188e9ca59f20641624af98a9e15548db49e98132022c53f49e793d2279a54ccaf915320a245474af985160a3457c52af814604fa1b5c63106d61abc3b74af183260634578524b8fb6032290fc1a905a54646021807ea16f0a9c1664b13a16e2c8c0c48b12a16f065c0c68b0694870e7c969436b8c620dac7aa498b805600a416a436b93160dac1888a429feb00c401982d495d3183c9254a438f360b324fcc5951449262e1b5863113f2290c1b58b3b0a9e15443cd85cf1672262c8c892de94870dac3188a4315d24b3c357879d0ecd2ba61b586311eaa1e6c49949e98b2a27a2560d2cf1315290e5218b7506d60c443cd8abd920e0af44994a4386d6153c2a88a430f361e742e74a438c623d524fcc79d1ea927562a785552575243e4878a430b42291a487c5970b3629121b5c36b12550db65608abd051a2a2a1b5d0b70e1a153c2a886af0c6227541b585cf0d021d9a1b5c9d5256a27e485b870d06221abc318876706d62bac166836d03f2) (ReplayFast.packedGroup 6 0x541e0e08262aa0b1e143d2500ba376402a79dc8d70bca3b4479d550389ea1e0a8a5c65d229544ee2a8913aaa03192c38485b30b1153fe13982e0a9fb02ec06d54e78c96539aa7dc01127c153e62fe823ea8eb1684a3a546d8ca61c14a3654f78b4207621bcc3790b2153d630887589e7b15243218f3c9c0339ec69082b11c0153ce140810305ed44ee23b913aa9db0c9413984f701fe53b43bb54f1802a041a869c3b10cc6434c1ff541d817a036a431d41d10c553be8de93cb07e9539e31094e6a48706f4921523d8b4248f491f5153861a3c942fb9152a9db3ac417054eb83420602769c1730aed179e2f585e71da6235243bc32304e6040443b515b8dda3e92230c4611eb91ff631c8f5c83c3183c124915b0ffa07829a6c045269953a69bf8106a9cf16cc3455485876a5212a72c78b0cb21462a71c5ff040953863108ec6a9bf189c10154dd86ba0d42a6dc6450ee518fe31382048af318fc2bc54d9864e01cc61754d78c1e22a2975c19d25d548ce1939232a9ab027403e54d39cca39ac3878e34809301aca0d804909ed534638386c6a99f188c3c78766a99b0a6436354cb9ae2337408c8c12a993238483e4fb18ed63ec43b754c78c9e10fc34646a98e8a1aa2874d0e91185527e21f949f28cd531631c8611201549863a786511e0117a641085e88d53178435490071fb217a647592608bc317a42f054c38ca23e829fcc65127f153063a6865b1f4147a601691e8a97f1d3432d8f009a3b36d461d81191a3952f63719070a937526c17e54bb85da182aa33c625087e519aa5ccc311a0604646ce54b7887e0eec1f94e1f8a52387aa31d37f28c552d61bc9290a9670cd484b54b18ca616228a5c63106d6452aa57c8a7110d52b6314856ea95706f48a69429237a050c10154a988a2529e31294a5877e0fd2a51c84b07b55286328833ea93f4c1c20f549d8fb22162a4dc1c1063952669d886c6a92f1654a06549585fa0be413c831ca92718ac1f954918db21cf2a47c3970bf5459e37e9166a91b164c1a98ec6a9171c042c454898d661aec39e5487876222a2a42c6491151215e30482028ddf140c4ae46e78dce43b231bc27922e9178e42b84348aef18dc2cd86ef0aed10be217808f0cce178c1ef54838c761992141c01700320a0aa40c425273d51fe23b86c6a8fb00641ae941ea8f718eca3b54798c1e16843315477884a198aa3ad23f111f223c33154738b2644baa38c6530e0a162a43bc74910ee21f48038fd90bd20b82910c5fb2441081e2fa8609040d51be0e28179029951b60b8858aa8d7004c00b8106a8d310f4a33c3bb07e9519600b8110a8c747640884eff8c4a3bfa8abc6f322ad2a1e3848a86a8c300bc014826280d30294034545f8352098aa2ec3470799516e0e0827906160bea870c30b21c151660898ce8a8af3bf40159106a8ab0cd4a29c1c705f151461f283ed0c1545d619a91749a2b0dbc68a544fa2ee50ca920c60f2481513676d8045040d512e052806ca89317bc2fe83eea72f4e5c17d54478e02162aa22cc291b2a046467c4f6b80263daaa21c02d006204d2a20c593029e15b21bcc379003550fe0cf817ca87b029c9c5543b9e3a08f4122943983465082a1bc895116550d611e823b0cba4212858c5ff0c0618248585433815204d2a18c04900c950be029804507e950b6056826aa8571b1417584f6a85308f47e08244a84f004c03e542584fe4fc417e48658c820dbc4328578a8470914a10c09f04d5507e2b7928f02cd507644d8578a16b3d7423490b511d1506e022806a9eeb3dd445954198c4e1a3aa0bc7ff1021491635592449f0b06fc7c241d99126229c2ae81d90cc950562c982b90e25504e0e38f24a82349c4151540f877e18943c1540d8c2e1b442ae540b8c660fdaa04c3bf1ea5501e85b82a0889b114c22654058c1e168444988a7247e0f4c3314fd58eb63f447ea54038c4e50060e08200a7ff4fc440d53fd8b4246c495353fb835a176291bc6390c1e4a9c2d092368433086481353f9837a189c305448f82021de43bb85e50bc61a7c24753f787420df29fac75b100245629f9ceb310023e22946c6d50b424f7a7c9c627078a3e4a094c64700e604a47a651b78c664a348db8204a7e3004400a81089e6f0ecc27e8f36a7df00440df8edaa19f468c953500ba19e3d3222bc457201548ce9198fd111894f7e15e86f30e254e1e07390149f5703c47d55201814e48022e3c6d90b8d44f63a8913c8f071d443c14ecf8d8a3b3a302c60527bd439e30890e686ab0e441aa51e19486478298fc387263d496624092588b7f1aec2df50af8df642ba23cc75108f122b630988ac9d4b1d2475248278df2209a25fc38b097d1f3e1c787cea6531bb49c35253811e4ca290cc0e12431482e32292528d3b0eb490545e18bc21a72863c6e5218d134601884d09d2b17c474a53e384e64f8a9f0c65327c14fb631c8778a77f0e649df53bb81d24eea980c0e926014c5e1cd9316a7d714ec09c447d879211f2975c09f25d54fa607380c6a44b0634912522f832248ba180c301120d46d627d91b4a7cf0c1c47a51478f2a451a9ebc0a527ad4d5e0d39356a7cb104c83953cd87424f329e3c1a7278d486e1d5921a881b0e8420653b387564eca9ccc30d27314cae07d932aa70b0f049c2531b834a4c6a8e8c1a723a10b460d682d0a623)) (q (ReplayFast.packedGroup 6 0xca432388528d473e74351903eab7b0b3472055bb89fa41f2adcc6d320e93d3637b8f4c8c831bec32054998dd21d3c30083cb29313f5630e8fd4a9af151ca6b55b791ae1d7a3dbc7b705bd46e62a8854f0ba9214e42995b70d3646e2adbcf4d0d2a214aadac32527d956ce308875aab631a6c16f55af8dd2474c0bd819f054156b60d38168ab5709fc0e582fcab534c4c79455a798922f2e08c8bca9997076c6654c27984e363c08c8cf6ab4b1ba415382a3034a441aad1ccfb023230aa60dcc1b0232339aad0cf7b04c93cfe1af848c8c83190479f559f86be507aacec0450035466e30b919a9ee30c2c7b8547f8e9e51faac2c5912b0a162aacdcc2519ea04646c655998f2e2bba8a4c10122921a9c2754fd188d2040427848bb860a22ec7e8902c9ee33dc4a2d55978f0a36e27e9c6f11fa551de31d9476ab2b0e841bf53dd8c4e4f727b8cf7121c1564e30483eea19f1bb48679266a8ef1684a3b50d79f3a435aa02d405216956461e09294ab1f18cc1f751a38dda456c8d192669bdf1bdc4af47799c1e30a41098dee8d4306cc16742dd86560b722f2c7790eee17943505485836e5212ac6c8ed1f11562e31393b70d1d218e43184989fab06d41828fd4ab13165446d47e1819e1f82a84d5092961402e37c900a9d4b3e747688ea4ab0f194477f55858742069c2ec4f7185e61e0ca26815b1ee119e633c860aa4df1894a6145778c2215dc9378758a3631bb48d8915aab073d5c7a655818db61ceaabfc6d90c9a1bfc2b5557d823a30f2abdc39f070155e60258106a6731c0c39e506d8da641b22b5c6210b824ce4822856b0d123f7c39c557789961462abad17923ad55ce0ee8bbeaae3012c088556f88a20fc29a0c3ab268155b621486110a5a23643ac556b8dda1dcaab4c4fb21c9559e0ce8149043e05ea201c81d080555960f993bcaac7036406987030179558636b8766aabf0e9404f8feeaabb0a0417e555b833a0912aacc3bb087e0fbaaabc30d1d395556035941b039a0bea3e0c747117211a43e055538ce24c4a969c30f25a5554619f8f249f5310fc3278fa8a1eb071c87a54c990f65322aa7c4c710d55536234903eaa97080449b554986c6121aa9ec6252a79551e243847306c9123e195848e8bd3061c2f454c38ea2530a780c74f1e0151f6315947ca84b072ca124eff8e9e3bfa89dc74f22751b9e2a786e68af31bd42bc54b78c4a52da8a3c6db228d4c6e0a3931a8eff1d443bf50ab8d9a42aa3fdc18d0ff5551601585d8aa870ecc27c83deaa8316cc83d553f81ce4852a55c259295552c638294b0aa7b1144347553b819e341a8edc03123b554ae0a48182aa5301cc61d54ed8606241aa3cc65f0f5510be04a842ea81b0c8c17053fd805211729f1c60f24bf1684933925f2031476e014845ea27f221429650198c7610a43314f6f817a034a574c3530b263f9a570c273203127260db82d8918318ec21494788dc717d474e420184023efa273c9c90eb10c4612c93c086034aa4496420184020c0437184e70de60c444608523240a4aa43b785f515c224a44988ae912592b8623894ed036a23d2460c70d04020c04371877106223ec2180c4e711d23abc47a830127c5139e18892d3040324d4a9488f5126a476c18186cb11d62244476889306220c9437982730e92241c3748f6f125a151c30b900708ce23044988201125244fc2738923120209645704201a3b61d2413986f311d60c9418888910606241c7b7892d0dd223b444988c11262189c3658547200e119c30b874f2a5624040de825904020814570814f27fa164ca064f6f8d963adc7b78923227e24a2a0ac1bf02f53dbe238912f282a3dba849c35309093dbe0b290f90c5a3adc1af909327de09f49d88f6f0386513427b5521868a0d92950c6e525414ace3138651256513962729520aa73193c20f55378852199aa9ac42d0c26199aa99c6390cc52b860de86510c6608143749359095e1c442c98ae1278152363a785510cae3c029fed32f0ca21a3411f80a7107a019c2a89312a4d3108c93452638d1a0fbc91bc59324c54506327914087bb198ca4683dc95d30c9495388eb112223b444986f304e61d242a386cd246e4ff4574923f24ce401c04c82c1057e0e4423492a4aa630804102815b00363dbc02284f6aa5f122424684d306c9139e139874922aa4e0c47684e711d554960a193c6a90f186ca4344e7a00e139ca92552d81fe3b0a89fc61b09fa44faa95c1b72a4a0ebca765529860a476a460c8911181549e2fe83f6aa4b1d2432381b71151548e371876a9183151c36688c12a3d4f7e36793deaa431d240da86151151547e91f926706a612bc24252678d9a499a515c429085a28aa8a5c74b229553de36694f6aa3b0e94246551b86a6123243ac4b30a59123e43a8eb1091d0c4618882ff23b624d2a8bc1bd0ca2096411e55158ca208fa8edc6f30d96402a354c59b11b517a60a091db02ad0c46a8a83110bd21b3c48345e985fe0c9413986f30bd2224435484670dc2545c15e87152a3312bc2445517aa2a241c188c31111e9545617f9513a7c63f644788fbeaa2306d4413500b84e60c9479dd1bb0eb63cec805550f837a08fa413c639104d543638486570b15542e0f181f10c154e0e3239382aa130d9c1ff435d8c563db41ae801aa4d70704935435d86ba0fba15ac2bd0569) (q (ReplayFast.packedGroup 6 0x2acb068365098627dca34854308a214fc4a7894d209627e45ae44c38aa215fcb06964c86ef4b841bb86010bf201bc20f92e109861f4cb2792e1074e153c2a885d30aa60d9430092851f691f4e03785f90c0606ac0d08b19161a08fc1098902898701bc2fc86012c52107c5ae84c3014617e42a785f10aa2593c4a7894d0b2a165c4a889532cb61a22261c06f2c522a6c5ae86010bf2107c3e9808d0a9e154c4e08365074a2d6407583970a9e15444a7894d0b2a16647cb85230985270630085f107e91f4e5ab83778c0215442bf8f670a9e154c1cd83650a1217c494189f680eb4b84b2b837700ea594c5b3838d0c020d9c2fc806f083e180c2a887d316a22704b169627161e091410b89c293832d445b3806f0bf2180c2a785f10aa21a3458e8241042a27044e1859513891f4e54e86010bf201bc20f85510aaa1f4c8099627129d1f4e5b3806f0bf217c43468b1d13d2065c3e98a3f16c603ac3e29215156202c484f4a3f81f218042a785f10aa60e941b283f50f8a028c558813d098e49c23e9cb67032e18042a785f10aa62cd4074802710e22da43e98a3f074a03ecb0d8364947f2cd45b386b70a9e15443578b630e7a1c3c52089f9147d1f4e2918541277e2d8a3e2c0df242d1a0e079813c80eb0d9c1d38075010e022c341960d1062296203ac54f0aa60e9c1b283cf06ce01d43e493790fa61a0e1d3806f14c6593c98281ab03422c1c58e8213161d01d62a9854f074e0d941b3806f0f8a1a0c03a8039160e1f4e055853f13ed01d603783670d061f142a78553074e0d941e786b70aa201d43e987c700b62c1c055960d0a7e2c243408edf027a00bc7fd85d496131f642a783a70aa2174c84e81a714b629549dd8a4c8a7f1adc2a785510d5e150c228853f0b9e427439d4b07874e17e43008603083e298cb2789032c964c12341c3a70d051f161d3820b2bfe1f1458782130d062c723e2c3a70f8a20c62a7855110611f163e280ab041657fc2a9854f074e0d945838b1f16120654821965116212c7e05585f90a9e154407c8ee1213a54f409e47c581561f642a78553074e0d9410987c508a21a1458f8edf16292c7e0c590431ff22c7a821c38b27851f162a783a70aa2174c84e9043034e2c5457993bb15250dde2a785510aa62b941d1960d06ca294c1e78039010e016c3e487c50fa201d410583772bfe2b4c1098ad510631a1482143778fb220c4575838d151a475c553837715b203a40cc85fa86ef4a6c575838d06ce58941bb965d892249c2a8cc6c10d5e54623b0c3050ec1596e3cf813eabe31b042a785530d5e57c41b256598f0a1472b2bc60106ce17e40378421083e2492b25c1a1047d57ce970964b2be559565ba95f916d157ceaf986010a9e17c42a9836507ea594e05592b52ca314fc7fc564f81f64ad2b26c6010a9e17c42a9839b06ca102c1fa564b81464ad429a8ff8ac1b153c2a983a32c19139e368861709cd59260799168ab3b02e4ace56478a6248eab0dd2af07e91a0e35b854f0aa21abc0d590432c361a0c5b056458e5e173a487c54f0aa2243a8dac529127925b68da8934927725b427f893aac8707e40b6559d8aaa154cace4f77833a089c7bb564189421382b02c0ab2c0958fe3f387d7277558f60cb91eaac7708ac854563987ae017a005d2250ae6002c1ba55e5835a1cd4af2563789420362afbc18d0f710a8e36186af2bee0a8c57c563583e60992b19c1ab0d06174a4d7c325135d27e62cb89f8ac630464538562f8226045453755ed8d6e153c2a886af2bda1ce2b16c5510aaa06740bf5117820213ec88b504b89aa412ab15c03100660b2a83ac6d120e958a636086af14861222b13d62716ad5896b128ae2ac4f2d9c2b98b0eac4b2b4c2b98aeaac4703f439982d2a53715442aa929aac431dbc3d2561f835250b2b0ec23f067d27c619089f0ac3706ac8dc56198a9e1554afa4afb95fe29541ea8afaac2f153c2a881ad074e1752b0ac0ab0d1d584e5298ad503b62b4214dc16905360812b08c1a102f9583e1c49214ac1b0fa41b2560b96b614a45ab56098aa2154c2518380ac0f186c27f875eac0b03cc09a56038df61f021fcc3ad07f1139e273855aac03026c01a4b27960a2c9c0ed8a6896772c1459d828d154557fe0d08f76abfb153c2a895fb805a00ac2e955f98cc22c9aafbc54f0aaa07b4afac1a302d128765758a1d15a957ce36086af2be30e9424455ef80024fa2af6c73b075a410a972c0b925c957ae39d95e9875a174aaf3c3a908c507860d981e0abcb0eac8dc55e39d860efc31283ef07ee11549c555e188de131c7c555df8bee17fc3454ff187523fc22bccfc31ec615e2aeecd69174a076c6bd4f818b2a3e024d1c9b50492268aaedcdb91d2214ac746549ba9360bda82cc62d0b6a4162745c5290a4e3a2aaecc46f1f15575e2658736abab1e6c7aa55d38b96173401a513f89f644fc832cf730f62419434c95baa4170ec4905556b8c8a55aa2c6c58d13d5574682a8dbaab9f193c2fa84070d1121fe2dc948a8d431874350450190fe14029f7c62d02ba4fba924c633249132ee7af874f0dd232eaae6c22320b5572e1db84f082530ccc09455c980ce01b43139312ab8f4a5c86486e10efa4512ae2c6310edd570e3d48766a82f3e9ca0b821c8fc309cc3f055c1884613fc74655bf81ea45a281fc305036a) (ReplayFast.packedGroup 6 0x4ad4af88601030e0fd41d2883100060db407380ad079e022446380f710aa00d40588185018e48543ed87cb26f229941c68a5e93ab0db497092b5074a17c4af88601030e0fd441880ad0006290c8f788c714962a0c53e8a6f071a48640cc818d14f24cdc53b48c786da000c04480e725c24ad41d285f12be218040c383f510620f3c2a8855502320474527813f156e2ab49bc90130f8e57dc554436d8a4617c497092b52be218040c383f5015a0e940018aa30d0e118c2098a6d05ab046408a8a8923de2a2a0c3d2e1000658340c382d5153e14a454e42d5830e2754ab2800306da0b542948a81022a2b2a16ac00325c258341b682d501ce061c4ea95650aaa153c8cf92b5074a2bfc5648b691486231cb058b670326294e1c689f686db000c073818713aa559405292e12c1a4ad41d286c10d86010c7af80b1018603dcb0480352c1606140d5836d242a0e241c68b6686db4b8495a955f14c5061e4ea956525c2583495a80030d821b0c0c38a5305a9061e4ea956500060db45458187022a29b20c3c5550a9e467c97092b506da2a3cb068a9d13aa5594af883cf074a000c36086c300863ddcaaf8f5f15222a54061818701da582454d838924410db64ea9565256a1b04361836d14a7010c7af80c313b703dcb1b436d93aa559405285550a9e467c970960d256a0e940018fef14a62a3408a8aa50aaa153c8cf92e1256a02941d28fef13aa55941b6960d15921b0c35782a50bf218042a880f72c1200d420f81ab033a2afc5638acd07fa276a546c00301ce4b8495a83a514f229c453f8a7514de0644b048a7d071227da529c003019a58bcb1849d5814a4b8495a83a51fde000c4ea80e7256a15542a7919f1532032c3ed8a5314c62a342948b01166e06445218b5b154f0e247d74a8d8006275407385550a9e467c97092b51532032c53187db2c1a0e9459a8aff03222da452188c716ae2d9c542c38d1f5d298e05292e12c1a298c0014a73845601ea529d2e100060294b068a5314c7025c16a8b3500863ddc58782ab00f608ac5a84a5393aa000c07385550a9e467c54c8a4181961f5c99949d5a5c24ad4052960d074a000c54f8a9d0a52025c4ea80f72c123fbc01a8a9b152a06141c480ed2029275654489d5152a58b41578a9093ab4b8495a80a5074a3fba14dc6030a9e17c42aa8af30536275251fc09f2c752876af7805a93ef02d490a49e988aa57f24f3c54f0be2154421f9469165d27960d68fb493bf0e5421a8ff70979270e3cf8544938304cc9da824e92a702540478a58929f124c95249038232428455b45438a1a46f216ac097160504fe55b838d155d01d62a889df0a8627e42d089e480074b844a78003027e593c03a413f8a9e154c016890280eb14ec09f4003929e01d497086c10d5e29cc00183a7118e244416a89c1091124463989616918f153c2a8963285ab4b844a7807514e6000c1d386c10d5e0b5496591b885ab2b6456a819515ca026454680e90aa6153c1d383650c0217c42aa81a1034e2b4c95b951915ce0fd4021801b016203243ed8faf1e260abcb048aa68007270c16a80030d0e2bac36086c30d5e1224aaf92b7054a2442001c3a3014258344e18ad10d821abcb09800309110b565758ae5072e2a3416a8a530126231c4a980e901d62b64aaf8ae692a7270c5688aeb03261ee43eb895323962aea4a9cf7715a6027c9728aa7056258ec56f48c785aa270c2fc86030be228743469613040623e216aca8d0bf2153c2f885550aa6026c021801b01620b5406e80e901be03ac56c8aa715ce0e94aaf873306ca2b5450e868d12a6148cb2042d58aa61554021801b01622a345728aeb13862b4436086c30d5e27a404c8ad51eee2b4c0a092df041608ac4fb92e5118e0b5406287d50f8648944f38ae285ab2a345688285051e4adc56e81a9114603d40f982d50f320c524fbcadf1eee2b4c1588aa693d32bac4e18ad103262b941cb85530aaa010c00d80b1242a2a324f3c39b2c1212224e1caeb0c0217c42aa855313862b941cb89e715b2066454682a32be203a456a83f50132010c9b1801a93cf2bac4e181a5256a18042a785f10aa60e9407e83652c020fd24e1c6c1074602844e181a513aa00d407e9358938715443e98ae3071a5834529854f0aaa2b644e181d12c3205b478e8ad5050a2b4c0488a8d01d2271606587d72bed270e56c81990aa21f4c571838d0a9e154c1d18365079e58345298a8d054603a456a809116dd253e03a894f15d9000e546854f0aa60d941e78a5313861f6c3e587f300be0174048800315aa48bcaaf8ad893872a3430185f10aa2475c9dd8aa715b2582407b92bf1e0e589447b49c1ac1a0e8c41889c114a62b54048854f0aa60d941e795e5151a2b64074805f0f921f64065828525ba4ada4e0c54f0aaa0744ad6961292a70f3c5728aeb072e154404c843b10b21f6406391d701ba03a4553803515b258240cf96251305240e4818364929f2a14b279226921f57e45ba49038c0217c405592828fa7103c2bf45438aa2279c4ef4377921e286203ad2e100ea57cc1bb453f8c1e51d2261c18903ba084c40243778aa20fec2bf854f0aa62b8c1fe8ae5074658341b28a53079e4de43e487d90c021b043578a8d0912475c2988aa7094247bc27b851880eb01d41bb962915c50dde970854f0be215442a983770746))))) (q (q (q (ReplayFast.packedGroup 6 0x4c543ed8187074a5824b0580f701ce2d941c481151f5e2a040c2960088a74b84b068187000601d40738001256a114c3ed880b16ca2c845b98a432c160e247d78197032a2dc44888b3690174b84b0684530fb6061c00192b50a522ac45b48a432c161fe459a81190236044c1578a7f16a20ddc587809b26d91fe6001807501ce4b844888b670ff22a123f6c2850a9e1554145828d168a590c57f4453830e01d400184530a52475c558445380ea475c559436da5c201d400187d7262a061caf883cf0866475c1b6960d06ee5674558852915650dde0c38003159214a4565436da56a29448f78a4e830f000c03a80e700024b84af883cf030e58344a9845306ee0db43f387e908662964b1e8a5e86db000c97081872c1a00044a9836c86ef114c0c392e1256a57c42a8857f1ece10fc21e84cb06ed114e00192e1030e5834000895300ea039c22987ed10164cca418c6812c89202e00192e10002254c03a80e72be20f3c3eb84330196296c142828d25ba29523f6c00325c2061cb06800112a601d407395f1079e29943e9c4332665114e00192e1256a061cb0680752be20f3caf28a6514c62b34481885488671f1c3eb8a1c830f000497095f10c0217c41fa82d5030e10cc2298b6716461f4c0ca8b3888a710cc00087ed08a606640cb8b148fdb0e5c1c6962916ad114e16a8075270e000a219c5f1030e0b5497095f10c020fd422987f908661f4e3e983890fd91fe600085510aaa06140bf8b128fdb000c03a80e713ee1f14566959d156d10ce21985f90be200040c3868d15811f4e95a8a4316b9114e21985f90be200040c3868d15822d9a219d2b50e662da495a85f10e6613542fc8001030e1a344878974830f4ad497081870e6a585a0c3c2d525c24ad41d2854f0aa2061c2e785d3099606140d38f670866000c03a80e702664e1c3f383890fae1f4a219c075166a2bfcb1f8432830f0b54001807501ce000497092b5074a17e42a785f10aa2197c347872f26ae17540c281870afe114c3ec85fb0fa60e2459a93bb15fd1f4e03a8afd27762cc2229c7e908670b54001836d80ea039c09942d58002000c04b80951639061e001807501ce000497095f1079e0fec0c387e910b210cc58e82a3812a04ca0c3c5f125c257c430083f5000601d407385f90fb258a420f80431ebe02c40634075a56a290c97095f1079e000c0008a93012a2a6c03a8a9d07122a7c29481870876217c3f6885d101617c430083f50266008407082511512082cace8a8b022a4b7c536418780024ad4549854f0aa2197c3308aa32c8a2a8203ac00300024b8495a8a93012a57c41e7854f0aaa583452680751542579454a80ed030e04cc3f387c700be07440ed95ad151d061e97092b5030e29b4af889e9074a148c55184130d02118a0c3c00305aa4ad203ad2e12c1a2934001800115260254af883cf0bf2180c2a88197071a061c54a929b00ea2a4405084530ae608fc536937904261f244e3812f0bf5061e00092e11526065cb068a4d00060254af883cf01da47ac3e49379268629b49e58a8a80eb000497092b51526583452683a50c0617c42a880fd1e0e2a442b9807514da3fc495f81a5151e076c47b4075a5c24ad41d280fd1e0e2a445268001152657c41e7937904261f243fc8035244a06940a08a8e80034b8495a95f1074a18042f8818707ea02b4418800115420a8c54d80750332063454a933715210a8e0c392e1000217c4af8860107ea000c2a887d314de046453640758006000497092b500ea2a540768187149a023c1d285f12be218041fa883115420db41c6901480eb061c97092b5074a17c4af886011fbe0fd2000c36d25c24ad41d285f12be218040c383f51062000c36185510d5e0004047808914ca292c3e98f772abe297c52b82a3054a296c2b98a55051a277422884d500e9000600180e725c24ad41d285f12be218040c383f5106202b400087c90fb2032c1428af913ce3fbc96649e7a5c200043e487d923ae29bc00180e701960a1457c95f10be218040c383f513ce29d43438b5f160a064c8f54a75850a2be42f892e1256a57c4300818707ea02b41d284630a7a135c26a8fb91675279e970836d0be257c4300818713ce0fd2537c36d25c24ad41d285f12be218040c383f5106215442bf8f672c1210fc21e84cb06ee2ada000c36d0be24b84af88601030e0fd42a88a6f000229d452f89e70afd29d6537800100064b842f895f10c02061c1fa83cf14c64de4538d2b525c2154453887d327962b1a538ca4314f929be97092b5074a17c4af88601030e0fd441883cf00062994531937913ab2b3442ad3cb1505000600180e70be24b8495a95f10c02061c1fa80ad079e0e941c688550f7248543eb80010196016c1428af914aa3fbc9dd8a5a90ab17c497092b52be218040c383f5015a0e940cc8193031a215452d933714ad215697092b5074a17c4af88601030e0fd441883cf00064de497381d12c322bc47bb8a7486db4b842f895f10c02061c1fa885527964b8495a83a50be257c4300818707ea20c442a8f772abe0a8c57885510fa60db429180ad13aa1a1c529c41308c5275600180e725c24ad41d285f12be218040c383f510622dd45348acf16be023c529485580060db40c392e1256a57c41e78a4313aa21545258a7114c7023c98a88c7a2f24d0a42ad2e10be2) (ReplayFast.packedGroup 6 0x3b86370848a9daf160c41e4ec98a5a52bc3314e7f84ce0d42719c62b0ea2182c7a981cd28fa006a6fbc5c10d11324e36d84d50f2a30f637f873a982f17048974c0f89aa2ff6238935c96eb01140834b738746117a5b8c8db1ec6417a24bc0cf092e3b5a5b7c62d03820c2ca2d81651d6e51325b4d11d1f8a41025b0d2bd03562d825b3c019028a51441b248b181ea22c24a7c0e5129d2d9627e8928902f038c40b825296c71704ad64b5f9772076c6eb4b5d8c9a52825adc05307992d663a694d096af060488881a10e7d2d4612193028dab151c36a826f117d2d1636086b90d7a1ac4a0e417d8cb6194c0be4b3b87523f6a59cd063024a047466247e186461f82589c62716252cde30c94f6885f184c2174acb8c3a2b2a2b5c56b23a5093e045824e8867023c2194b3587ae46d2350c7430d412cc63079476961f1d1ca424b0d8c9e2c3a303c60716192b360288acc95231094548487589f221d2597c75121e926be19989ae8ec318743b04b27813a3b7a2bbc6cb0aed2c8e06f9134964302849b34003870e000a53fc27914fd29e61e38a7894e7027c539446b88d6572a58fc6e922012c7637490ec85431ba415042a78dd20a9a58cc62524c52c5637490aa96271944a5541d98c1e07623fdc38d0ff52c469bf8f04961f0eeca4f4b0d8bee42c2584c6e9282129ae3748a6a960f1d0ca434b058d9a48f2581c6cf22ad2c0636692408c0b18043024aff8d624962538c613290117ee1d681ab200900161ea85fb0f92016c0028a7095fb07bc9de4aa7812e2a9a489c30712252be61b1847504ce3db403083f695e71b5c3b74af19a4230f408c8db895db348408f8c3c95d704545f14ae782263482572d15b1f8e48fa571c46f09964d7256fc5ef0bea107a56ec11d024a32f256cc1892136093a56ac6ab0d6212b2569c3bf1f3d2b4618692a8884f03bc076871480e30ec4213807108012b3e1d383630ba92b360e593a6959706d418295b10eb52b267d490350356189432783bb28ce02940008f7d2986098a2b5c651107a1c042dc92b325323c74374856a958f07a40fd8ac086db05041b64ac1883a10643054abf86320c7417582a58dd20a9255dc0f501a6036425580bc95733e6c20e93a0956f3f8445e45bb8c4a21fc81385510672408493d85bb2ace3c6493f45bd8b7a3cd2026d04d010201f4231845d009a19449d44ab392da4cfc4b24ab1a7ce241a557c343070e0d5a3ddc0930f752ab61c7809701da1ee2554c0870f5d2a969b7848695474f5403381f726252a863a8827924f12266016802b0bad15d6378863b06de166c2ba889907fd2a7e76a86850ba12a761c783971cfd2a6e30786f10966497a54cc6f10966499a54ac63b114e207421290d29527224440786f3057a4f7c159859328d92a461d8863b07fd2a3e10a82131bed2a3660b8c0f042230c2545c99509fe25da544c7030db6575a43ac42d11723e744418874950b3cbc9db4a838d7e3fa47d04a818026519253fc6e906160a82458c8b1234e1ba4ab14a7d8dd209f41534a79839201e402a44ef904a3f6443d88e309de17743af4a77838e08f253ac0351fde06ac39c45bb8c4a192c22785bb0d1129c61ea838f216529be19b902a94db14341be43f38c120fca534c6d329e92996308923294bf04740928cb294b712cc72741df9c222ebc0ef8dc294b30cdc7f14a578ece29563188312827f04fc719828f1911294628686530e0a142c1be9290949f1ba4764413f851204fa526c5931eb5292ea7a86951f49287627f842d1d1921fe325887e90a70c1442948c5865223124f4cfa510032004a7a49e78c720cc487345e59da23a7c19585e493bb18e433245e38c46178a4eac6d120fd271e31c86111d4d0a4e15e826f052526fe34f8fa49017202c1fb49538a8e4022488c6110ebd243e7e685eb2291240e30d8f3690bf357c1478d7c90bb1b1424648598d561ae424648559a562ff465c483183260e4c90c48158c66080a405c3bb08c51fe636590a68fdb144c03e45e38f325582229d3cd044a161400c817c881f4de41fe85e286e302841b84377873654821b8c39d081e117a1b6d22f05ab4704980424f8426093a14dc9af137d061e3a58751062d04fe1468c9280eb168431c86170dda3e9447693292362224c932401f803e00743fa883525ee0af42d6400386860dc2000d2e10006000403a89532c1a0b5203ac00325c24ad40c385f12be218041fa807501ce00041e7854f0aaa0db409f818506ee298c14d87ed0f921f6406591d7050a1fe40b5845315e24a6c966429b830a065c0cc819305362c521bbc5f125c24ad4af8860107ea000452c819706ed0db60c3807525c24ad4af883cf00060db45318a4314bd0db600192e1030e17c4af8860107ea29c408c92b514862abc8f78ac6827f000c97092b5030e0db42f895f10c020fd403a80e7079e0d9c3dc838d06ee298c3f687c90fb2475c3fc8453159a47bc09f47f9957247bc56747ed80064b8495a95f1079e01d42f8860107ea0ddc53180010a9e15549bc92e703a2275422995ad164d114e2a7855110610dde2a7855114d220c45324187830e148c001807501ce000497092b5074a583422980f72c125674b05837706da4c5440a87db101614a458e8b6909421fe42708b350e1a06543f682c490174b8495a807500065834229959d06ee)) (q (ReplayFast.packedGroup 6 0x372c1458dd4a5370a2c1468cc89c47307408d8bd89c2f45a469f4e099af6044c6724bc5a6ea2f5c08d878518252ce659c8c331b4204646834bc397862f12655ccab0236352a670c0e901ce037c65a4aad823204745568ce898ff0e3c1ab4c7d98fa388c70b8e092536338263dc0e3000901666038ba5007201625f6c08500692e2663e8c7f171231dc5f68c7aa537066494d4bc3a75204540898bc2a753310c08f8bc6a74f1cbc3d54bed81da06641c9800497a72f745f6811d02362f4a743d3a71d1e0e3474353a7872e0e24744539d834606a414f4bada73a023c04b8baca73b2e6c0498d7297072fdc65981251ae12df65be8bf7010e2e6a5bdcb8316f64e729a2d34518012dee049808d16f54e765d0808718012e0e047809701122e0a005c38d00154e3e69b8c07023e33129c3cd7b183204646724eed9ae635e465983970f892e2e5c58cc3198232d49be80e91dd94d1656e8d98a35b4df41cb80e303323ff2626cc4d0a52313a710ce21198a36ec6d98d8d1c4f037c0598199072e4852710c0e70196566c61f87db03323ebc1cb8e1f9872046468d4c4781da03846234c158dd20a9436382670286051411f4437a35a10dc60a4a4181ce2902625cc4b1c3e389a625c52b0a4e38825bccb7917c24d145f14bcd98962f345e15379834606a4152537594be046466e4b7d811e02245be536fa2ca14629b6c3ad09c14d9e2948e2480b32e94634805919894d8e31c95330df2560a9a3c3a7068a0ddc2da837e91b313ec46c480b901611928b2c65922c94d0e37481ad1dd6175a4ddc24913754d0603b80aea57f4c4c9d852b7988e317408c8bc898ab355c6d981131a35310607392b68fbb03a43ee82c4978b2f1462a81191881315e6318c57022e325a535c65f144e29ac95f533781163002998c3e926214c961cd8034a5e7046465452e5989a046c64b52e18e1220f2003cba30122001a96ec08b01222dea966c7330f55001e6b38cc31746063c0ed80070f894b2e0a6826686fb0e343e2434d8be60df41a6848ca57f269c12489b8987f348c08c8c3ea56f03ac06f8cbe9897046408e8c4aa56b1d3494249a5934a09244db4f2781ce032c79382a28c931204324529b87261f1294cc23523a54a4600087ab0f4e1bfc39e84db15c61d349165285a6d2035a5e6c11b17994a0e0538464a4cf12a406d525f891a0d149d8520d98ce1f1466151ab8c4a5562763c62d0db23b1a776d25f0f91382e07b84e09bd71d348d54de3871e0d0c906406983de01a2458ceed1161377e6f18ddf032e06246f54ddf9bc6377c0c68e0a9bc7062c0cc81951bc533f66f681891c192ab65c98cfd1a0a33fc01c8199268e1f1c55651f5a3ea2aba932c4a71689498e07b9372a4bf0664a47519d833a05ea24bc6f7092d28b6512842d085228b2742c2bd02e642c2695d19d120d2fb66528d2b02322fb25eecbdd0246045c0908bd497bb215408a811317b93a0e48a8101125108ce11990e2827b3b7c09e80fb0e752efe99f957680b355d402c4bbb8ece18c4135413582724e743c686ff0dae1d2c3b390790ed617c429a873b01f204d499286c715ff2bfc2434ba997523a0c5df83d317753a0e1ea83d71d092ea67418bbd07b23a325afcc1907fa38720efc1df17522d7a8a1c4f9228549664919241924e22e44945233926248cc31186b30ecd48ce92089310f1e48ca920c799126148f649184f9125148ce90b954b1265100e0b9836f080548be4919227a0f624b2910c9331256249c49488751245139e49a892b125a248c27f84e6a4330c8c90bc27912292ba630988a710960f6c5748662a3831e4cabf51b59eda3d4a8d8c0f901564d028d3c1bd207f153c316860a9f4f248c27e84ff125214144954a838d862a0a429c1b510a5192637494cc8bd7187481f440380e619247d39417102217ac201519781c602cc14580c8a3070d0c99846018c0217e420f51798096014412051578ace4ebc9885149813a4be420d942680171f0c40f800a9b5f0d941e78a629a2302b434283ab08bd08a60a18229074e159c78e950b1eda4c820a5c14b02fd2fce06693ad1b5e044c6aa40cd819a40dc089811917e5342e6708d111a16313404a838713ed44d679c85f5267d44661ca84c4a207027c01a5101923204044b250f59b1a393c2958e4c9d633ac49f650ed834200d20a3c14702d9439e0da94fe88931124221803492eb10b48cb493d92ea24f4212894a91ab09cc0da88d48f831bf43e0490988522422869cd3f1aae19846ad50b18df20aca855c233209a182a853c35308ce1212805c6d30606402a84ec27b02d1426e23b8b58a0c7346c8c78db2a097463c683504381060204008802b02f540260ca90149fef1ba41868fb09fe30f24a4c48d98a5e23643af4fef80021b1a7f0d1192b69323601482ca99071b3441d88910aba1c4c0a782b9054131d66468c83055631d27efc2bd0de61c527bccf7902f53f6e37f8aef1fc657ac39c4fc78062440a0d6c1a7035a0a92400c8010ff93f16a8e84889f7306fc9c74fa1837a50527bbc1a9034a07fa7b1d31326e93d760488fae956702749794a3192da28c41e78ab29eb7024c9a148ad8a920dbc4564f37876618e47ae940511d93b2631d84291d913cd62a786d90d8d3c6607380950f5d3c4e19491829e0b068c15048af91de22ba24ac4af0929) (ReplayFast.packedGroup 6 0x136426a872f0db61d340008c5103fa373a628c97509b200043c082070f1a1c6426a874d1baa477c6ec81e903f631443054dd990ae339c1b28519285611f26eac97500021c6426a8dcf90ba372e46685189b930a946db4dbd92da24a21f2d1f108b6480c31981ff1b5608141fb814523be0d6c0b5827d24710f3626a8518868f06740a542078f021e1432f897509aa1364955878d09b61c6439986db0e9a00046de82070346542c9eb834710ba23341e64347a3be4c841a391d507824ec21e6c85d091a0fc478d8473079a00440b542078f02197c955874d053e0f941038ce712723706637890687cb000405281e703ee4c4c5ec860b1db60f9442e92cb091936f600084d509b24aac36d81ed03ea07940f9860b18a221744668dbc98a3477c99083471fd20f046284dbd90ba12341f882a508e62d6c6dbd49b062d36c600084db256928ce0f381f70c1528ae5158a371456109451945f18be2180c1024dab8bea446a6c5c5ef29c532161338c84988f42fc2c34c43988e310a4bac77d0f0200046c586e125a618c46d189750a66090c7fc8785155221526d4c48d08e214626d1c74d23b253a24bac6e100021df43a680f7245924e632f893d12ea10a449c4d8b8a6651e26bcc62d1f42080a141c3a50505359e1cf83829ac707a487e4d5fa3be0fc2694d17723d2138268cc1bd21c53426022810e83fb07aca2881fc8b0f1d34a3894b11e22161a673c63307e933460e18c51a7620c5a229c00109a6135c3a68c5103da07d40f2929d03563ef463182570c161b9475a90f708a653eca2e4c8f809e020a4ddc1ab284126a64dd89a8990b1b9479f801a98f31274a584c758dca488a639c65b047d317e62f8bb39b82380c1468c78827f04fc6e58c72849726941258661086232124d1c9a3135726644d549a39b7a31d45d98ce71c5e0ac46f348d9934a268c46c8a2690af17d442b428389020a0c1b24a218c22183c510499f936209244cf4c85827e31cc3e28cd098bf19846844a2d945a286262cce7f0035217e42f8c5918ba0a2462f4c6f98de3214647828d1b9d31be642828b051231ba684c13f1ba927f64fe842d143527de07389f699c31b4cad94c859b9232141478e3099bb068ca118264994f07b41324c9f875a3eb25f3cfe7075a2f9a63ec6e502ba31ee133848c985b14f45a84ba1833e052a5c3cb8717412df608d81191859294e0428a5316f9319e24e82431df531862998b510a2a116a626cd991b0a0ab465e4c4587120e3c6844c4399c2310c0718c5c9813302408b811319b9302669e811b193d2aa628c92fb267d20c60cb866110624b945548bb3051a169c87d4bad875a17649dc802f19e5278665389e1143d2e8e8f8942c973f17446224b8b97162e8a5c3c095175910ae2158c6118862e1c62e838f18f510ae67080c70fb61f2c90a838f0856017c5cf4ba1975a02640488ba0800f2e6c78f8c4d000e19845d08d85197a024460485a70f89001e6b38d8b1af2319c1468006988b090c7e584e0971b0bc43634005988e31f40028b8d1889202e1d4880a98b7367c3308d9897373c7c6268d7318b62e6a679c39f20d533b668c811b1ce5337e24e8590953b0e2454e4cd5823633b25e9cbd31c7633fc1578df497a72f4c67682ab19a92f4e15682b11bd121565e9885490bb1acc42e4ccd8bee564a2a9c0c31ebd0a0e2a98282994f1684964424d824234a2125c24d0496265a5c4cb891c0d327665986611985318e01588990bb21c1432985910dca0d32624c34d21ee4ee2602cc0518992fbe5f78119194d30166d18f1f189230125f3c5d70b9e069ca564add97c22b7467f4bdd812e0e5c80a4437812a10da42ac85517ba2f9c0928c9c989b31346314c7198e210da644c0970112307a4e0c0951381311e0738c4683fb00040fc81fd03d615b4990860a98db0b8c363437d98da36a465e8c6306fa36c2643c18f032a357a636c66118d931c604c933698a306ac01a4b8fa8e241425c4c6611c8900162108c5117121f145c787c5000a337a636d20d071236aa62dc42101263bb20a3c14702da15543634c51871e0e5c70c4c4d98b619846334c49884248343308eec988b336c08d87851c09308e63b866119112ece0c88bb298133c7c6318d6317670a343ee483199da32147258e431b9220c45d94ba78e9a099431a821f082e161a554c0ed199a31bc5d38dd91bba02cc0478393033248523e8caa90fa246fa602cda30f8a32f25c6c19103322e325c0c11b02321e145c04bd9833a00d25eacc47012e2f545ec8c05190d2f66623809718120a2463a4bd5988e025c5ec8bd5190d303694d8cc7051e339a42fc85f05160a346b04bcf979e32240c98c6c979f06440cc8c72978f0e5c5e7811918a12e8e5d18c65178e310c5c38c5d235a319a5e5cbcb072e04fc6394bcb988e2e8c95b8bcb188a0a246244bcb979630266388c058a5240525e5c28917952f662108bd9180a31344e84c05a3c64b3a5eccc7117ab14a44e84ba3811a025c5e342bb85760e5c5c6828d19e604646114b8d981a046466842bb971a0aec5d18cf30326331a5d1d1d70fb60464611918118112e363e28b8d051a33c45ec8b911ffa4df25c6c7c5171a333c1eb84330f712e2e2108b7b1716475c3ed87cb1746389c6c48b9d26fa2fe25d1cdb7180a4df45d14b8b88422dec5c58bd49b97))) (q (q (ReplayFast.packedGroup 6 0x1e0428c8da329324cfa0a5c83d02960a92300c009074a138407e85a30532001432f87ab0c024aa406446018cbe00243d583a505323c5c1868765074a1804374874d0efa1e0428c8da30c92491c99f4a8f926a24cc493907712452886374856d211a120414b490bac460322324c6e917ce19247a54909a8560c6a29ec5f306c642f214cc009053200143a6865f0a7a1e44864862f04860c4caf383f51fd21df4657453d80120a6432f84af0f5614f426983f10be60d8c85e87dc853314cc14c47dd926a24cc4928927151e24ba14cc009078e197c3d585a3185a001414c92a9127205bc6e042998cbe00243d586e10002090c3c0877d000a1d3418987651b52477c174860b2092197c00487ab0dc236a40028313001200041218ff90efa1e143a683a523be1384175814781ee2152064cc7d1e35002639782990f1a1c6439984d90db600143a687850f02325c00480c9028e0fb66848001091a0fb46d14147808a4a4c087c001069a476440c40c9800a1cbc39987190f1a0a643c28781192e002426a907b0cbe03243ee84d50589032600484d520f61b6c386865f0192043c5d190611b81043e38686db09aa136400480c923de1d3432f89090e9a1b6c83d810f0e1a00041a691d91b4652c4abc92a31b8247c448381811345043e0b681470022043a484d29300020d348ec88192252146240ccf6d1f763162064c13923de41ec064908720c2242442f842116f6310c15d8bcf17950b16495842912490326210907b0e9a03241f8848112150326210813923de41ec949816d07e210845c38c430e9a17cc1ad8001242652c48ec8909000e0324025801a8193090415d8183178e2f3c5ea400989aa04e48f7907b079e1364386874d0cbe0c6418e8abf05da0a1478e947119ba359c510938b240600ac04281690aaa2d9c5e98ddf18862a747d788190fb60b145c48c23216600240644a21a0f62afc18c82eb05fe135436d874d0cbe32bc8f881690aaa23343638467144224a4495892524a224d2657c0011abd325e14c84d518bf3b0c28c47dd9e361f748f88c7c9217051c6958c5f121324244854c7da13a0a7a63dc2e7063131967f8933e977f23d41248900879b085c6f0429989aa197c22d878d0e321ccc3978005095e1e141e68bbf063a2afc14c84d50002372a5dfc939177e3c6c3eec70d050a486464b8e731c7606643ee4c51863231443019494879b13543c68719095e0f34238933f1fe22efa628c319063a525486f8b1c988f1d348ec810896a352c462385f31999154e36186c10aa52b1e9d88f1a95732ecc147828b1b7d2a3e36590ae94870334656417d828605f2405c80b07e120c60fa90248c0f31946b28d891a660db46b541eb83d643ea300c72f0d39168e0199208840f0c5c74a8f52800b14cc00241fd8356440a0f5c5a30b3a25e2002c1fd0cbe00141038001048619643a687ab0dc218c43b7931303d63c2403345b7998236740908d328a83045c08d8cae86d72a3c5464207800a07f4289877d0f0a15043a6865f0f561b84969836b02164c8c10383bb03d2339a1e3c0fd1fea1382103c65f000a07f43d586e10e9a1df41b593230a264b4c08586310ede1e142a08659040e1a745d685b7078e18041b586e126464b4c0858d790b22106c42a43c78dc218c43b7836b0cb21d348e88d63078e31f2103c65f000a07f43d586e10e9a1df41b593230a264b4c08586310ede1e142a082070c0307945608854840f197c0028b5103fa1eac370874d0efa0dac99186310ede4b4c12185130f0a1504300820710ae080c8a581c3037e181c1bb8c7a840f042c103460183fa1504370874d0efa0dac99186310ede144c969810b0f0a15b4103cac710a900160fe85130f0a150432c874d0db61cbc399878d000a081c32f800125223df4915810b10a917c6521860089cf0eeca054005800a1e34399872f0db607f43be87850a8219643a6865f00024a44103863324523df455c8830840f07f43c68c510a2607ea002cc510f1a1ccc39786db03fa144c3be87850a8219643a6865f000a07fc2f89291040e104c27386331efa20c66d1885489cf4c0c015885523b24fc408591c51e4a05aa103cdab19ce07ee4968929124e24d483a8922800b1e34399872f0db607f43be87850a82196432f8001252200141dd86331efa339c6d181e988262152002c78d03fa144c2578005084227f2002c7330f1a1e1432f86db0e5e07f49488541188600046288513170e139c42e848d08ea07a41528207230e001c0028975106233b20f4c5130cb21d340fd81e9158e182c1e3810910a9139e1a9837729624b1c2734c518e5e07f483d878d225e12bc289897513fb24a44958935227e248a4bac9fd1252249c48395b9124515062a0813883fb25d426a872f03fa41ec897878d095e2efe4958925126a241c49184ff0da655b2103cdc903fd07f63c0820712ea1e3438c81fd09aa197c22d863309b21d3400083e5177e0f848ef835b1ea633443054bbf8002373a0fec1fd0f02081c4ba878d0e32136426a86db0e9a12bc0008c511baa36c428c9247177e47645ba8f53127136c66d889750e3200043a68dd523be12bc26a87330f1a081c3c281fd18a21cbc36d84d9069a52c43c091bd229a3d245e94db19b6225d2628cdab19ce248c4958925126a24b427f86d12ad907f63c089750e32) (ReplayFast.packedGroup 6 0xd34002865f16ce327c9dc8c490ac2080a5b3d0d303d644bc57dc11313c2348a215c1d1000a15545c380010e9a197c18b8f7b05c6410c16680810106477c6218c630026301495090d328e2377c99a89e10226342c2158c9a95cf00143c58fe30bde17fc32d8855057646f432f8203193e434c0f58117022a2aa406a8c329553434c60483f3022e198473a49a380ee001432f824308ca268c289910f14d72aa449c8db314d6355a4d1c07713462b9a575cdbd03f5268e03b910f0a32001488a89a3083200240fd4ae78cbe090c23280050f163f8c2fe869d00122ab67468e2b0cc23a4a54ecbff17de04540898bde951f029453a41f383e6512a535c115187115569c7855517ea04646584a31a22a0332232c3a908c91cbe3638739052a40e2303c65f0aa2153caf496548aab04540898be480ef136c26c86db0dfe0014535807706fb027c53a41fb8e5e565a03bc1fb14d64c1c518841309b2001403b85550a9e1b0c78b96552b5a1cd41528923125a241c47a815115f501de5188a6b082607ec36d911509aa4c1c03786ff000a144ca7284db09b22a3c7bd8077046a0c4c01a82c70e7206b40d39217153a04e430381b506f92a7609c89ab06da2cd4294910117310db66c68d372bba35b4778836d18d12a3e547831921460c4a547c6ff0e9a0b8c8ef9307151b2ea44914a6b89aa28c42899115027224a4495892309f20332518c1fb000a197c51886ff09aa146489a8a4384ca3dec18c4a31800a135428c913508e2197c22d81fb09b21bfc2e946e7997a300408f8d2e8ba7197c18e83190dce2c7413c85510ba526ae68d8dfd055e3932215cc43016a10ac90a8113188924ee7048d3e8c0302bc3008f070e71181e303872f95ce35620fdd115000a1b6c95c893b0a26135409c872f0f1213644d18413083200240fd8bf31a2d07ee39785130e9a26ac0de903f03f526ae26a8337061625d24d1c13912db36f4066ca43019a2bac81b493ba22a001449d45d3acaa06b42e9493b89aa197c22d813911b324e462a47d18dfe233417183368e5f135437f8005079b1e2ca7285fd267d0dae1b58a8d079a384a15dd495063107ae77a8d7a819708543e84079823604745ed400992da24ec51840078a26042a002c0790efa00242868513000a1d3432f810b000e101c065878d048631849c590c90c5e0fdc17581af8002477a065c07926120024003841308160ea4289850d0efa1e1400284af0cbe4e9c96687ab2962136c32f87ab0db619643a6800123b204248e2937f01960994aad942c8197183409c8c4308424fc408586590cbe3d1c0c18ddf0196119401a907b07ce06bc42e816d05ea0a1417f82bb179a2f1404a81eb14d50aee32f88d91705032e210844113f9001e03c80090efa1e1428680050cbe001c3c68b9f0a1a168c370851327e23dac32c874d000247640849187078645e49bf841f02f618a41cf8bad0ca9001e3a680050012144c286877d00f2197c3d586db0e5e001c32c87850be247648e28265048a06749f883c3277a4b3408584af019627f47cf8caf28760bac63e8dc081971d3400280090a2614343be80790cbe1eac36d872f000e19643c285f123b247141328245033a3dac9f883c3279255ec084937f006e04e49de8b7b09b24c249668c43274e042c0658f9f195e50ec1758c7d17160aec5e640cb833a04e49de8b7b0cbe0994621810b174e2e2c5e680cb212e2c7c86582bb8576241a065cbcd063a2afc142856901962ab43ed87cb16f2046c5c08b3518611f86660812518051cbe8c3824b80024762003c65f001214343d584db09b21b6c03c851302164c243be92cd274e4fc47b581390f0a1964002874d0be23d1c8ec81090786011420f80af26e619540c2819b157e293c09c8dc1000e241c1258bc48a8335540898d1687e715046a781131a09051e0a383159b3232f40908d2e828f327409f866118b6048469a413f9ae20484692407980f20ea400484130a1a04e43c2813f028e138209fc00100f20024209850d02721e143a684db250a215203cc0090a1a01e42d196230cbe002428680790f56000488a8005173e090c3be87850a2619643a6813f062a0fcc864922087e74c1c20c865f0f561d941fa9220862b0004370824125463d1c30481c9038a3a7418993c904ce497c60a413f8cbe14343d587850a2619643a6813f20b618bc910413f8272215203cc0050efa1e14399878d0e5e3144004831528aa136c26c86db0e1a143432f929100f204e432f8855220650e4113939d1346241a03cc65f0f1a1cbc36d873300121434948874d000a1df43c28c51062a5154289865918a204e432f8855083201e4983893507e60fc47cf835b195e484ca1d93b11b8204fc48343f391ea24a47d38ea112290df64938e830fc2245218ac65f0e9a1e14399878d0e5e1b6c28692910002197c132813910aa106c9158b87062a3c7c1be8b9a862b197c1328bbf18110a662fb83f2827f0c5414c8661027d242e1e08054853326ac5d9406d84f25552004c53300120a64002824300da4e2c62f42998532002432f85330a32090c1df95e707ea18bc3d54649951e24a2300d0ed046a02ba14cc6010cbe002414c80050a66168c3d58e9d0c52242a300c6010532002432f87050aa214cc28c87ab08e21d94186847d0c911806299860105321ba46d446498dd2)) (q (ReplayFast.packedGroup 6 0x2ce2215cdbb1ad2369c41c8d6c81870eb42eb81a726f5002600480c30a6a143400291150855002600480c30a62143429a83f10be60e94002865f09aa0d6c1b1853d277227845e08dbb193636bc6ad4553877e444a1b6c3bb27910b2e3a695ed04d648a4a5f85188513159c7ed4207957231dc1448c6a81870b2c12180091d8614641dd86590e9a197c2a983a918ce138407b820725620fac000885d06da11d406142078596154c1d484e101ee0024761851908262bec3c3874d0cbe1b04301865f0aa60ea40048ec30a32104c165910f0b7e1d3457d878709c203dc3608207050a03f406e8005252e4e1c5e1959b032a24d487d8611126624a449589270b4e1fe2360c6af0d861b0482742078596002476185190cbe1d3430182cb0aa60ea427080fd01ee002476185190826443c2d183bb0cb2001494b820717862714acd86b78516241a103c2070639154e16585a315f600142a986b70c0f1d3491592df0456181a35bc2cb0b46090c0048ec30a320eec32c841f24c6443c00285548c0734a49148b9e8aa70b2c88785a30486002476185190776001432f8ce704d6445446c8bad06c6524a1b6d2012626436c0df8c5885972bec3c380091d861464002836d0816104c16591150dba11041dd86590e9a154c13e827b04f2459453c88188aa7136c26c86db0cbe180c48585530e7217c616380348aa743b40d685530b223c5430542cb80123b0c28c836d0826102c57d8787059516fe529809525b90b2e26d8441077619640029297222a17c436e85bf05963ddc35b8dc51a56271235bd2970cb20eec36d85f11d861d349b793ff21ba1adc82746dd88820eec32c874d07d6000498980651e1a2dea2dfc65909b6136400286db0e7243b432f9297077644542f8831f1d861d3436e8dc50b7e180c11f95ed035648a413545bf84da1b0c2df46dd9d8600143a6865f26de4ffc35b82fb0c0717dc30191df10151ade14082ef121620622f8c317063a18cc78693850aa50db63a6836d222a17c491580430aa517c60028139222a15521b6c5f10272136c26c86db15f61e1c0048ec30a320eec32c80050e9a32bc36186c5222a339c1b682850dba09ec8b28a7911464e741158f2b04422fb4305862b276203241ad87350dce1adc54e48a3a682228c39a88d891471ce414f81a700690db688a813909b600141b68735112e23621b6c6db0e9a2bec3c38009195e1b0c88a826d027217c426d84d9063e3b0c28c8005252e1ce42aa841b03fa0db48b285bfa45234ac494892b126a445c48a436d8d861b6c1dd86591d8637149ff82811efa16fcb088e3302da07ec49d89ab06da14a44d245f182722bec3c380091d86146400292970e9a2e0465785f10e9a32bc002865f222a2e0c39a88a311b12e0e3a68caf09b6136436d8739035a58042aa45f18776196418b831d1b8a18cc78692df0be12e061dd86590e9a1b0c171831916f747dc8b24afb80123b0c00294e50dfe4454887858690b3512442c878a95db18cc1024a639782326c6dd8a631ab52bae6918ce50cc2346a573c6611cf929ae2f79526886f10dc6384a43a3f21e2a518c2b1055e3902155cd0719b20aac67a46e78dce28c408a92f294632fc40898be09443062c6f849c5985633ec08f8d468c931e2430543cd8dae1daa02ccaed1ab100260048059000a4c2c1e685070c9125b61158f9a879b001432f800916ce090c8878a6b244100260048059079a144c238933f0792135432f845b0e6a1b6c49c848d26220a7c6e043cd89aa001437f83cd00b21b6c3b58139222a2baa35bcbc3071e4e3c69d80e7138a4152004c009000a1bfc36d873900b21d3493884db28661b6c3b584d90e7206a488184d512da000436d84d908e24cfc24685f50d6e491a46cc1eb21a6044c62a893b0cc2348a0efc1df11e9002600286ff0db61ce426c84d500b2197c3b5813924e223649d6845b0a26101c00480cc91b3135436d876b02722ab46de851311b11ade36d87391442411a2c3c1e51a6e33140908da088a70fcc6cf8cc3024234da119cbaf178219845de41f38d6e53920f2c1e51aa2046c65841e5822e42ea03bcae719010166119865f00ee2d9c0028aa91462143426b84d300b21b8483c8f55222a0d349dc85ef0c62114c32f81f303c9114e7e08f9b0456004c3c586b92a5d07965bd8bc3261a45fc189921f050a388202cca3109a6135c2868233222a01649778f9b0456440c12a82ba80b3197c03b8b67000a08cc55481f316f628c426985070a1a21543c38789148607440f681f503ca114c02c8c750b0e2bea518c65f000a01dc11982430b462e0403b82430cbe00145548b67146229ae2898a6a9463197c03b82331706090c55480010e9a146432c8dbd14622e2620c95cc9707168c12181f504d52e063708bba95f7278482a423380ee001411986e120f22aa45c0865f16ce001428684d3069a445485e93b903d62bec8694b81800a08cc89a807724412aa629a910e8467197c03b8b6704661aac35d86b90f0e3f145bc9115000a197c55493431b6d2aa655481ea96f314d48f94b67875214c47e384e095cf326c3308c989347045461942339346134c29885350a1a01dc002911515ce1e24119842ba37a1552119c0050466174c2408a8c846700142aa82330cbe10ac374834d16ce1644a5890bd034205946bc4b678dd2) (q (ReplayFast.packedGroup 6 0x10ac4f08c3e853f00140048007052a14c429a91ef238e02940884295800e002432f8001053e154c14a83a92406196428983e528790a5614f8553021e0004121800700120b2c3c3878907f20a549c5863307de120c1f643f985961e2414f8553021e001400085a3048600248f7865f0a32107c1cf8b790a7a0f963198f0d02150b2e087829f000a00248f78859074a2de459c4007821e0024002865f07f20b2c00380c31fc6030c1d693cb07e2154424092ed05e242f42b28eea800f002416593cb07f2043c00283e50f0e001c283850d021642541738f68800f1d341218caf210a0bc400343e580120b2c00285610a0e143408593f107c9158600482cb27960fe4002810f07e241ec1d2804b0486168c2a984e1252e421403d8ce701fa144c00393f11ed205a455f455181861c1432985510e9a0fc42b08bad09ce14342f9456187e218ac2b294a528c50b2e2b080090a0e14c41fc810b021e2aa48f7874d05961e1c2b1456187f2043c004874d0cbe168c2b08bad075a1a748dc90c70c561b94329870526fe311a2b0c10f000a00241fc85530ac2144c0858f6b0b920ea483d865f18ce42f455491ef0c0327842fccc3f1b75172632c874d083e55ec7f187050ac70bc46574561821e0fe42a9824300122aa48f7865f2bce339c32f82432bce168c002853d84d60442273c3ad27710fe61fc800920ae0a7a220cce5023638521fcc29f0a1a141c0878009000a4fc47b5933507f20b9c19a93e1261612bc3ee43f9853e002428393f10a6a14348f7800516720f967f19085210e4254015865b038e4b1214fc10f00120a7c88782430a26421432f8b6723de001430042cb800a2ce2162c78717190a7e087922084d3394473d82ad1a4104460f58c3f270e19842df410f89aa1bfc00480050e9a197c08783a90222480c32c85130f160a7c3968268853f002408880050cbe043c1d492030a261bfc32c878b0e9a0a7c3948269800209a214fc65f000a00241d492030a261bfc32c878b0e9a1ce4357920105e6042a134d28307d64804179946283bf02240478b848223197c00280090dfe043c1d4829f058a1e2436d81111b8a09a2088c65f000a002437f810f07520a7c16287890db609a4088865f0596001400486ff021e0ea414f82c50e6a0b9c58f925b0cbe09940ef42cb8db6043c004865f059613cc28990c508b50b2e08781110cbe0a7c37f8009000a0ea41628519080e197c37f86db0e9a1e24134865f0b9250b42a782e705e6182c2b181de858b3f8ca72878b0a26116c2318a6b06c657ea14fc0050dfe1b6c39c811109b6002408783a90cbe14f414f82c50596110432f961f006a06940ef42cb8f121464279848d07ce540c13442c58f12197c37f86db0842119422d802b0a2609a437f86db0e72136c25782f11dce4fc40b48ed913f90a7e29e8789021e197c37f86db00120b9c134c10b09e6144c000848d08b60f9c6d1411182221cd408783a9000a197c14f9207015a06ac1658268853f197c0028009021e0ea408887350db61bfc3a6829f09e6144c246845b23e200041b194bf1fb61f441f2429f8cbe0014004810f0222146432c840b080e0a7c0ff81a7021637147a291d307f10a7e00280090dfe43fca724111800a1bfc36d873909b6043c1d48fdd0002001400486ff021e1b6c39c874d022207fc8b18f77053e12042798421095e146427389fc853f1ce414b90388223197c00280090dfe043c36d874d022213cc28991f10e5d044632f810f0752002400286ff0db61ce487f8110851330d408c8d0e82231d34a72878b09e6144c2f785ff0bf21b1c246845b2556080c1b1931a821f1d3400486ff02221ca414f800123b22dd437f81110e5200243a6800123b20a7c08780450589043e1448009053e044439483ad0dfe00143a694e50f1613cc28985f90e3a47645ba8045283609fc08742898dfe044439480090e9a00048ec8005053e0a242b088cd05e22dd22b0c6ff02221ca4004874d000247648c4829e8513136c3948735075a1bfc3a694e50f1613cc2fc8a8f0e3a12348ec8605276e069c144429f8a7a1e2408887350dfe0024002874d0ac2154c94b8caf19ce1b0c05f82f118f62c44083862b002256b414f8d2b2052241a2b0c53d0f12044439486ff00121d3432a84f3091a00048ec91df16220bc42b0946b24ad195629e81110e6a0024002810b05e20b9c78d930b1b7a25d4746460384fe006a201c32d08050a56a04938a82231bfc36d82950012044402280010caa1e2430183ec8cab1bfc0048005022204e48f7878b279e2ce2302c04505d6041a301c6ff0db61d348ec82c585e223340844111800a002437f8295148604e48f7874d195e1b0c36280bf05e204442899579058a16fa300c9390b7d0a5629e81390dfe00248f780050e9a1b6c14a84f30a26123400091df23b224e41788107009616fe70f8db2852b0a5436d80050dfe40cc29e85bf0011044636d86ff0e9a476436382f1022116fe28c87890e9a4c2c0008dbd23b2042c9f88aad1622461c1788f2b171e2b7a14ac0050dfe1b6c39c90330a7a1e2400482e70529044637f86db09b640cc3c485192ae218145408111083e004432a957b1e56180452c42958e9a042ca3584f309ea000424686c71b460d9414a86290c5a242229ec1390dfe00248f7800529ca1e2c289865b212a) (ReplayFast.packedGroup 6 0x17d431884a1093e12741bd841f04ca24244f0822b08a50f0618b84cb14790c5e15d874b028e01dc24d84a1093e0c5c28884c90dc21234484927d078224e41e887650f021b9c04f904927450f4649c907906ca004c7e086e687831d2c32f862f252e10543c295a907ea0f047e08854862f127424f82bb028e01dc32f84af0992132c37087a920f21d9c94b929d0bde0f442c4831687a3197c51683d1234628aa1f9d04904450c5e4f08e8e857701dc32f82bb0992132c23784cd0f560c5c0fe837b093e107420c83f30d5e0c7458e831887e7027c32f9177194e47a413281fd03ea0fcc41842bb80ee132426682bb062f128403b927d0cbe132c3d58b39062e43fc173851106750c5e250807724fa197c26587ab0aa90aee4b692ef210e0aea0c3c18718da0c5a117c22f1f350aee7cd86af0575105632d963523f10d1e32d81c7068e09121e8c3d1084a10a451743f98c2221ca0a3c65f00ee0ea49559207028e145494b84cb0f510886110822d0c15051e250865f00ee0ea495583f90a2a1e9c91d814716710fe632f807707524aac47d96470cbe01dc1d492ab015a27c47bf84a1240e0fe4265855120f618021fcc22b0f7a105498693a087e71ab45bb8a750ada27821e8c42d0849085675e8211042a30421bcc37907a204840918be487a32fd40928cb086f330cc683811f1aa10dde1a1838706e908e640f837480ef000403b42338b1227820a3c4130ec501de2508076822302e48c4407787e6132c0a382ff085601dc0888139028e197c11983770a1e24e46d98d1b1c3e046c84a90851cea08d444c8239093e337a1bbcdbd0b3a3a32119cc551272143c6de83f8822304e455681eb15d636f449a811902361d3c2878511022224e4360922b177a2a2c1e88a1d0df21dec4a5407788560fcc09c84cb028e41e432f84c908de1b843b3848d0bde18c41b283770026005c00c806b170e0de455681eb00ee2bac7438233166a02cca9f8e25032e3a3a1bcd15d0b9e06841bc442b87e6051c94b84c908de10ac3a78ec1077e127c2e9863319ce0fbc2418604885711bc39784cb028e04e41f9865f085611940f58aeb06f6278446c811b02160b9c73e4465a2ba15042e7442b88de1cbc265814707e64a5c32f842b175a1472215c83915590fce265814707e604e432f84650dba10ac2878763167110ae32f84cb08de051c09c83f308ca1cbc2ec86dd099a10ac0858b3905da0ea43b180a1082a42a47be943528763c1c55f44658cbe116c232850f014236f457846dd88de1b7428890f31d811b7632f84cb08de1cbc2ec814707e643fc21545d98b9e45748f8854183423dfa215c13908de1cbc1d4865f08564ac4901848d06f61ab44f0922b0bf110ae09c846f0e5e0f3c32f8a6313c20dec3b1883915e10fce83c83a90272197c23792970dc2116c232848d0a1e00ac05083650bb23dac1bd89e12ba1051e00081470996197c28887a8828f2174383874d0272290c265865f08de13340a383f30a2a2eb4372872f121224e47b787ab0dba24ac626923d0a810fce3c2885c828f217452181390f0a31e4266846f0e0e1d34265865f0e4a24247b7814718120fcc04a81970cc210ac62b87c513ee32a242ec4cb10b9290e23781390996197c3d487250e0e242428a865f0f521c1c3a684cd0ec61e147b78854947b197c5b6440f8712103a51ac011162527f604996388d3b444434e49f1833a3d9246ac32311a927be3089018849f062412748658df621924e2c1a722ad0ef61de94dc82fb066c0be43dd8c260f723bfc2f10efd26be3a895c6881f024c20740758d9e01d24d5c70929690de63848378884b28f42128a34934f335471d49999ada336408c8c1092eb532c52f8bd702362fda4a3cccb17250b6e19582da92172b9c73a46058d8e4764302490990b2042a14dc29b135e27c247dc5150f4d0b6e75882da91e7468c49648c791f6080447948a3a47a24aa447c0ab08c5217632f87a88ec70284af347258ec61c943d548598ea2451239cc6db0e7120e6495880b925213ec49a47f98126231a3eec51b0a3e0f1499f47d1911e1572397c6e521891c766438d5d032235ba36ec6e101fa18a497a82d28d873d3c7ab89dc82c7058c63a46c1929218e44a38949128a18449944009815e0022357c25704aa00d234ed1d3030609ec15045658346159232ac6390df2181e91886668b93183c30a89a68b3b248c216892a8acb03240b74563802205247724561933227ba2a8c3ad1f7914f60ae856e89cf023404c8c188857169c2ce898487f3356469081131b710fb6855905a859702440498e24853f0a7c07e8f1a853f3c6c85282a6852b2784749420783e61b8418b41f394ae0c5a087c393071a3a02032c4251249002696d8034800f568c6cb4005801200143a6810f000e01949e591bd0a2614342d1922b0c0e07ca061c2071765019632f80050012043c14a80070e9a000414f80c31fc6194c38282cb07ca011408480650a0e090a1f2c63316210b2e1d6874d002e47643728bad14da139a14fc10f052a0024003865f000201148e3802b048622648ae85070e0a1b946234295800a0a5414f85310a6a0024003804523de4a54088429f853e0a54298850d0012001c08780050c662d440228507021202fc9f880630a6214d483d8001008a47bc3a681111672467c809878723be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37425d1c47109112e7e0158c8c840f081c9854a9389663f7a4e4c59b29ea3d644f748cb896642ba464c6db21a90f4646590d911910ca619483d1139128265498a0897371b3c7ef49e98dda1b2c4f44b998c4237da3e8c60f0fa111862348460870300641c04b938da6275a5c7c6cb29e92e3630e8f909717114431283f4933b186c4ce4b8384b21944a9e4af98cae522a0aec6d91d6a0d8c26a815d090b2be42424249849226ca5c0d51706250dee2a4837a8eeb06dc194877482f307140bc4b7b8dd22dea388c6cb0e212dee2d8873a96f303d49164b778db21cda5b6c16520b12be63198af896cf4a5c1b28ee096c709647f5951727f24cbc41e885696a31b94a704a9384de2a4a59ad4370cc52c4e35d873a95f70d4c37090d095e71c0432b8a958c262a5235ac6e506be0d44a7083670b261ad2573c7010db2495256fc6e1299d1c6e000871a9573071ca834aa98dfa09cc8034a178ca20964a0c49a5934a285a187c30f2b89171e1b185c6953b3f644718910951f37cc8e98dd6829b072c13f814c94af1b1452b490b92163852261c03909852a060c581951bc929e60ef8087180d27ee49c89fa94eb20c40d4942094d71ba4a0e4a639aa6045c7374a5f87424bfc8764a5984ce3e2a52bd0df05f9294e93a84f6943b551c7c54463806200a42314315943a0c524fbc9f71a62366c0908cbe8a9f153c37291d88b8b469c0de92c08b8717142e18034828b0514afa4a2b94562fe2521c4870746443251ec3a721d91c7e73495731c551b1e395871f0d8d28be2fb85ff0d1928b669b8c0702463682515cd27024635fa50eca1d022e044c67f4a1d9a92046c65449f7a24632aa4f8c1951381272e475889111da224c2d08b150d8a547a48cc5a116291f8624187e1297114f6316853c8f6f1b2c9fa45658da609c43db41ef83de159247dc0ad11f5244e072891286930d2496848bb814e22ec9ea491381e232d2070c0ed01c233ba47ec1ef19cd23ee5518a331177436c8f2485d8d721212371c6e3267d08ce2c9823290730cb44804723989635dc3918d72903322ec4c647798c22185447e476d932a244c47f47638cba469a391c5251ae91c5e39187170d8d1cc605391c68d5f00b4aa246ad8d5e1ab429285271b31038e0718cbe8e37554c94a46dd854249143628c648d5f1ab473785291b3505e60bc823e8ba7247c2e989908d5b39dc738852b1b391a0636591608cd717dc11f46698dda48d438944f18d9a1c4a065c0010195118631c846109e117c622d847d8d5e23ea065c0cb0a350dae4e788b913950b6e13882da85371db457987a88197032c2388f8a819724ac06587a703b60a6c28d8e990a3e1044205836b08fa502412986e91d32040c082881921a24a4c1f3950288fb076c9e588391f8e45a4578429b81961e9c1b5829b12950dae3568e68862f2004368892c8537032c3d3851b0e9e147c1e2847d062e576c208829b1e0206f481f92d1090d0c5e41c8915126e48a4195833d10b9076e3b195da819724ac28d83170e62076c74c836b0e9e398c6ca852b01de13d428f8e691cbe15041fd843f0816104c343868105e6506c72c8c291c1e399c7298bb70716065c065436b83b60c5c28d825304f23a64398874f24da13d428f864f163a0dacaed87a50cd21c6c38089190be219f49d181a32a06107c9498f67227117c6327868d0bee1884792831f126e24d4497919b12590dae0ed851b0a3e193c3988317087e1114225836b0f4a3a4449384b312650dae74c84f504a609e43a7836b0b621cfc150866b028a2d8a2d8c2c90be10dae129926d1d324f2c58e84f50d0e1a0433d871b2a06530c48c91d306d62402129cab11269076e39883170cbe252c7318d950dba03bc295870d1cbe39a434386811c1e399c04a839904a6147c70781970e1a197c21f841327aa2edc80f85b103b61de42ab8f1d1ba5252e48a88f5060a24d248cd489054123ee7318d950a56397a439c6b10d721cda420d5d30e6d113e22a844f00691cc64398763107210fc28f467580624ff2334c7310cd219d42e082a10c160514ad646af8d5e149c2948e5c8b5f13cc9ae43178a360c5c7c9851e84a7065c1298807108216bc2b893d123d639620dfc1bf00350c5e28d831710e61f743a784f527f20a6e19e829b1cf521ce28d847126ba1e9242ece790a4e368218bc3171073248c27f8934862f146c3a783170a3e1ef621f93ab28ce17fc0f394188ec73a2c6da85251b650c5e28d83bf0c4e1d3c3d2851f0c9e10fc9d594672456079c18b841e8e4b1b6c88246f58e9e3e8a373d177112d1b763d28e68862f3a5c2dc83168d831b4475346af9b2614946c846ad9cca149c6cb45418cde1502302c5f50bfa1a3a20ac64f087e105481a4425884a28922ecc915040224ca2e9c201132916de10089188b6b546c75545898f565682026c0a1009915b632694188aa31554209851c8a8319ec30544cd836a1eda232c4650b6d120e241811b023230c2241cd03023a2f8a232c4650236044c6a64465995a045c6814453875a0ea4348442b8dda1b3c8ac82bd22491096aa589ec882b4e8c20f43d19fb24e521e0c25b04ba00d212fc25f04c200d21bdc7450dea42b47e143178c4a531a15dc5b51d8d051e00894f080ef000403b865f028e0aec18b84cb08de1b8493e850f078241e43b384650bde) (ReplayFast.packedGroup 6 0x1bfc3cf864d0c4a1b6c09e4d65a9da24d26b1c4d50a89357e265933897cb196c3c54a4d857a43d215ac0cf056923960678be4904b13ec13981b711ca1a6427d81011d4a3f3c46b88250eb221ec2ee8fcc8e771cec39f86c914993576267800494db142c5364d5b819e414a5b0c10b0aa904f65b0813d015258525b0cf230a722d843444d1ba076346a5c6c743171902f605e80da9ab311bc3708b589aaf100440e958c9aab126c0024cdf8e06337a6a9c6cb0dda53126a7c6ed12324a9a58ac5a10dda454c13c831f162a4a9a487c4fb121d35263c6916c809f438c02780828bcb46ec2f295b69a8b1c0c36d846f1fdd17b62a385a10bd934ee37f878d29c930d630e875a91e748142638c35126e13542999079240a12bc49888f312650f9e62689630de2264a0dfc1c3037d0f861f383e10c1534de01590a8933b18744ce4d35901e0ad2699c453180934c6374940698fb189c63e4c3fa8c257d461f4d2f942e32cc8268fea856b1bcc15a404f809e182a695cb2f067d1f9619387e497eb003c84f44d18172403484f84d090d302848424433886621a2000c00117e92f160008bc48c930004324466d800219b25ddc00117752f2e0008bca97db00045f64bf180022fc25dbc001176d2de60008b7896c700045b146c780021b1a53ac00114e929ae0008a6a9a530004ac347bd80021ef247dc00111f51c5e0008716882b000420a4a33800228ca45dc0011175150600085408deb000437a4d2780024a1a691c00129d1061e00081868443000411049098002242242cc00110b1346e000922c87cb00041f243ed80020fb2418c00110612e260008b88988f00046234d0f8002368a685c0012369342600092be916300044584d058002426a114c00104512aee0008aba99ff0004a284aa380022a8a560c00115812cbe0008b2e99fb00049374cf78002542a026c00100992d660008b5899db0004ae44ce9800256a24d7c001135d337e000947e99bb00048a04cd580023df2668c001298533360009260999700049bf4cc580025302661c0011e0132fe00094be997b00049144cbb80023bfa659c00127f132b60009408846f000411b4cab80024eaa58ec001163932a600093128813000420442238002088a653c0012645328e0009368852f000414b4ca1800249fa64ec00122bd02f600080bc993700049154c998002462a64bc00123ed324600091e48eff00043bf4c8f8002416a466c001119932360008eba990f00047a94c7d80023c32588c0011621182e000860a98f31844a994427884e4052522c6e904f2291263bc62524f531d61a1837498e33f0c37b895a97b7036c06c800f005201f2589d37928411bee5ed82fc8623194418846a796260bf2321c0010a121c0c81e8a8915764d1c25644038c860dbc20180cf02e61a9c37d4c6d823a33a2162c0010e9a0b12635c9332a962452633c3310eed318e3138c6298cb18843464c63a1c22d747b84c619f1e2ce262dcf7b12010fce7cd8001013e0fca62bc26528b61b9a629d0f3167131460cb92c2934356d448a42498aaa25b42c341a1849226820a5c1a1029531363768dee9897195c81f4c498dda1c4a5eac6390c8a2542589c6b3162528b618f8a2c8b7b46742de4565860615923bac6470ee90ca63238328865f09bc1974b09a9fa2c22447c539111d27c6ab38bd48e4b09cca0641e388e61c920bcc65702f105160f181448d3f13f47a88fa50d2a0ecc34f94c909d1218e13c8cba865f0cbc74246fb8df6218a4a7c38b129d03b607689f090a71874429423984721eba622c3d30875310e059901c93d7165c58a48f793d623dc1828986987f487c1504c35800a24c2618c0b101ad30b63c9924e984712a406c4c1b8f721fdc5574c15800a288a608cb5d1e491da63118768981343244a54c058c9a2f5a517d25d17ad1606a9c8581269e28ba5e2c4ab094e2c724e4ce750a5639e233cc6cb139119b63368678855b104c22d42ab85560ab45e24bed9bd62fb2601c6210c4a4774968869098034f441c183a1145d2f562fb8bd497ff03f42d182d297eb1d3c7814a81950233f2516ca2d023a045c5fa46498ea20bcc3244aa5808a2a925e8cc5302322f425f9cd8b03fe36ac7a2816a97e3182c5608c8e97df1884a0f4bed8a363e1c28f4bdf97be048408d8d2697bf32d408b8ca0827f302409f8cb297b7438c42a405380a613d40844947819e251a126cbdb17be093465b4a319bf228c46834be7983635f25f0ce691cca14947304bdf8236045c6514bdb9b1e33dc0898d4497af1a44907868e911f10444474bd5829216f25e9c01102cd244e348864b0ba9038e3708bad2bb1038648980e101c6361a2c0ca2f0b0254e25e7c07700092f3628c93a50a392f2ea5b83bb1ece105242ec6ab10b90dfe787837e948b11e417e45598ab229125e3c6f9126d2f161588dec94f328a415e89d883bf077c53c8ba484074a8c1014215842a38546f28217183116f62de817a978717dc80145bd8b7a060a510c19914412f062c29610977b11bc2464bbb814e3d8a1fad21307ea3fa417e4bb78ea252ea5d4c6d70e063fba4d4c9a91449080e0de8ba9040507b60f6946e976718c4317941a975b00047904a5f94be161444c4ba9a29a3cbc11d491381de244a2b1c1430ac527ee0cf8f30927b27ec49e4ad981162b625d3cc91051a)) (q (ReplayFast.packedGroup 6 0x10546558cfd039a072c1728f291fc62f2a0e5c74d1956072c4f88fa90742193466a90350c4a32043828a331795320613c86e90e9a41445948c3e98331d3437f8793204e146481790510829304e17888cc97e3193430546078c72181a5f7ccd91bf6124c6ff4bc183d21f725d7cecd0ee52e063768f3a96fb1bdc8744b65842600f255bc6c726592a464f78ab715212d8e31d953696bf1bfc3c6916e965711dc3a787031e69180e05f8603020d2ca62d994708e8f22e43a383b303663cf243ac9231266249c43a8928846308c487c4b258dd24ec47f74a9d836a0c1454e82d8935326a449d4b238c66326256ed217193929565b28922807f00fc49a4a4d8c9a32ea4efc6471e9900fe01f8906939319140398d56937f13fc83f88df11ae238440e8e9f13471ecc7ca47e98ce6362a3b5c87911da26fc27446e3a68a2df456e45518202450c7f290e689ef287c15e89d2899306540cc8664893b57840f44313926e24a42478914850727246d042339b42268c6a8423186be06fa0f4c3c905061d2c37095d9175a1284189823303d20cec09c865f2466188c28e874b10aa1194560823125be519c451423190aa08c45c043c98dc2442411986e10996570c141874b0dc22eb403b923303d22952141c6e12bb2132c7d882338dc2442437094cf0a2a0f243b5878d062659649548d590e0e07a4237849d09924ee4370876b0f1a1dbc2f792a92192533c3a5823305061232119c45b255248cc90c8233127239ca255cd711826045469e4425864627b21e4c6e107910ba65e7893083d307a437082e90793533c4988bcf22110ba676287850ed50b8e4838a4d126507a6189846f0dc21d2c1718fef175a12ac9cb82ff125604e40f482fd05d21d942a881da85d30cfc09c851d165e2b041dd923d18ed07a609c892b0a3a0b940e3883903d21ab2171c2e30dc22b8c7d842e384fe0a04189851d08de0ba41718ae302721fa43d48f8b0942161a189c46f0dc21d2c76184f70796038c5de8fc526420c4c140827f19090c4e89a846f09ee0f243a583cb0dc23b0c28185111f161b8c07193b1177a3f149908077093a12842fe8ae30c121d943a58139084a540419d831310aa2d8c5f8493b84ca00f23f4c74b0c463372252cca7094a44523e3c6e11f611f1626580048b8b144400244e78f1e3ce226fc6e500360d7c5f74441a3ea031a21ac0b32a7d063611a8143217100f601e818d1af50e061d08bc10b0a0e021e9c413009907e60ff8d8b1b5617120c6c139031a07e471480eb190107e60c685350f8a35ea0c6c18d0f8e07e464042bf875643b20fcc18d03f233941e980f50a4614e47128395057e34fc9a592fc857f14e471281f919ca0f4cadf82bf0a1211021e9c3d3278a34fc21a818c88834e4c273443583f20d6467243e988de290a15fc1f919ca592424880f3017238ac291853927021424712939316be277c1e783d7057d0b0e3f482c309bd0f4e0c68e0d07a62ebc29187df10e24efc71687db0fe607e467280f3014610d422083ab200243b40c281a71bca370c14692f725d246842ab8e1b03a20fa49ec444183f2339407985230fbe21c47128395269612f221ac3d3175e2cac29c8e251936139a1e9c3d3007a14e46bd43d38fbe21c43ed87cb095e38ac0fc8ce50a4638942a2839507ae03cc25e8f5b0922385a1acc0b921dd07e60c68c81086a34fc71580df016e14e47128523018e1f6c3e585351c520e5480e8491092638742208e1b07a63d6c5d780a326e2139c0fc835888834bb408f8c18886b14e47128435183238ac64080df0166110221ac5391c4a148c5958c9b27262ebc1fd82cb1902037c0598ab31c3a0e2471583d7086a527406347c78a6a38a2220c43b175e07e4771443ba39a4df215fd34d175d063601e8d7a80fb102c2f9405b8dd22aea01fc303122900f6096807d12764e1c9e58e251ad6012c59184410f8a2ca45928e2b26ce405415f8133031a2ebc3f387eb07ae1f1c42d92e700b610d421d8615007e00f4a41863b1ee906360c9818d1b864a646f242bf80fa04b415f93869ad70e541c4838f1c52387470d8d69883612742f9407d93b638a403e85271c5501f64ed8e2900fa12442548e1d1ad60e2c3e28d69254935ae04b808f011238945d792d9183135a64ed807d092248447144ca987164bf203ec07d01b52f4e1a291c880fb276c714800f016202e469f8115022e306470a8b2300fa104c712852b17a649c406c8c811c5200a403d823515024c3a5e9ce29072a32040588bd280fb02e469f811518323204058800f13b638a403e802901423894295839501b22f4e248901c9647021404b807d082638923e2c0e719010afe5958c9a83f307e429c8e2483f300bc29180f301f603e406e80a31c5232041ca84e71c1a33943e28dc303f21f6c3ef8faf10e20afc88c41f99646465c1428e111dd207e45e947c58166478c146924a86b3037c05987c5018e06143ed87df1dee4c9441b88711c5a386c1ac85a520351f062a387c08f9f391c72687cf17692cd631e859b166a3b4a1b5c36b139931de06682e72889190e26785af0f3e0ce436d846f0c861b6c267886a946718941dd864f206a32a451992948b5f16bc26a87bd88de4d722d7c6250f3e114463b8e97067216bc3de8b0c8b5f04f429083bf267e04f426a85af0a4104f63cf84511ac6) (ReplayFast.packedGroup 6 0x1f143de41f38db60ec4283892909fa4d5485384e883c307840b38991124a0ec431d80650c26197c0f98901041a257c167884f103a21347b988490f62221c45990670cc6199c4b58507143213fc296852f0ebe0f7c21784b50962077462842cf8cb60ec431d83ff08020d9c1b789850e0a2a542c8881110f2221c46f817120ce1bf44b58507143213fc83f80cf0a5e1a6c08e82b6841b26441e7850b0a22116c50c8dbd12d657048328785109e2214779852e83e707cc4af850b0a2228644b5904120ca213a0f9c743076218ec30981f3130a22b41b783ff10a221347a188b30c82083433341f38e860ec431d86130e0a194c54a887911be419c4b584710a0e286427f907f208229a43648697109e275c77582cf036e485a0f0c167126a24941d8863b00ca184c36581e1050613fc88e90690cf2237c25c884b103a229c9cf83ff118231d441f8aae83c30194492892b076218ec30985070a16078446f88d7103a229c7ce83ff0cc60d9c2c9859b2962256c833896683c31b2cadd892883ab24d40b3c6e103c2249403281f3060218ec29f8353177a07cc0b381e1124a075449583011536249a0eac7912615059e3b7893303e61dbc49280650aea1dd43a292a90dc257141d8863b0c2624b40b388f50d9a16842f681d50fa11dd65d2930a8aeb1dbc3e381f38dc205da0f0c76f126505de3b7892500ca05dc49482ff02ce24cc1d883cf0eea1e44285876720f2249c318892d0aea11a447a85a1125e1c147f1831f03c20c34840891483c30bfc48381f303c2316a3bac65f125621d438383c908de24220bbc065124a1dbc17f816712660f3c32f850708b624ac5e785110272249c0ed84b30eca1e143c0877d1b5a298c27988591a1d059e49989370dda0ec431d86132ad6181c47682470eea212c40e88a7041610041ff8b312a6601bc1b3892d0b26166c2d486291e960f74497803927b605e4402817718d60744aab81668edf249431d80650dae22ac3b3876f2baa1e34495893718ca49a41b38b5f0a39319640e8c6496bf184c5af8593203232064598c5f9d3e3e325afc2ff0dae1d2c1d8861316be249c37b920b0c0e1dd457c892e8eeb2efc480830f0eea24525afc70309964ce423b8abb0959083e107890091572d7c62f88aa98cb23b47c64c5f8c521b5c26a879b079e27c25afc629079e1e3409a8c5f1aba2d7c2a283ab1439317e1e7865f08b624ac1e6c78d026a0f345e781da98ab03642aa4ba58f2224da5cbcb97170a04645d24c3f8cb233524f4cf9910c5268e3078918910713fc4f4842d0c2618e444188b30a5a14bc3338663073203bc04a819722e122f645988bd1d3e21344d14c19924a0dbc4974bcd84b206f4a6f491388a216bc489953c801b00349714bcb817a2dee88a91fa95ff11d41408fee95df5184a194ae990f223b47b084ea8acf159c3b54a458b82319248bc90515ba245a4f8caff091121065bd80311081233e256857f25e1108e21188cf1d9614b2141c6cb096641a20f2c0ff025a04540f281171866445420982829397445406d80d9168a122424380170062442a0f4c511021607a21bdc46906f50b6e16d891491572b8c28f481b8dc223cc5d1468b866a49d21f6c0a107d916f661c918d01aa425462a456789f20ecc2168ae8879b1e341e643bd8c9a0ef2245c64d18f90f0e32882790dd2071c3a8862718fa09649ee94011f0a0f0c1a791bd1fde4b8411f4455a1c256f2227c45717ad105607b8b3a87eb3b0c082928b0c050f6e37489ca85b309cc16c43bda8b61ba43a68627027a332c6318c4685cb3db464b4299885a424c1ed41cb877e470456984630b8d052e0779170827b1d3409e87970f0a1df458e862524ea052c93a90df089d052e58e864d0e9a0ef4522413d8396193409e843f08a2052c172878719762c7423785188297072c09e8451274a40ac2a98415124d04f60e5830b0c9a18943a6868f0d1206ac09e80a904c62ae419a917f1b8a32ac7f19393220e052c122413d84f21ba43a6848b175a122c0e5830b24ee09e409e84550c9a189434781cb0e9a40ac7f18298827b19343128689075a1a3c0d5874d19d204f49a885bd1fc617541fa83f10ace2afa2dec74d07e21e1c0d7448b84f216f40e585450c4a19343a6848b05ca154c305448b8c4a1934347868903561ba48158aef1fc61ae4567848a8533189467485531796182c5db82988b7b1d343838c9c88ab19343a682e51976113e6558518839709e437486250c9a1d340e58455089d072e32682790dd218943a681cb08ab1c1c6828b59227a0ef623d8ccb0211072e326953d206a1894345868f075611542de81cb15de3f8c8bd88ab0d7247f458f9319077a2b345e641cb84f21ba43a681cb0f0e3fba0e5c64d2a7a40d4312868b0d1e0eac22a85bd24da072a2dec2790dd21d3437f8b1d16f62eb49368518889f09e4a5986e90c4a113c2d786ff0b762c742a9869d24da3062227c2792966193431289f11036516c17d85bd28c230fc304921f16520a840d18263089e4a249ab868893e327c43a6864d0c4a503c66586e90f0e311a4f8d02b04f252cc870827928c2487c78d44158e9a1934312860b039a12441728bb71fc610547948bcb0531105632684912a7a40d462f4299839a3ca414c845118bd0a663128689053206ac56741cb8c4a1d3428c8553206a))) (q (q (ReplayFast.packedGroup 6 0x2b6c07990011daa06140d18b4b15ee007c5a3820d11421fc40ab8a96803f03cc524801f01ae4cac6518b4c803b00e402d8b2d003a2a5c0688b47082a4c240c281a31586080457b40d18072034449580f78a6e2d3200ec03900b62cb41d1801f168e0074068c5271691007e05680f7082a3b545ec818503462d2c585801f15ed016e0d4820e803b00e4248801d01d20e645a58ed501a2016a074c0210979016e1c59267168100762578039152e1244524886f10ce1fd441a881f041a2d2c76a8685003a00941c5815716822bdc1a2840d26224c741f0401d952e04b401c854b0a9206ac1ba801d011e2d040ab8a5d068a4cc457b403981d200e402d849115b62d0c5a3852b072a025c0d5cb4715b6008480b405b81d22b6c02d8a7b01b63e3c0078ac314e60a6202dc0db15b602e408a8ac2807303a456d805b165a2d0c010854d0a9603dc1d282cf169606ac0fe8fb514f6029452e80390942035c058800d152d0b3e07b8097004215342a58199072e0b3c57b81a3006a440c0528a7b14ba487401c81f318621eb2167c19903e64c245618a9704030b540ab40e980b62cb41678b47074a17ec8028201169628840d18b0b15ee445400fc5490a8e03a40f9801f10890b3e05480f300b62cb45a180210a9a15241ca82cf17b200d4585818503562d2c106889f110220d401387c30f7602340ba8a5d14f6082c96a42cf872a03cc2a58549074e0e6c5a58b41041a227c40f934b06e90a6608b8b3c80b703d444b8a4900b5083e1d180ad16a9055e2a68547051a055a106c5490a8e1c3c0cc83990b5908262a5854706ad08060ce900483e7128c5a0802101d20e3442340e98a96152424884a316820e341ba402180422b6c0738a96804300841ac8aab01be2a5a010c021165a03a454b4021958629242a6854b152e03ac05a8b4703e6008444f87ad008200ec53d8c9b14b907ce06f8aab01d62d1c52480238dd21292010c2d11696008c01085490a8e08242d641d5a6f209aa0e9c01725f105e636d8abb2079059e5158117023a2faa0b1c27902f623349f84131a96618945414071a1922f3caa44065977e24c202bc63b0d961844032893700e22ac4ad988df103a229c33185930b36015c4974071876a18ec36586110ea6012432f892311ea01c433188b50f6253d4ad984fb05fe24ac4a58279296624045df82650d4200f429b8b1a80e3164c2d0922680cb012403280710b261684897892c825f332c62340718dd218ec36586110cc622dc45a87b129ea56cc27d82ff124624ac75b892d0a7e0d4c03886f12a9e249a038c89110761ba4a8f86c51905019631d861100ca198c45b889127be241a032c5930b4248ba02bc3b52a110126492816703aa012449a8131126d01260b38935025e24cc0f980570092058c47487b115623a8a024c05703e604bc492863b00ca0124038892f0dda184c2cd953311663a7ca6d40718e9e124437482850e1244ec55089172432214c463404980ae07cc37686cb08e2059c0ea812f124a0ec431d80650c260f3c0b188ed11d623a440e88a711221ec463c8667223a3a8c2cd85a90b4e091c17f80490402074c5988e9902f203fc4ac80710419074e2db88c703ba074c5838a670a6e29820bcc2791d323e6408189c9120210040378179190908063858b1d11ed058eab5892480af07cc492806500ae1b2c4df86ed076218ec3098163124e417c30388ed11d62074453889107fe10045988c79071a022c2c985a9225e080448d945b01fe0836213939082c71b2c4df956b11da229c5988c790b2644bc281897080af07cc492863b0c26058c02b932882c724940f986cb137e24aa02bc2ff03a207cc3768925076218ec03286130a0655ac30388ed11d6091c425881d114e22441ff8401166231e41b3838d0116164c2cd81630606015c4ac8b9b096e27246284057879e1b9431693ef07ba015c8a7926b1b163de42c64163879e243410086e50c5a058c9f7890507ba015c5f941f383aa24da097c1d5025e24da0f0cb1d067504be571812e82633afc494412f82ce24d40328925025e04c437583b10c763e94476881d07fe1c0460c89268263249c75f84d520be482c476813117fa259a098c8a718f2164c31d83b1103a0ffc1b390cd13922402097c1d502ce24941d8863b00ca04bc09884af099607840f9895720be482c4e488ed12e62bcc48041f389fe2ebc34a906883c31d0c1d8863b0c2625dc545896308460784834852d1d9226241b38697110e164c38090cd11522074453820e82630754098893683c30ec431d861307fe2a44427884d0b2621243d888b314e20f7c4ea875f0cce0d4c4c081dd1d8e23fa098c12f124a0ec431d80650262417c90588ed103a229c1ff8c7906ce164c0f0897313921c04866890083c3184c37b860720be23b44538c79032e0ec431d881d0802022c1ff8369109623a43d884ff175e275453884b5183504c6493812f0db611bc5fe892502ce3afc1d88613079e36f44b282991106212c74f88df149504be0b381d5124a01944ca892b025e059c1e78dbd17fa0754265851e825f1c341d8863b0c2622f44e4924d0cce24042c981970df23e341988baf11da3ae41cc881d026204bc1ff917106ce482c57c898683ab07540f087c5124a0194309820d228e164ca3d88b51ee621240f9420d83c21f145fe81e10a32) (ReplayFast.packedGroup 6 0x276c0348021004e2ee404996051cc1009e010806901e62d3c0748c9b0a7230ac0468e60804339940108bb901d6351c64a80b5012238d407880271cb60e2c90a8195032201047088dd71cae07bc2ab8440804f03ac6a380b500d2028c0488e3501e203cc0139215030a066477b8e6a8043024471a8e6501e203ac6a3806901e600ec72d80272702005c0588c952392398401083d51cae010490a403b812238d473280f1071600ec7d787db01d6351c8e58c94807703ac6a3803b012238d403480f3032a06640208e111cd6039476a8e6081d70d6403440e9925641bc5f04091812230ac03480e91caa048c1ac8d4681d322c40158efc812301a45a7809d19361a0c5dc8e690a7214d464a8e611cca0f5c075809100421424b248d4681cb378c72b409180d22fd4a6a40699b2e02444ed80691cc90246048927101d2396c0778e65004e365c02d80e481df03a472d91ef1a8e0e7c0488d97022a403c0e98c2a81d3276c732838b1b2e024402d927101c9010671a8191008103967328c951b2e03bc80a8e351b2e03bc09982c3148101060208dd681370f3c0778433097902462508e650952396c6cb805b00d239941c58d9701de124480b40698a4e39a202dc097011e02247308bb925b230aa013c39500724724730400381ca124c72b8e6b071a01a4708805b155e12fc419882f103e0ddc00185710ae6167c1fd8df30122009a02dce6b1cae124c07280691c2212bc1a1838d0136207c43384c129a616943d7808f00b6365a04dc0691c220e341bb80030ae215cc2cb859907f637cc8b88091a5d6021c6154069871a02440cb87b90f5e45c43fb881f155e165c1bb405b81ca395c8d9852306aa0f647344043a30a0744021809b169e01a40f381f71bae10248c88d11041609641138e6b16e60dc46f98e571cb605040aa91c32449010671a8b4f031606540cc8df31c2239aca92935f045100e61c583911cb60d1472b40218ff2472a00fc0fd0b62138200ec62b0dca0d8c947907b07760fdc7db91ab014e0eac01a85d709b6121a006c00d003a03d409c8ada803b03dc006cb49001a2b6c5a1852900722d1c49585331699003654b8039168e0074555801f158602dc010854d0a9600340208a7b0a6a4cf200fc039168e007c52e805b098e47b200fc039168e007c59f8b49003a2aac54b80b301f60e945a180210a9a1524049843b018e29ec3ea809d25021f0c01a820b030a05d490a8b0b072e28f45a5405b80722d1c00f8b3f09020e945a1802114924d8464d934d271a061453d835b011a016c5a08389108e03a202dc3a5164606fc05f91e0807300e456d93eb169900e65a183950a560074555805b023229ec01c802110e212f201cc01f167e0074555849109264bb45a0401f803e152c2a38357029200e456d414982922d0c07ac01d01ea2aaa0a4c01f0a96151c63f40f58226046456193cb14f503a62a5854907fa0dca02dc01d15560084089811902362b0c53d8b3d147e2c5c04a80270312065c0c78b0b1696063457b4039803a2aac1c8838f07262d1c5a18b4b01f602ac15f91b116160abc596401f905e1f7c00e8aab23ae2a5a00ec01f01e6007459f85491846463c4ed8b4109222d1c1c58c75107e082200fcadb152e007459f8549003e2d1c1c88209106620bc40f87df262a4fa456180b11f1e499c2488c751681007e54b801d167e00842a3900f222a128c05884411681007600f8b4301d2007456d852b0071007602d8ac3152e007458b8a4901e6463c8778017002a003c05d80f5169605240ab8b2d158e1fcc9e387db034503d68c7849101e6007458b801f1686152c2a48547032e0e5c33085ab113e207c1ba8c23168103a600f8b43003a2c5c2a4854701d203cc8c790ef017603d444587f302ae2d2c0cb83970cc216aa0abc00f002a005c54b8a4902922cb4563819502ae4f1c57b40f581d243bc05d800f002a005c8c780f300b62b0c54b8a490fb603d45a58149165a2b1c9e381a3a6022bda0a4c47b0d8e2adc53e82970e124d5a07ac86d01d2463c248801d162e007c5a180990042065c1cb81f3097a2d1a074c01d162e008456d80e90fd60a8a074c9db10862a5c56d801f1686007458b80210a9615245a3839501d22d040d183752cba2cb2074c01f16862d1c1ca87f31116216c02d8a97003a2c5c04c8a4901d212442f98b4529fa49c41fd8b2d0872065410681570cbe2d345a58af70e2e4742074cb47152e4bf4561405b803a2c5c00f8b43013200841ac90a123de3e3c56d8b2d168e12442958195072a1efc074401f803e00e64ed8b46803f0e8c00e8b170042016c56d801f152e052407a8b2d0072068e0ca80950716068c7d784910fb6036c05893e88347152c2a4838b0471052656d8035201a0284561811514f503461a2840d24364d4c2c281490696182a01ccbd31681007e0c2802f0056016c56d83a3003a2c5c2a6854b201a034c06c8ac3001e02c42488a97003e2cb44f28f0716962c2c1cc80391e3229ec02087ac80b70e8c00e8b17004215342a580f320020d6405581851586463c8778491001e02c400f8b2d13ca3c1c5a58b0b073200e453d808b00823cca01cc54d16421fec5a0401f952e003c2a48547003e2d2c0d382bf15ee2c2c14685e90416084c03d8a7a803f2a5c561820d11421f5c9e2401d80720e8c02d8b2d003a)) (q (ReplayFast.packedGroup 6 0x3fbc00081390a3e1ea432e84110e3220e43564077926e431c03b80fb0dd624b431c82ff011f014449a40778c72431c17f86151256023c0648077090e0d4c5728932819318e44938c4d0ffa23ac448805115322642047c97f265225f203ed2970dc20fd466f87a880a31864360401f8a22141c495801f120e014403e86e1011e0324002895d000a041c4c640c98a261444283892b003e241c02890c700fa1b24370808f0192121a083ceb311ba22440aa8a2481930d4c1b085f3217a032446f81071d56223444a8eb312c2261c4aa89910d522632083c95912fa25344bd88cb12f103261a9889311363aac4ac835306c217cc75590bd129a25ec4f088db12f1023e03e86e10d92431c00f89071d8603fcaf18a4d06a60d6c0d88acd122a158413882df10463f6444988e31d5630d44bf407d803e141c76180c90c4a578c047864d149a0d6c56685610636343c5d1877d00f90326028818b0a22431c23885070a262e8c7e2834d1c160682028c01f120e141c28885131d8603fc3a792730db6072c37f80fb0496041c0288a4d030a25ec4c6891d0c3206d42b2401f8a0e144c76180ff0e9e1ba40c6801f24e6072c37f88cd0496485c90c8191103225ea00fc6e908e2123428890c7031a3b0c7c785070a260d842f981990486168c00f80c90342023c0ba41a192a225744bd90bd2772033c4c189f91a2906663748ba283231894326813d012d0636374818b8a2206160028ba282ef0d4c1dd86591f6e22ec1fb4175863204f418e41318c9a04c20abc8dd112205562598b9a80af10a402b4149836a0c140808edd121e0b7c43d869b11c21d820a0c10122fa3b7446b8f9d121d04d619282730df21792099c6f708d2435c46b875f0bb6177485a40618c661ba47c2806103864d92030c6331f0a0814030935a823f46dc0308ece81f70fd446640f9aad63d5c46040f7877e171c26d908e81eb1bfc5bb40f38b224fdc2c540ef84420992074c139288623cc50e40b5a97a248c07495230dd205dc8f382ff061a23d448a81b5016a209c49b40b58a1a02d2074c6e90ece188c49840b581d21ba43b386232a460c34a5e874b125603cc37f8135016a2f3c1e68c3d157603ba05ac6e90ece188ca91830d297a479c4a1891d11f248cc05a88cd12d103ce37487670c4624c4a91830d05fe479c49b88f501e3544448a40e9aa460c3463586e90ece188c09c892b2a460c34a5e874b01d2145422d81db179e48cc5d640e9827224ac07480ef05d2076a077c45b055a144c5b040eb84ca019401e40e981b244547e381da81cb02043278c8e81bf1ba442040d18a1607a2063c749155102ee0d08a0a816b0c8c2a840b3864a3f82051c5371859027633e871a812f04346914041883a010204ac6cf0525024e0e8825281231d4457f408f8c46139a044c1fb08c9021e0df9530810b18242c04069866a0d1a02dca45145d013623986b48083027c5c4403b8d7e342201cc4d92021009e76a8b3b0e7d00961558a3080430d6417b828121dd001e06980d908f602ec5ac40038006001c02d8d96800f000c0428b4f000e30ac0468087011639845dc8e110a7200840128f97111d009645d8aa303ce3242010c67319da0f8c47d4007969e326c0018b4f1772024c73084130a723e5c02640038006008400380250a4604e2001c0250a4600ec0138e5b000604e474d4003807639940108cfb0a462d3c20991bd07a62ee41d183ab0005009e0128523169e009c1ce83d2804f009401d8be0804b009401d8e65004233ec64a80b3169e40741ca839107320e2c01c8e611cae39ac72d921b081a03446f982b1055e395471a83ed2362001a012c03b1cca008467d8c950166037c24884931cb6031c3ed8025261e4ba40208e60804b008467d8c950166037c06387df10e21f6c42d803b1cca124c72d8491169e0094262870d004e365c0348e3529a606540c583a11c2237cc20b838114be087c3364069804a061407c80691cd6065c2d48e11015246cc99285391cae39846228e6880d303e40108cfb192a02cc06f91b1074239848a4930518562ee421d8e68804f04b401d8e65004233ec2498e5b000e044c08d841b1a8e39540139094807701f40448d970076008467d8c95000e044c08d8d471caa28fc01e808f086a02246cb802119f6044c6a380691cc2001c1c4838f1cb635a472b408f8312063c6f992991bad022629a807d8272023c044807d1cc2008467d8c950166037c6cb8007239e425401e841b018e396c3ed8aa70312063c547408f804233ec6a3808f0226365a047cd47011201f473080fb004233ec64a80b301be047c61592df231a3cb45938bb9083600f471a80931cb60654b074089804233ec04480fb0122351c08f808e8123022407d92af177239a40108cfb192a02cc06f80c70fb620dc03e8e61012603ec21d8c2b013a2acc72d83892306485472b8185074a00d2047d33b1855022603e8e610042001c0108cfb192a365c04b820b0166037c06387db0fae046c40487e71caa04cc1158235007a37cc0c4953f0862094203ed6471b2e01f46a38021022633ea03ed64700d34f2c0108006804f25b411a80270079010e04792532665010603e8e568077025c7308095011e022401d8e11177230ac21e804280772d3c04a808f011238445dc8c2b265e46441f183eb0445009e0c48df28043) (q (ReplayFast.packedGroup 6 0x1d440ee8ca104f20bec79280ab16ba0cfc30593cb0312066c0a18d3083c71d440ee867b0d0e19bc13c8f25038602ac1f681e308ae066cb0e41e38cf61ba4b1041dd834a09e437491fb08f1070e13c86e903ba11e438481c70382070c01480ab034a2c7c85b945f2bbe4d5c43541ddaaa209e417d81c3005e02ac3a88d310286077432893cb047e19fc9d98ca11996573c27a851d1ed634b20eec6511efe54344348685047d050e13c82fb1e4a1ba43a88225028620f4a73870902d2092c1e141c381561ba433d85372c4102ae05582c9163d02ae05582c7163d02ae13c87511a8a115c13c86e90ea202ac01a84450a3249b47f786ff0a3d02ae0d282790dd21d44055844b0a3249b40e18fee834b09e4374875107523c6c15380fd1fe6069401a84570896077439087350e663fbcaef82fb09e62eb428c41dd84f20a7a0cdc19f03360a820d4c1a91e09076618c800283a708ec10a8900839728b411941c38dfe032a0dfc0e3192506c612f9418829718441da863b13de10a45b1954d08020ffc296852f032e022c1c6814a8357295c58e41a388de2d620d0c3b309f210b4a51876a832312bc57d418da7364d720c4c5ef0cd506169498bf2828f0d2424341078092248a077c1a904ba038c47384dc81cf34846dc8af1023628fc73d40b18e9a2fc204fc4e300ed002e74c800b013e28fc0a3400b81ce3a640818ab505e2002c0c280b1035249b4077818904d6041c8d241898cfa3482077c053156a2c440c680ee830b002c74c82f102062ad4029818903e233dc1108185031b19c46904189989e33e466782a7051e241a0c2c0b11d32041408191770dce487c19f86ff10c505561cb9098810f01cc492400b8016338c04388f48017002c74c82f1156a02c493682cd020f349c690400ba3ce3a64082810310c62dbc083800b125a24d463186d10f0e06120a3ccf91d32338c55a8c9b172a077417988f515da18fc498892300924f2c282859d1a2d027e74c8cf9156a027c67180e719362e540ee88f521c24a4c0fc8d3717e5027e04f80e7820e1f8204fce991a06027c8428513018b0cc449b40b199e233e46278b1f0d6d021e67c81dd172a3a6427180772835002e319800b280233e40668cc117c6120c62780e7010e05541428291031a33c2005ccc1090603340858c4f01ce064408583bf028e51ac3198cf919c62f8c0e88ab519ae06242618213049e27045ca8901100e200c291804500c62dd465e81bd197e3be466687d90a3e180c0588c4f053a0dfc4f180c50922344c678828515b20e1c00581a52576343468f8b2b1d5106465428cc3066d063631980cd1982120c55a82f3040a018c0c6856313f620f41548cff05760b320c6c0cd1982120c1798ce317c6074455a8cd70312084c4e089010a4631cc65e823f0a3a18cc66081d11e5e335c0c48213138224042918ccd053624d40c2c93113ce24da043ccf90c6605546788ce301ce074455a89071f0a021c16b8309105220ac3ec8809018a093c0588cd713f60f92043c9070dd22ad4085946b09e6021c12587870675055615c828b120e2c7c78d810b28d61b1413e8086820f04e429d8d20817f14ec05f40e38f3e041c2d7872b01c5041e3cf887326b9038e2e089f0818713543cf80bf8b5e02fc8fd9044817f1b6c4f8409394aa24d2047c2e70aa9021693a8b1c80fb012c9f8936480ef23d400fc92900ee01f4042801f252e2e8c374831d0126000a00fc625077e3b0c3a78085018653bcaf1835b003e47bc28f808f07ea02fc3018097285e1944b2383411671030e5199466810b578c1ad86251d861d3c06194a7285e4e2c3018085035e023c38c8242810b3b0c06194a7271a4ef49838625285e578c1ad801f08e21d3c071850f1956032c5668085028e2c9452c831a81c73b0c06194a7271600a400f892b0a3e403476195e306b61894a1786031d86529c9c695e306b611c43a7848901c61ba456a857f0c9632ec5668561063611f2061d5e306b6189400f8ec301fe0efc3a7843f0cde150428f8ccb03622b343018d4501c6023c5d186e9122a241c2e9861d0ac9023e24f81ae80fb24a403b95e306c218948638ec3077e11c429185050b5e114428194a9240a53bc9de938b271a00ac014891322d214cc9ac802b086e241c18e8093131605bc5f380e110be030c6378ba7072a402203bc92900ee206c4948077003e431c04782ff020e01f449b8931125a24cc30a815480fb241c03e83071319041e17f85030a0a431c76184d503c6252c1fa80fb159a1c0417a831f126e24c4496892f124e30647c040c9972e077401e408f925201dc00f81850a06032460783e7126e18e404740c9830a1414377898f131a1bdc5ea805080ef24a400f90c71d8603fc49880772192041c00187a1031a03244c080b3123506363a783f501f6351438c93eb0195032630a80c90c721be4a888051123d041e6048185003e43241fa8107119a1bac38089371f4a23b449a86390da23ffc0ec4185a18e24b20aac6ed07b6456a083d0c9003e1e84001807d218e24dc2388b1d0dd61e840018fa511da24b431c8b37126501f600f89070eda0c1c31c8991218e456c4bf8b3711d901de4988929003e01dc03e8928819326544c089210da209cc266407d85fe007c078893680ef24ac76184710e9e0fd417382ed00ee1b84317929700fa) (ReplayFast.packedGroup 6 0x1b848848926812b02540c780e8812b1b8404a9071031e23cc0a3848883d3560439f923710b903a604a88f3252e03a42a24033806600ac22f41e38a0a06460838930831f025483c417b8092251204cc8a5091102563ce8931006224dc31c8bc70ee6026495482ff0dbe18a40bd879b126623ac4838891101a4f7ca20809481331e6c0bd82cd2bc200c45e38937031e23ac04c8891143e13dc4e98a0703c61c4c38a85a9095e1b840c88ba3142106464488715096e1c4c3a2852308d22c0c29d853715ae2f74599418f806224dc31c8bc70ee502660bd95e100621e6c49b8bc7032223ac448886111da229c44988e90c1e1d140f486cd0b4248fc946855d13ba54cc27889cf139a063c04c82c108d23cdc067931f093107a64eb8a0d142a11a436a4191926e0cc449988ed1126433c0c8923e82f705ec3cd8031178e24dc8f3830d273209e456885c9063e3d3c4968919126505ee018879b18d5005e3d180310f55005606c80db005e005c00a817b01e5078e36686cf13a507664a581d8838718b435741a98eba1d7c34c869b0bbe13bc16f41a58b9e1c14ac240bb817600f20adc27b02b634c2018c791006224d2070c4e302161e14652408d84e60c8c070403180622454283892904e60c8c285808d0de61b2c3a1892701c311a42f38fd108d221da046c795126500c629d80310f0a1e5404680e10a1a2af413c91750df5038629d808d0f2a1e5c3c280310a0e2af43be874d0dd2092c13c90e10572461c0e181a905490236046850b1f1d02363c287910efa142c93294fd163a526a018c53b0061010e32d8f46806314dc29980e103c61e140d285070a16148c0218d8917f236146bf8d87011a04941ca8cb522d200c406e8c5d02222e741eb843b081e4c9c6c181e91b01010e283850b0a4607bc6449169006203740888043023a30845bf8bc9183e0f5c3e940438a46307471f8e3b1c7a0e545d883d7081e010c71c8e3703d30d1453641a581c2078c3c281679456059c6a08115183903860f1878501c2143428580d5212a079a070c1e30a66142c0f4850d210a00a48b4802b005a14dc2a19087038e1e1432d804b2852141c0d287970f2a148c0708f6b14d903860708b8727e205fca5881f303e2269c0fb8cef19e22e441ca90150086063c67591d1198d07de08d8e3f176238f471c83d7129e124c4fa818f07e247446e341f3970e362465a8d831b0a2e746c3849307ae253c4fa871d278e0fc20f8ccdb023638120f4c50b03c61e148ba94fd03cf2f7c6a094591afd078e0d287950599077608e811717d106960ee81a50f0a438437487970f221e543a6877d0a161e04283824b03c63c94084918703ce070c8bc8245033a07a413541ef9c46046463641e9a34a2afa0f3d5bf157d070e13281c283c70bb452741dd8f2e1e1487081a503520994286850b212a3e3c0e1c06512e906a63c290e10f2e071c32d943b02be14cc3be8b1d069e121c2b48cc4834b1e1413c82fd22ea438437487970e9a069428690e2834b099442a8abb02ce01947024189995a4fc4685414599221cc2077c7010b1d037e07e873526d902be3998f1a80fb13e41d986390acd01b605582790dd203bc348806d00fa02bc01780df054e15148848487019604f44e240af84f202ac0778691035a01f403680af01bf09e40558bc305f61a443028b6f0c4e5064ac58d8b1f0a192c9ab80450baa46bc1d08c58815f02ac03e854501be09e40778691035a02bc0a28aa101950516055807d0a8a01b407786910dd217541d38144815f037c13c80ab01de2f0c17d86910c0a18842e1903119a242540578279015603bc5e182fb008a01f42a2806b15a6147206fc279015603bc34881ad00da2f0c17d8f250c0a15b405886210dd209e40e180111dde0b1203ec279015603bc34881ad1e364d44036c0ab01de09e4348806d0e6a3c6a036c169015603bc0c4868f0c4a50640368bc31e4a09e417d85450dd2077437f82c501be49b403e80ae831302ac0778bc3182105a613c87511a89051643580ca81df09e478d81a901561ba4077864d296605140b482d3235251845b7862703121a2477585d482d309e407794b30c9a3c6c0d480ab02d2098c2d88627257905a6077864d04f252cc0a281a91e36069479286e9058a13cc0558b99054e09849ff8168834b2ae4179902b2349051613c82a71e3606a4055945b028a0bea077c279054e3c6c0d480ab01de516c17d85ff038e05160a29461034903be13c82a71e3606a405580ef21c23c94a0994610bfe05140d2cb9905a503be37480ef221203bc13c86e90ea22eb2077c2791e3606a40d281e326a203bc19f41e384f23c6c0d280fd147e0bcc05586e90ea22fb428d851f0bde17d4936841f1fde1c8467941a5815615140ee41438e3e23d2055c143015604bc0d2819883bb04e406540a18ea241340508cd101c904be28d84470a4102ae097877d025e02ac3c390e0815702ac09782791e36469415394b30e0a0694a2f87871e4a577c9ab885c825f09e409e81a50dd21d447f7926d21ba437c239812f03ba02c46508c03090d07762038b5a825f1ba4326867b025d070e0b48d30828709e437481a30285062613c86e918fa0d3c0ad9406828702ac13c8d3103c6050c2fa827903ba0bec0e193cb1e4a0cfc5ae875124f220f411f84072a0606a422b851c8287))))) (q (q (q (ReplayFast.packedGroup 6 0x50940bf41259c8230940928cf484d3004428680310e0e1aec8ba82930177072c8c78378802300444954025802e26a2008c6ff0efa1e1c10e87050e0e1aec1559175027247ec0028bff0b46090c984802502fe004413484fb01761fb459c40bb91460a3c4b480bb159e4aca155c6ff0efa1e1c10e87050e0e1aec15682fd03f60704a9582ab051e3802156c6ff0efa1e1c382870723f62ffc2d1930903010a3e14788a285571ae435591fb1f8a382a153c61f0e8d0a4e149909505f90a9638389268547166c3088ed3166a05cc44d857711a2149438840b5802e02d2150c1d7049e000a14fc6510c4e06f450b8bbb17990a7605491fe85371cf40fc8736853356aca2982f905ee17fc0e68281135506060c08024845308a449d42978db61ba455e4293838e438a148c50525f6421499f428f925613ec03b428b84f227a2135c33b19fa0cfa09dc74f02762c92049c031027101c6038809284c701c4405426180e2359201fc071007d097603885d284a701c453c425180e21de2127c07104a5061e0388186847f01c42c4423b80e231ea11cc0712a0908ce038949a845f01c4545422b80e25252114c071144d089e03887a4802f01c400b422580e21e9a111c0710631087e03889bc843b01c449a420f80e2280a106c071141d082603889d8840f01c431a420380e225fa100cb9f2c5611720fdc47f2b56294c7d982fc83f31c9c3998ba283ef46f41178d8a83e704b449581f308421ab20f9c1f3023204b449581f70d5a149c9e58c2e83ef1f849e58e7083e724ac68085271a0507c6038894a83df01c450d41d980e228a20ebc0710639068663b87e0831f11b43d64177876a44b446f88d70d462e320bad073231a1512078d3cb27261512068c6ed066244cc3bd88eb023234d205dc0d10ca2071c65d80bb235603c419a851c81e3071c32887511922189454182fd212e03c403881752796096410140f180e218948d580bb0ca2071c65d875115060bf484b851727963fac18e86e9175a21aa068c6510c4a0fbc1f8868f142e564205dc6510c4a2e0c228953d2ade0fbc12e9430812b01c40ec407d85d63512038c071034223d2038c09500e201f44938907126e11bc3838b1d01a1025603e80bb0ee201c404a8927120e11bc91981d703e102ee04a807d0c2a197c3b880710e9607cc493890722b223a475788d5122a485c1868d450f5224cc5688b15125902d613280ba80e301c406280f080e302d404a892b092206840c7874b0f1e1e34498893310ea1bc4259862f00e224b49f18b0502ee249205ac07d016a241a078c18f125207bc03e890701e24e6448a40f183de03c40fb8adf05ae07e43cc8c6a83f3025449588b9252e248a0fbc1f700fa241c374887d10f63f6445789370ed20bfc18682d9122903c60f781f7012a24ac248818f126203c44918875117221ec4578d3b126d07de0d088f500fa241c0da81b3122a485c480830d212d03c604a8931034223d403e89071256432417f830d122a03c416c89371042224494b80710f1a24b454c893283df025449581a103de07cc457887b117201f448388f5124618bc864955705fe544c48a41f3831e24a20f7c93700fa241c3c280b483af1d2c5d441a1a3ce06820c7c1ef03ae063c0c841ef8bc602540f7807d120e07c67fb8c6a83df075c0c78adf0321075e0d091e7013d068603e8906832b34ac19d418f8a26143c04a807d120e2f0407f80950272063c8f386e9124e24dc48a88f506621bdc3bb81b511d23abc16e82e105fe09b47d880b5012a02ba0c7c095016a3fdc04a830d04f202be05780ca82571ba4870877f28b5022e1908273036e1ed4409821d1e820acc15b808b032a205a080c4fb02023a9446b94f50d321a6c8a884ea81d32ce484a858680df033c24c812b06ce01bc1b640b38a92580a03ec0e91266063c36b81a10f3224dc498807d03ae143c49387fd11da224c23880b32552571449685b511e902ce04a807d03ae06840c7893701660f1499f80ff12561e6449886390a1e249c3fe88ed114e248ca9a86d705fe1d9416d830f165e01920ebc1a10f3224c408380b380fa138c36b80b3061e01da059c07d0dae4f4c0d087991262063ca9682ff126e02cc48a407d812a24ac0c78937125206843cc89310c721d1436b82850e9604e428d851d0e0607cc07f810b27e23dac125830f0036461c47a81ef0c2a248c2ce923d00fa0ecc57481f1125a05b4a6b884b02a2550c0eb8dd283e7063c04a851b03421e641e441f182160b9c48484a70fc107be3a5862f285e104466541a18dae063c1428095125624dc0d090711246178c89a8f39040e4c2c498907915c617bc2fb860d0c622ecc0f782e7124e10b447a80eb16f61954198943b128d06860c78937252e07c404a8923125224ac978835303e624c430981a083e72a24237870325e20e9c265904516ce3dac24e41f1812a4a5c491892b031e24dc920887b066222ba0c7c18f01d20a14499878d040d07be466913505d64c2a0c7c0e9031e178c499418f81d224cc3c68dc51a9201946a4878d1b8a24ea074c095125603a40c781ef0a2a0124491846f01a226bc24e41ef8e1a0a1416686e1057a063c07480050e962f2c49384b3019e33ba0c7c0e915be24c20a3c1ef196a2fe40928d7e81d324dc07488eb22b103a637682bd0d9e224438a84b3095e) (ReplayFast.packedGroup 6 0x34493408d8c22183c101400d811a245410e8937001a240404b85eb11e9025e0068901122a087404689370dee3c4c4748eaf118a241c3d888eb11220c8404b892901764394496912f0b26031449580c710023f4c4988c171265031e8978593043a245434d86cb065224cc3aa8c1701ee24c42ce9362818b023449b86f7001a240448a8f1311d21ec410e80bb21ca24b404b89291d5e231448380c50d9624cc0ae8c1703c5031610e808d126e1bdc0068901122a3c4c47487b101763abc462890721ca24b483e8eb7124502ee04b8929001a240448a821d011a24dc37b8f1311d23abc46289070c8e0c8406280bb0a8e152434b86a50bc224b44978fcf05fe44bc0b28b6d01fe164c36e8933057219a2062c097125200344808915043a023449b892b09fe11c44918ec101fe4e0a05dc0971252023449b86f7001a240448a8f1311da191c0db821d0176248c5838505124902ee04b89290a4600344808915043a023449b86f71e2623a475788c511da1ffc19081b70a0a2494761833d01fe425410d81291e4e1f9204bc00d1202245410e808d126e1bdc78988e91d5e231448387b11ee623b444988eb03a2191c0db874908d2419c4918eb7125a151c30b86d12ad222a4587900712560ee41db892504ee09d43d692490fde0d4c2ad855f0326054a006c08d126e087448a8097125211a405d89310ffa1a7c47588e912461ec49c48907001a3adc49685470da2031a006c08d0176025c494893712621ff447487b11d5e23b431c821d122a07c411188f5026600342728aca81770234117808d04b202ec49580c318d502ee0468097125224dc10e891504c61a4c09986d101c1025e0468097125602ec11780e5003e24ca05dc08d126e087404b892b0e9e089449880bb012a1ff432e83c5192e469c4748923125a1ec44ea4097812e141405dc931011a138c49b821d122a2494083905f11d21ec49c4890700ee417c476889b291a24bc5b895890189025e00f8c6b011b02ec04685071255023605d8097011a24c408082191266039404a41018176025c0468931043a24543c989330d9603947ea88f481cb087466681bd12461bd414189248177025c0468931043a24544948e83017624ac13192d7029221ec47a88e104b243940d480e1925a0bfc921826081770234498821d122a1d24018821912661bf40da40979202025c07080bb125503864948915064e209410e4097811a24c43a68491017604e4070809704320254121862701ca0cdc0bf4097817604e4495864d0e9a1e4c499824317fe040449186251d86039404b8ccb210608e43be8147052e092a080c901043a2da4289892481c324040468931017624ac24880e10f2624cc25989150472144c09a892481c3023449880bb12562404326874d043224cc25980950c4e144c027952912490236080892b024a0c7c248874d122a1d2437e80cf0a0e24a404686c917960382080c21d122a04040f9890704c24e2446b8f9d1da2243c4948513053e041a0f9c6e903e61bfc248874d122a02f419180cf0556144c070c10b12523a0c0708cb0855704042918491020e146414fc4e3053d07ce080865f043a24543a480171266025436586f1011a24a42898cbf020d040632f8491000a245448083270202005c49984b3066e39e2080c21d122a24045328907020224a4193852302721244002874d0dfe29ac19b8513019e041c65c81f31d850a7e65f8076836b1b2c046413587f6082ca6c80d5212a46344fb40c5a8e624b2045c031126d007e10c879f0f26087400f808b120219444958915053e402c7df890711d2305c3d8892d21ca27541318cc31245007e062892b122a07c409a84ff09f623d40da82d91fb223c47df801e826b04d449b429f84321e4c49b422f926e07c448a951311e9022e10e829f03a21c3432f8915045e0c0c49b86470df23e24478808b02e205cc813892e845f2b847ec88e311e240b47c4898113362524117916a853f24540f88ae11fb223c47c489368433025410c829f14dd086631381d1122a0a7c48081b70e1a197c190821d126e1be47c48647201623b447887ff011608640b9892e853f0ce432880950c4e096450b8cb3053e40842b5840525f6543a00fc01f12910a9624880cf20950a3e37283630a7a1212134c18118b502ee19b80ba804b197c0124245866a049605d80310e9a09146978be5024a0252122c03101762f9409286ab0a161d345e58245084a41746834245806202ec5f2850b000a47ea05dc0310a16143405d9599048a035484a918d0b0d02ee05d80311fc6142c286890112a2260c201895c83070c9c4f640bb8062142c00285070a1a05d47f1817f01765094a27818303a502ee018850b000a14340ba905701750916018850b0176141c092810a84834284aae909e83bb36e4abe8e7a824712ac0ee8d25095607740918bf6833b033c15e8cf483031e1c092417f98c2072a092c2690022143401882a50e0a1bfc38381250cb6071c283817f047a09040b893cb210a03c401580051a66288c50088651425049609282b904d2004428680310e0a1c1c7c7909516724ddc0c0412584d2004428680310dfe1c1c0ce8f8f212a2ce4a2b8124833b09a4008850d00621bfc383865b038e3e3c0bf8241272642148d28e4119ea046c6c6417f8022141c0e3865b0a1a1c148438245033a)) (q (ReplayFast.packedGroup 6 0xc419686ad125500de0d58232804b42542899187001f1b6c1254007802a082c0c08751000e1e140498975027e4254289918704961b6c00b4007802a1e1404980310416276c00381231f1e403428a892b08c61c8a003c00f0a2a0a4c04086b30052001a007c0d901b600a40074015806e00542868924802b009400c80370a1a082c4988d5d02ea142c0c080730f12011c00a88e5124d011e2858927080624ba01bc20b01d6009401b820b28b6017428a8751207a05e45cf8edf008d017602e802500321e2428c8cd5114624c4002803703025604a2d8b9f24e23b7c044405d804a006449580370f1224c431e820b0302144428985c500ba025c05a8cad00fe083c4f984ff007a315c39d40b5841624ea04bc20b1262025c4cf842900e616f407d82012b01025e65689311272116c105807f13fe033c8318fd70b7901fe498893908b6082c03f405d830211c458e4037804a060401b86e912622c746aa87370b2630f416384f3003249942338751049603fc3c4820b1622461c0b1860d125604e44988263125213ac43c88a70c7a199433189990842084c04b4037804a00641738003049e0bc4179878903021d4449888cd0f8a1b6c7b593f11fde024439b834f1a1640fc92b8486804b02f405a805d004a00dc4988183000a082c28c810909ea04e40ed845b08c618cc94f864901d1042649880050ea2042409c893101d215541248789010241cc02781c311b1042616680d9231e118c17140bd806e24aa05ac05d004a00dc49881830302144c32c8cd502be0c7c1668005126602d40f7825314b6083205ac8a30d9653d405a88dd140a274440782b4816b1b2ca7a88dd11ae3e741b588910d961bcc1518a9314110176012820b018e08a2012c93100ba060458e8037030600141059265004a02d4008803d1ab6269202ec27903021ba401b81831262082c3a8830b16de516c0ad8f8f049656bc0a485190cb23354451805d235246949fd8edf215251c4300405d9262060413c830b02b656bc5b78a7f2b0a069414a40379262060c002820b03021d4416b850d02ea061414286e9163a09e405e80eb00920744185945b02b6000c12595af029204244528037061220ac3e5805d172e2eac5c2944f16c90616166850d1262060c002820b02ea021e55e80871849031e55880c68307142c288892b0a2a24c40c0875105ae2b74483821d125241b4492414189f6050205fc0bf138505f6870818482bf1434a72415383020ef20a4c30b0515010e19a8042826b0ccc4ef41198616293a07ec4d11f1d0046008823e81eb13ec49540a7819e0a946838da11f1e147c0f28d50808f02042aa40399d6a057c83d81a706c618ac39784870d7a11d413383ad1eda3e7c1fb80a7008e00e401a8c9f09ae3c2c23140df88de1cba06bc1811ef50356067820c80f7217c5f395a7051a303408c8c0a807f2f446344019803201ec37f878b0cb240ac4ff803f000a282a01fc019205601ec505801900f61bfc5f289b3003201ec37f878b0cb22f948158125140a10a401f807f80e616f201fc1250f1619642318be520e641bc07480d70395006600c8fe300f61bfc03f814917ca1d3406a800301be00fc3748d1b0d3a334a06fc0d500f61bfc03f81490f1617fc5f28fe30e9a3f2417a8d1b1e92334a06ac0d5024a01ec37f94e50f1617f4a1588cc81ab40ac37f878b0cb2052403f807b000a3f8c6b38183026a39b203fcfe3205601ec60a8019803201fa04bc097180d01fe37f95810db603540a4807b0f1619645f2902b1fc604943a68b5716f2064c03f803d04222fba03fc6db0e6e4ab414e81da8033052403d86ff0f1619645f2902b1fc601fc1c2838323fa006439f943f23d2085206ac07b0dfe1e2c32c8fe301ea04947f180df2056291c03d80050dfe23240a480fd00f604947f1902b01be291c00286ff0f16196451c814917ca01cc1968e791866124c06a8d0681fb1bfc3c586590bde1d3473680fd1bf6084410b803d07e630da07ece891fc61bfc5f294ea81bf01ec37f878b0cb23f8c06f80f5a3fa06a206fc07b0dfe049406f8bfd29c9037e07a814900f61bfc3c5865917ca40ac7f18125000a28ec1b78e6d1d121ca406f83ad1ff606d4a758dfa81eb052403d86ff0f1619648158fe3024a164c07a836f035239b40a98739000a1d3437f86590b2606a42f7872d01fa40cc0da8dfb174205f40d7856f1bb6156474041b58422085c01e837d186d054e2c986ff02a506a6819838281eb164c51d80050b2a03d451b4193a12239b20a9c6db0e6d052637f8be5120101ee288807b02921bfc5f2878b0cb203a48c6810b06f105263a6817880f701ec25086ff0f1617fc8158fe309a20904353407b80f605247f184cb0dfe1e2c32c85ff05fa1b1446741498e9a01f203dc5110dfe1e2c32c85ff1fc63f248bd82f51ed61b1426587372b2a12b2007c00f00f5010602083f281af02e406b846303b504ee59c91ef039504d6505836f140104ce12d83c108ae134c2a240e38c1253e2054c68501c617342e585c10b5e0ce426a8d63273602a455c866d26421d02071c73501c504a62d98b2923a615f2080c1c5039204ea07bc70101f50386070822281cb174444e80071abe26ec42a40e1963a075a02cc059231a0222063c1d70005031626a81be817714cc29a806c812f30ec2958c38801b) (q (ReplayFast.packedGroup 6 0x9c40b9801f047e050412486d30606092c4b5823312dd092e48a890704920c0c0a0848f126d09260a081730491050611f8173003e2454006850b12560874a768929028224ca11fc00d0a2224544838173043a0c0c369801f04e208fa124c01f04b908fe49b893304670cac5c0417382e600342858233122a0874a768312846708bc0b9c21d001a05cc48a890704e21b4c181900b0366143c02489491d86184448a80ff15ea430a0d9c511001905ce4958907122a08741818ce111ae3e74768890f125103be30888f5126e24a46a281b30df24fb430386c31d5a3d44210859302e205cc491892f0e0203bca239317289108be281800c84572af415c8c9284531be44e34225aa2a24c2003c65f000d00e632f8038815302a44984133826624c2094c1291261088e1358930843f122c49840bb817624c200fc01f1261086e18889308067197c01940c3818624c2055c0ab126103160628930816302c449840bf817e24c2036c06d126104be0978930814302844984131826224c20d8c1b112610866a54893083ab197c0ea40eb8cbe03aa0a9c1531261085e2278930842b2f34498421398fa24c209ec13d126108463f48930840f2ca449842038b5e24c2100c643126107d626f893083e7197c8ed40fd8cbe03f20f8c65f162507be5a8893083cb285c49841e3971624c20e6cc011261072e6028930838b529c49841c397ae24c202dc05b126106fe5f68930837b18fc49841b7aa8224c2026c04d126106d66948930835f1814498409d813a24c20d5c65f0d5d06a637a8930834b097c49841a188a624c20c9c5bb12610646564893083172d7449841858cbe22620c1c65f2c3d05f643f893082f354f44984175ab1624c20b6d1c11261058e51a893082bf2c644984151950e24c20a5cb0d12610526a338930827f32cc4984137a80624c2091ccab126104769e089308213197c8e840e98cbe47fa072cb6b1261036e811893081b340ac49840d38cbe175a060c5b31261005e32f8016817b197c11240b58b7224c2051c7931261025e3cf89308127194449840898c9e24c2042c64d126101fe325893080fb189c49840738c4a24c2034c6211261019612c893080bb114449840378cbe173a017c4471261009622c893080431a3449840158d2224c2008c6cb1725001e0108025000e00bc3a883350cb6091400a82ff0022095c41888a325f604e40d08037008702e40294037848a0cd401780251146060403980368023001c2e88245066a3cb40088007048a035c00b802f12620cd400a8bcf0cb600940c0875100ba01942fa806914ea010a034c02f000e009419a801505fe09142e88f2d01b2228c0d040658ea21ac40c086c522ea092c122851900a62cba02ec33500ca0052021c041137652441034025800e00bc0c087511262008419a80d7191a1a2c00a801703f217140fa82070db23cd4573806913760a6a003c00700ba0094017807f008601f445181810a2a00de09c846529fa00da012c07f0086008419a865b038e18dc1158025125501f609c802f0302144c22d807d0a22021411994fd127a0c5203fc07d0249010e021807d800e017619a89008087001c021801704d1010e00a80070db606043a88859049649d48c38043120100be0c0875100420cd432d80d7038e017400a801700fa00bc0218a77230e326c12580c10dd21b6407082a9102900be010824500fa04e419a801505fe0174017818100fe03842e880c108de45a48c381a080ff0084122807d12620cd400a8bcf01ae005c02e865b0ea2325ca12834f26b901f60e3865b066a45d41158633150500be017801701ae0082017c18101f600ba02ec181066a32fc34580e1002900be0038047006209a2008c125002200543a8807d04ca0494008863701ca1acc8ba401580ba00bc8708125000e24c400a86590cb626c410f89b7135a41b44da4015824a0174017800f114643c414080150272461c3f08f8f00e714540c8405d805e001c498851300ba003c083405d8cb62402017c0212826093c01080d7002e00540928139005e24ac0c0893104c61f1407d85130be100bea5982811ca6365408e811b185233e48c385111f1d00860038900802b4a4c00394552256464c17c82f70bee073435982810036567c8c98997225626b410f8307252605b44dc81511a72373408b81211ac20084664400fa52643c41408d0a800f082c0038265001e516c3738015006204dc8f49177002e24c40178785002900bea2d9193046600bc5e781fd291100be11988550502034a007c0150f0a001c105801504ca00bc00b81f503021d443c08bb7001e014a017c007041645dc00a8265239e00c409b81c112620bd480686b305021e040c487e10316228a003c00701260052003c0150f0a001a012c931043a06444838925195a41b44944007804a001c02e807300fe464c806802f022205f203fc93104162efa039d4f30a22036a02ec01512621e0402e851324ea0194656810680cb0604070405d9262005400b820b00ca0bfc018892b0e1a08744948031008e244447087b311ae3e7446f88a7103a1e0402e85150296249202ec51919aa4962012c015004a005c498818100ba144c07d80311272028c371405d80621f84023c263125500964988015002e00c410581810ea24f94012803704f201745e7804680bb464c127824c808f) (ReplayFast.packedGroup 6 0x3ca01dc03b03021c1c006403b88e202143a6850700aa05b4034803b0a22144c09c800d163a323400882cd157a093c02780e122422f9a01dc74d08e201543728fef00d205b4042805f02823fc413d827d016200ec1188067164a073c1af822106a2144428981cc80cf015403484710e9a02140b6805f02823fc405881c9066d017e23886e51fde01a458e8011012209fc17781f50796182a02ac06700aa11c40358bfd02821444008806500be03843c2912080d7015403580670a22141c4ed807500ca0f1c55e878503cd01d602a814100d611c406c86db030e3a62035c0550282019c28384710206041427a821f01c201ac80780751826036203ac24f0a220f1c12185a3120e1fb40b7807a80d701540a084f5043e093c23880e100ce144c288850717fa017c04f9169125619d423e40678a0e04e202fc05f0f0a0196032814080bf144c0a0850701b2004449580e1049e093403c886908f901062fa804100bd01562388b1d036500ee2388705010a1d341038069018204a437281ef1fde0d7c0a0803b164a3fc40808ccb046e0152032c0110541018e008903f190e1354243834926b9017e82681ae80a7005c59c4043800e02f201bc1c100fa06fa007c6570ea218cc00782e5150607b200dc12300e1004600d8037157a241c3a88011002e022c37c83310eee23ac407889112661b3c6248593008609bc858817102a2014c480832f125d014e09f806501c6413410d4043806e241c00d8011011624cc19886f90eee23ac40782b5124d004600d8043006e0b3455e87511ca2014c4808011197a00fa008c01b006e2af416680630a0600440828f8f19ea019cacd80cf00bd019e9b5800901e1004600d8037157a0b3402180630a06014c4808e991a860bfc0088d8d022a044c6128bdb19e9004655e82cd120e14e48c781e519ea03540088229132606744b140638086014c4808037157a0b3429187510a42018c64d8bb500ce350c0358cf50226048405b8d8d08aa14d429c823512da393c7268c8b15020b2c987406b8922276c2548c8b1c9e32a47244067806e2af416680430a42018c26380f080c712442918c2500be3634acd811513b649942548d43191615147278e491ed60444521838b01362ed202fc5230a6a14e47278e4d072a017c6a192fd1915017e727835919ea310c6454053806e2af4105832d00bd010e01b8751000e0214122850d006201f40278901059a021a00dc0370382006c0298007043e30fc0d48abd059a04e403387850832010a029c7510036018c4808cbd006e241c0e08abd059a089c03383c503521d8c029893680cf228c7284063806e082c55e82271072017e19f84548043090459c401b806e0b3455e892b120e1d4409c801b1b1a087400889251266008449b8007010a035c134807d009e4302010c42b0662149c29591990bba034200dc139006e0b3455e81c10ea2005c113823900fa021410f80431936006c020804f01420854015823d0042058c0b580c11079010e0a3804302cd000603e81c105ce0004398821080a7087449980751259011610e8933124e098c00881570eb900de0e0875128b60c2c7928037002e01f40558053037a04dc7c2812b1936017c109811d069e01140f08ed70449017e0e0830b03163c92029c037002e0194022c1c106163c940a9833e806f0c2c01b82792b4900fe2828070806f0c2c0368003000e0704792831f04f22dbca2d82850ea20b5c0e8833f02b600dc1238255147e3cac1168d3119ee2bf41a7805303be078405c808d061224dc3758b1f007e266430388290d864d446208154806f0c2c13c945b006e017c698816126a23c6a01bd45b00c63e3c185806d16de00dca2d80631f1e0c2c03681c11e4a001c19f82790cae3be40cd804526a22c7a022c30b00da00f4001800703823c9418f827916de516c142875105ae07440658545028a08145768b97008a19dc18485050892110c20585f910563dac06e8365032e043c7ae4063861601b413c8b6f28b61ba43a88bad178a017c550803680bf4f2c2a281db125501165768044806f00dc3004045809202340bd893f1a9e252201ac1df00be2e5a00dc0b10ea22b04824400988e214cc26984d509ae0024052801b0362069400a817500fe069c2ea93570dca123200dc009047e011427a80a50a0a46f429a84d709a614cc28180670276018cac7863306b600d4006810305e6006c6d281590299002629a84d709aa134c29985030a0e1414291874f09c6074408484f523de01ac673800902360a4484a90871a3207dc10580d3234e00f40ff81eb029e0f9c0bd804901da2c0449f411b8b7e2e5c57883d70a0227f2084c5350a6608cc29984d509a6135c99f85fd03620f2c28281d105223f040158857023606ac08493510aae059455e87ce823714d429989db11b101ae052853509ae135426985330a06141c282874f09ea47bc004806b052242548438d1901a62bac0f5811b02e6242a069c02b01a6312c0d54009836201f409f81a5002a17fc84a8008814b14d429985070a0a46f411f806ba3de314a033c505237a14cc29a813b047e47bc2df804509ea1354283806b00ce029401e86610bf206ac0c290f30c5a1d3c9f782490af61e0c19d42498a9e321211fc505237a14d4299823393b615520b9c2e7001901e6613807917f632da0a0c915120e)))) (q (q (ReplayFast.packedGroup 6 0x54003800d0a2200540038031008e24a400b800d122a24ac10e801b0dd2068c1369219153a23d475b892d2ad2235c7ce8ed1224d005e00a8007001a145408340158036009c493800d043a0054a2d88f5002e00e401086390dee24b402882ff2329005e05e821d020e248c2828023126d005605e802f007e03fc01380bd0036249c10e803900421ff447787e311d21ec447588610dee005c26a800d125a40b417f801509c611a423083af076a249421e8033066201bc014403380c223f408c4015843a009c00d8927007200843fe88e90f6224b48168017001a01dc49480f7002900be013801b124e08740178039062e0082017c0ff017a08740838505126e0fe4494402b926e2df449440299072240400b801b004e003413c8751043a2efc0774027817a005c49b8639099e140c291870d092208743a18331004e2454015833b1d0624a41898d4d158a352c4d086f904e644c44698757097623a445f846b037206ec0c78866804f005c0b4801a80471a7c494401b803605040038021811602f200dc907003608746708c5f11ad006e01080230116006c10e402380860502010c141000e02f4027824f05fe140c0a081c1099e1d4428493ff020e037c08f8d448037050400380bd009e006c010850501ee041a010c9270dee050412781c1009e18e43a282ff0ea2241c494877309aa1a7c23488eb11d2248c7b98633051e3c2c496892512a60ed413691728037241c49386f7049e0504003804f017a1b4c31c892f002a24a43b984d50d3e0dec4768923050e224c1479497125900564978007017a0bfc28281f91d32041c4928c190a6e14cc082810316e215e42c9859502e252244968fb906b900160068751000a00c400b8015004224040e3802300361482011c1b500cd008600a8005001a004447a808b002e14cc10e93f3120e1ba4010850500e202640a440218062003400880170a42138c03b8066802b0014006803107ce022c63388e91ee6005c008800f01fe005449484f500ce008c9c5802922d2088c3f04015918622241064005801e1514010800d0022005401e802f0d76001402c813b239e135c099400580ca003c2a28021001a00448f78015007a039c9de800503e216fc5cb83d7004e248a017c00f0a8a00840068011002a00f49de875100ca09e458e8481195e2a32010c503093e126c0858b1d00c900561238021001a003c2a281a1035e00540088751000a019402c86e904f204ec0258c9b03c600247b585211dde02240d6805b2a5d00860078545000a0084032803f004f12bc49989372346009601c892c800b142c00280128043003c12380210b2615142578933043a24dc37687110d960f42010caad0029003e01780c30a6e003c01785310319003e01580350382003c1238537279614c429c8027004200945528aec804f00ac9e58537001e00d40e0810d048e00cc020802703e500ce398819f00663ddc0e9850521fd01062248106806b00bc29b8531006a00ac003842100821cfc2c9821d126e320463c4041854200fc16482c7089900be015802f0082004401f809f001e00ac0088041005e001c01f843d0a6e0194a1e8247279614e429088f5178a03240298025000500fe01f8106805f14dc298801300ba00bc03280090dd2442429040418056004401ad43d001e091c29b93cb0a7207740128142801f14dc01e80410056043429b853100aa070400780278822101c031400f805607040e880ad01861c3416b810d0a6e4f2c29885390a4601240078025000603a412a822d028a017c68e80350f921f345a9882d06120a1401380dd03e6406c1f082891b4d009e44b802680bf02e4806818903e5003e056802b0a6e4f2c2988539167203a405c900d01fa003c0f940558186060c54f873e808314dc9e5853900820154281817e80ab00ac00885371ed6015401e80ad05420b5c90b81d4808300ac008853705e201047b58055007a02b40ea806480ab14c4009805d07d204ba020c02b00221084281850707ce010402e8000808309443038936805708bc0854025a1fe0b9c1174023838a019a004c22f0003019c00085350a620024011800300da093a011c4d50a6a1d3c032802505ce008c99f804100a9009629885350a06141402f813b210e00ac00a4001800214e405f801100ce01ac5d1400180ce140c2a280250522272c03385551672030c000805880ab023c09d402b89a614c400484d709aa14d4238874f00820a440fe8055267e00ac04981c300ca016458e858314ed019e28289250a060034033809700ea14cc008899d0c8a24cc9948199049d01d603a8505041d01d603385030df214cca6d88eb101e01d41068331056a06641044075812e0762035c6e90541019e009893680bf07ec006405980ca025411d806c80ab141484a933e809f05040088017054100b6285892a8027142c01880c5005a09140088013009e015402c946118a90166018850b010a05e44e5803100aa013c01680c50026155202ac04f018a00b400980110a1600c4092803b21fe3e3c036824f00a9013e062802d002200c4122803b0a72510c9bb8aef0396013c9f88f6b14a1013e0188085005a0914062801115de05e4285918f0a1a00ec0388058805b142c00640138a1a09142858031010a02047cd9043010600b401580290026013c10b405584560b345f3404f8e0a) (ReplayFast.packedGroup 5 0x1c37c800b0006080400888f5000e319c00582d711d21ec47598907242e3d4430e8aa1000608040038933124624bc84587b7125a0bfc4f5400b800e000c00f85d8800f24dc003800d122a000c00f80130076011c49489330d963a0c28a892509da21f443d8fd911c2447c3924007800624dc009803b008e24a400589070da604e400a8923000e004403281d7049e36544818239022e394a003cae3000d0056003801515c6004200ac003126e00ec4948013000e002c483804703ae23d4098851500322402003c00b120e001c0018937007624a40098047124e00544918073002e075c47a81311d2e24040a5801982ee249200bc0130aa6087a00ac003126e00ec49480131256002c48386d3000e24bc13780b2801724dc003892f000600ec4948013125604f4491800b124e490443d88e1223a054c47a8933054e028c134400b926e060416b92170e9a3272003c0071542000c49b80130076001c09e89230dd2011c0c0892b0e9a490443d88e1223a24cc051801902fa346c09c815300da146420d823b0199001e49b8003002624ac01d89070da6001c0058011049e0112005c927000600ec49480131256028c0b68193125a248c13787c0800f2b8c0018937007624a400989070da6011c008806511ea075c89b88d70f0a14547ce8299124a03fc2764003843a005c0068007126e006c00586110ffa23a43d88003002a008417f8ce1205a1d7c483892d007200fa00ac017002a53f4198953a8043005c006801521e2425c075400380361ff447487b100160c7c010803f00460bfc001402399c240b401289068007002c00d831f004200540018757007e1ff4475880f11da224c3088023120e0194063826f09aa05748b3892d057207a2011c01b00160c7c010803f0dee1ff431c8017001a001c00a8279007243ac49680ff001e268c0938933025a358a010c7fd11d21ec44758861101e23b445386f70c72148c3088a690eb22e3c34c869b019e125c8b38499071613247d5401b802e249a005c017124e005c0068007002a006c18f80210ffa23a43d88023004e29a48728907125a09e45848b6f01d6071c17d80ff019e002c01540279256006c00b800d000e011c27f80f512460efc03b851f0c660652011c00705ce1f72010c0170042003200dc017001a001c49b892b002a005c00680070662029a00bcae30046005c10e869f0c72006c00886f911ea1dcc47688e90f623acc48383311266248c6a98039166e24b2011c01b0043001c49b4017802e24a200dcc6b043a005c3b88515126600b449480571249005e00b850f0a0624ac0838925218e24b457180f91265005e2888936802b)) (q (ReplayFast.packedGroup 4 0x40068771000631348aa93f311da241c44989330d964ca434082ff00e202ac290800300e61d44044908928d20eec0c8892d013a057a000c0150016003400482ff002624ac74c810509ea003c2828003156202ec05f800100e60864a77934900090056005800d002624ac00180c30021004e0038523001600343b88003006e002c00680070012148c09c82ff0ee2000c558827900da02bc11340098016005400387710a3e001c00a892b00121874005800d0ee2000c00b801318ce23ac47488610f621d6cb0386c90d321b2c00c801b044e06444a2401b82fa02d43808367092a0a6a00cc00d141a03dc4fa4017800e002c00b8c7118cd005e1e28015125600240e8800b000623b4474889b0f62581c816801700e63a5c0a540178016003400387710006250449f933f009a01a456681be802b00240e884e30016003400180770001002600a88f50016003400180110406002200ac00b001a001c3b88003006e23d2005c00b1252140c4958477000e000c00a8933003e1c0c36d84cb163a03ec14d8907124602d4369861b09fe24bc1988f82802b002c49485031256001c3b8870d0d96089c0328c6b00222a8403b892f12460cc47f6400b800e138c3b88003001624ac0098c6711d23d443d889232ad224b428e81b70039004e37c80068017) (q (ReplayFast.packedGroup 2 0x428d8003001600340028011012e01f400480db01520392002c00b000e000400687510ee2000c00281c700263134633800f1ea2248c09185208027000c06140058016000c48080050406003c4938007026a23a47b990671245003e00089288013001c00580010ee21482002c0070666191c47a861d0016) (ReplayFast.packedGroup 0 0x87400387710016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31638 : (runProg 6 (evenMask 217) (s31638,get4 s31638 0) p31638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h74 h78 h79 h91 h96 h106 h110 h111
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u15 := (R (R (R (R (R Z4738 u14 14) u32 32) u78 78) u79 79) u96 96)
  have u27 := (R (R (R (R (R Z4800 u14 14) u32 32) u78 78) u91 91) u96 96)
  have good : Claims4 f s31638 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1124,(R (R Z5604 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z2001 u47 47),Z6940,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2747 117),(R (R Z7629 u64 64) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z332 u67 67) u79 79),Z3756,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨(R u121 Z1280 121),(R Z6086 u110 110),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2164 106),(R (R Z7117 u64 64) u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2902,(R Z7802 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1505,(R Z6386 u110 110),Z1505,Z1505⟩,⟨(R (R Z2370 u14 14) u42 42),Z7260,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,(R u121 Z3027 121)⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R (R Z4893 u14 14) u78 78),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨(R Z1815 u67 67),Z6722,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2647,Z7436,Z2647,Z2647⟩,(R u111 Z3245 111)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3593,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1157,(R (R Z5641 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2030,(R Z6988 u110 110),Z2030,Z2030⟩,⟨(R u117 Z2780 117),(R Z7674 u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3794,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,(R Z6162 u74 74),Z1336,Z1336⟩,⟨(R u111 Z2222 111),Z7177,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u15 Z717 15),(R (R Z4825 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u27 Z1564 27),(R Z6478 u110 110),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u111 (R Z2453 u79 79) 111),(R (R Z7289 u64 64) u110 110),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3088⟩,⟨⟨(R u68 Z1006 68),(R (R Z5118 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z6787,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2677,(R Z7460 u64 64),Z2677,Z2677⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3645,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1179,Z5744,Z1179,Z1179⟩,⟨Z2060,(R Z7037 u74 74),Z2060,Z2060⟩,⟨(R u53 Z2818 53),(R Z7704 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3837,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1404 27),Z6250,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2266 u42 42),(R Z7198 u110 110),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z814 1),(R (R Z4844 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6541,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2499,Z7344,Z2499,Z2499⟩,Z3104⟩,⟨⟨(R u117 Z1058 117),Z5262,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1907 117),(R Z6883 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2703,Z7502,Z2703,Z2703⟩,Z3357⟩⟩,⟨⟨⟨Z264,Z3719,Z264,Z264⟩,⟨Z1224,Z6005,Z1224,Z1224⟩,⟨Z2080,(R Z7074 u74 74),Z2080,Z2080⟩,⟨Z2878,(R Z7758 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z551 4),Z3878,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,Z6318,Z1473,Z1473⟩,⟨Z2293,Z7232,Z2293,Z2293⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z901,(R (R Z4874 u14 14) u78 78),Z901,Z901⟩,⟨(R u106 Z1749 106),(R Z6652 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2598,Z7401,Z2598,Z2598⟩,Z3183⟩,⟨⟨Z1098,Z5404,Z1098,Z1098⟩,⟨Z1951,Z6911,Z1951,Z1951⟩,⟨(R u53 Z2726 53),(R Z7574 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1128,(R (R Z5620 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2007,Z6948,Z2007,Z2007⟩,⟨(R u117 Z2751 117),Z7637,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3762,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1299,(R Z6102 u74 74),Z1299,Z1299⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),(R Z7126 u74 74),(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨Z2906,(R Z7832 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4788 u14 14) u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6406,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u111 Z2432 111),Z7265,(R u111 Z2432 111),(R u111 Z2432 111)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z976 4),(R (R Z4897 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),(R Z6736 u74 74),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2660,(R Z7440 u110 110),Z2660,Z2660⟩,(R u111 Z3257 111)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3601,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1162,(R (R Z5650 u32 32) u96 96),Z1162,Z1162⟩,⟨Z2038,(R Z6997 u110 110),Z2038,Z2038⟩,⟨(R u117 Z2784 117),(R Z7681 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3800,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1340 u74 74),Z6182,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u111 Z2233 111),Z7182,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1568,(R Z6491 u64 64),Z1568,Z1568⟩,⟨Z2469,Z7297,Z2469,Z2469⟩,Z3092⟩,⟨⟨(R u68 Z1013 68),(R (R Z5124 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),(R Z6805 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2684,Z7468,Z2684,Z2684⟩,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3672,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,Z5914,Z1186,Z1186⟩,⟨Z2065,(R Z7043 u74 74),Z2065,Z2065⟩,⟨(R u53 Z2822 53),(R Z7717 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z464 u2 2) u42 42),Z3858,(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨Z1436,Z6270,Z1436,Z1436⟩,⟨(R u106 Z2270 106),Z7205,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z2946⟩,⟨⟨(R u65 Z849 65),(R (R Z4848 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R Z6553 u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7364,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u117 Z1065 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1914 117),(R Z6890 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2707,Z7516,Z2707,Z2707⟩,Z3375⟩⟩,⟨⟨⟨(R Z277 u66 66),Z3726,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R Z1233 u96 96),(R Z6026 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2095 57),(R (R Z7081 u64 64) u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2890,(R (R Z7765 u64 64) u110 110),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z560 4),Z3882,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1478,(R Z6334 u110 110),Z1478,Z1478⟩,⟨(R Z2316 u47 47),Z7239,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R Z913 u66 66),(R (R Z4879 u14 14) u78 78),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1770,(R Z6670 u64 64),Z1770,Z1770⟩,⟨Z2605,(R Z7410 u64 64),Z2605,Z2605⟩,Z3206⟩,⟨⟨Z1107,Z5412,Z1107,Z1107⟩,⟨Z1963,Z6920,Z1963,Z1963⟩,⟨(R u53 Z2732 53),Z7582,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3577,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,(R (R Z5626 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u111 Z2011 111),(R Z6970 u64 64),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2755 53),(R Z7651 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3778,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1307,(R Z6118 u74 74),Z1307,Z1307⟩,⟨Z2189,(R Z7132 u74 74),Z2189,Z2189⟩,⟨Z2910,(R (R Z7845 u64 64) u110 110),Z2910,Z2910⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4795 u14 14) u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1544,Z6430,Z1544,Z1544⟩,⟨(R u111 Z2439 111),Z7272,(R u111 Z2439 111),(R u111 Z2439 111)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z984 4),(R (R Z4901 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z6753,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,Z7447,Z2665,Z2665⟩,Z3293⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3620,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1167,Z5680,Z1167,Z1167⟩,⟨Z2047,(R Z7005 u110 110),Z2047,Z2047⟩,⟨(R u117 Z2788 117),Z7691,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨(R u27 Z1358 27),Z6210,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2247,(R Z7187 u64 64),Z2247,Z2247⟩,(R u121 Z2933 121)⟩,⟨⟨(R u15 Z767 15),(R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u27 (R u15 Z1572 15) 27),Z6506,(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨(R u111 Z2485 111),Z7302,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3096⟩,⟨⟨Z1023,(R (R Z5236 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u53 Z1874 53),Z6830,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2692,Z7477,Z2692,Z2692⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3683,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1207 u32 32),Z5966,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2070,(R Z7051 u74 74),Z2070,Z2070⟩,⟨(R u117 Z2836 117),(R (R Z7729 u64 64) u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z523,Z3862,Z523,Z523⟩,⟨(R Z1444 u91 91),Z6294,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2278,Z7213,Z2278,Z2278⟩,(R u57 Z2951 57)⟩,⟨⟨Z882,(R (R Z4855 u14 14) u78 78),Z882,Z882⟩,⟨Z1706,Z6578,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7369 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z1076,(R (R Z5345 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1933,(R (R Z6900 u64 64) u74 74),Z1933,Z1933⟩,⟨Z2714,Z7526,Z2714,Z2714⟩,Z3382⟩⟩,⟨⟨⟨(R u15 Z290 15),Z3732,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u57 Z1242 57),Z6038,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z7091 u74 74) u110 110),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2894,(R Z7783 u110 110),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z566 4),Z3886,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1485,Z6350,Z1485,Z1485⟩,⟨(R Z2321 u47 47),(R Z7244 u110 110),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u57 Z3002 57)⟩,⟨⟨Z917,(R (R Z4883 u14 14) u78 78),Z917,Z917⟩,⟨(R Z1787 u3 3),(R Z6694 u110 110),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2613,Z7425,Z2613,Z2613⟩,Z3211⟩,⟨⟨Z1115,(R (R Z5520 u32 32) u96 96),Z1115,Z1115⟩,⟨(R Z1972 u110 110),Z6926,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2738 117),Z7595,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3585,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1151,(R (R Z5635 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u111 Z2018 111),(R Z6981 u64 64),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2760 53),Z7665,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3787,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1319,(R Z6130 u74 74),Z1319,Z1319⟩,⟨(R Z2215 u47 47),(R (R Z7162 u64 64) u74 74),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u15 Z710 15),(R (R Z4819 u14 14) u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6466,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z7281,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3084⟩,⟨⟨(R u4 Z990 4),(R (R Z5075 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),(R Z6778 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2670,Z7455,Z2670,Z2670⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3639,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1175,Z5733,Z1175,Z1175⟩,⟨Z2055,(R Z7026 u64 64),Z2055,Z2055⟩,⟨(R u53 Z2808 53),Z7698,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3829,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z6230 u64 64),Z1394,Z1394⟩,⟨Z2259,Z7193,Z2259,Z2259⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4838 u14 14) u78 78),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6526,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 Z2489 111),Z7310,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3100⟩,⟨⟨(R u53 Z1041 53),(R (R Z5241 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1891 53),(R Z6847 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2697,(R (R Z7485 u64 64) u110 110),Z2697,Z2697⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3691,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1212,Z5982,Z1212,Z1212⟩,⟨Z2076,(R Z7068 u74 74),Z2076,Z2076⟩,⟨(R u117 Z2846 117),(R Z7750 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z3874,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨Z1469,Z6306,Z1469,Z1469⟩,⟨(R u106 Z2282 106),(R Z7226 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u121 Z2974 121)⟩,⟨⟨Z891,(R (R Z4870 u14 14) u78 78),Z891,Z891⟩,⟨(R (R Z1738 u2 2) u42 42),Z6634,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,⟨Z2576,(R (R Z7394 u64 64) u110 110),Z2576,Z2576⟩,(R Z3179 u64 64)⟩,⟨⟨Z1087,(R (R Z5350 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1942,Z6906,Z1942,Z1942⟩,⟨Z2718,Z7540,Z2718,Z2718⟩,Z3415⟩⟩,⟨⟨⟨Z323,Z3738,Z323,Z323⟩,⟨(R u121 Z1268 121),Z6058,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R Z7108 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2898,(R Z7790 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4764 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1497,Z6362,Z1497,Z1497⟩,⟨Z2350,(R Z7253 u110 110),Z2350,Z2350⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z956,(R (R Z4889 u14 14) u78 78),Z956,Z956⟩,⟨Z1805,Z6714,Z1805,Z1805⟩,⟨Z2639,Z7432,Z2639,Z2639⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z1119,(R (R Z5593 u32 32) u96 96),Z1119,Z1119⟩,⟨(R Z1976 u110 110),Z6935,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2742 117),(R Z7604 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3545,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1125,(R (R Z5606 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z2003 u47 47),(R Z6942 u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2748 117),Z7633,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),Z3758,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨(R Z1282 u91 91),Z6094,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2176 106),(R Z7118 u74 74),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2903,(R Z7807 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z644,(R (R Z4773 u14 14) u78 78),Z644,Z644⟩,⟨Z1507,Z6394,Z1507,Z1507⟩,⟨(R u111 Z2428 111),(R Z7261 u110 110),(R u111 Z2428 111),(R u111 Z2428 111)⟩,(R u121 Z3028 121)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z4894 u14 14) u78 78),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1816 u67 67),Z6725,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2648,Z7437,Z2648,Z2648⟩,Z3246⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3594,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1158,(R (R Z5643 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2032,Z6990,Z2032,Z2032⟩,⟨(R u117 Z2781 117),Z7676,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3795,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1337 u74 74),(R (R Z6166 u64 64) u74 74),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2224,Z7178,Z2224,Z2224⟩,(R u57 Z2926 57)⟩,⟨⟨(R u15 Z719 15),(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u27 (R u15 Z1565 15) 27),Z6486,(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,⟨Z2454,(R Z7292 u64 64),Z2454,Z2454⟩,Z3089⟩,⟨⟨(R u68 Z1008 68),(R (R Z5119 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z6791,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2678,Z7462,Z2678,Z2678⟩,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3647,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1180,Z5838,Z1180,Z1180⟩,⟨Z2061,(R Z7038 u74 74),Z2061,Z2061⟩,⟨(R u53 Z2819 53),Z7706,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z436 u74 74),Z3840,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1409,Z6253,Z1409,Z1409⟩,⟨Z2267,Z7200,Z2267,Z2267⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z840 65),(R (R Z4845 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z6545,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2500,(R Z7352 u64 64),Z2500,Z2500⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u117 Z1059 117),Z5263,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1909 117),(R Z6884 u74 74),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2704,(R Z7511 u64 64),Z2704,Z2704⟩,Z3359⟩⟩,⟨⟨⟨Z270,Z3721,Z270,Z270⟩,⟨(R Z1229 u96 96),Z6006,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2081,(R Z7076 u74 74),Z2081,Z2081⟩,⟨(R Z2880 u64 64),(R Z7759 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z3879,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1474,Z6322,Z1474,Z1474⟩,⟨Z2295,(R Z7234 u110 110),Z2295,Z2295⟩,(R u121 Z2979 121)⟩,⟨⟨Z903,(R (R Z4875 u14 14) u78 78),Z903,Z903⟩,⟨(R u106 Z1755 106),Z6654,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2599,Z7405,Z2599,Z2599⟩,Z3197⟩,⟨⟨Z1103,Z5405,Z1103,Z1103⟩,⟨Z1954,(R Z6913 u110 110),Z1954,Z1954⟩,⟨(R u53 Z2728 53),Z7576,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1129,(R (R Z5621 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u111 Z2008 111),Z6949,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2752 117),Z7641,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3763,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1300,(R Z6106 u74 74),Z1300,Z1300⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R Z7127 u64 64) u74 74),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z2907,(R Z7836 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4792 u14 14) u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1531,Z6409,Z1531,Z1531⟩,⟨(R u111 Z2433 111),Z7266,(R u111 Z2433 111),(R u111 Z2433 111)⟩,(R Z3050 u91 91)⟩,⟨⟨(R u4 Z978 4),(R (R Z4898 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z6749,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2661,Z7442,Z2661,Z2661⟩,Z3259⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3602,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1163,Z5657,Z1163,Z1163⟩,⟨Z2042,(R Z7000 u64 64),Z2042,Z2042⟩,⟨(R u117 Z2785 117),(R (R Z7684 u64 64) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3801,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u27 Z1346 27),Z6193,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R u111 Z2234 111),Z7183,(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u15 Z1569 15),(R Z6492 u64 64),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2472,Z7298,Z2472,Z2472⟩,Z3093⟩,⟨⟨(R u68 Z1015 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),(R Z6817 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2689,Z7472,Z2689,Z2689⟩,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3675,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1192,Z5954,Z1192,Z1192⟩,⟨Z2066,(R Z7044 u74 74),Z2066,Z2066⟩,⟨(R u117 Z2833 117),Z7721,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),Z3859,(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6278 u110 110),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u106 Z2271 106),Z7206,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z851 65),(R (R Z4852 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z6561,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7365,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u117 Z1067 117),(R (R Z5340 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),(R Z6891 u74 74),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2709,Z7520,Z2709,Z2709⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z3727,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R Z1234 u96 96),(R Z6028 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2100 57),(R Z7083 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2891,(R Z7768 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z561 4),Z3883,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1479,Z6342,Z1479,Z1479⟩,⟨(R Z2318 u47 47),Z7240,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z2999⟩,⟨⟨(R Z914 u66 66),(R (R Z4880 u14 14) u78 78),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1771,(R Z6672 u64 64),Z1771,Z1771⟩,⟨Z2607,(R Z7419 u110 110),Z2607,Z2607⟩,(R Z3207 u110 110)⟩,⟨⟨Z1110,(R (R Z5516 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1966,Z6921,Z1966,Z1966⟩,⟨(R u53 Z2735 53),Z7586,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3579,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,(R (R Z5628 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u111 Z2012 111),Z6973,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2756 53),(R Z7656 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3780,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1310,(R Z6122 u74 74),Z1310,Z1310⟩,⟨Z2198,(R Z7135 u74 74),Z2198,Z2198⟩,⟨Z2911,(R (R Z7851 u64 64) u110 110),Z2911,Z2911⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4798 u14 14) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6442,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2441 111),(R Z7274 u110 110),(R u111 Z2441 111),(R u111 Z2441 111)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z986 4),(R (R Z4902 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z6755,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,Z7448,Z2666,Z2666⟩,Z3295⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3632,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1169,Z5687,Z1169,Z1169⟩,⟨Z2051,(R Z7008 u64 64),Z2051,Z2051⟩,⟨(R u117 Z2789 117),Z7695,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3826,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1363 27),(R Z6218 u110 110),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2248,Z7190,Z2248,Z2248⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u15 Z1573 15),Z6509,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 Z2486 111),(R Z7303 u110 110),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3097⟩,⟨⟨(R u53 Z1027 53),(R (R Z5238 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1879 53),Z6833,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2693,(R Z7478 u64 64),Z2693,Z2693⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3684,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1208 u32 32),Z5970,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2071,(R (R Z7052 u64 64) u74 74),Z2071,Z2071⟩,⟨(R u117 Z2843 117),(R Z7737 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z3866,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R (R Z1445 u91 91) u96 96),Z6298,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u106 Z2279 106),Z7218,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z885 u2 2),(R (R Z4856 u14 14) u78 78),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1712,(R Z6600 u64 64),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7383,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3158⟩,⟨⟨Z1078,(R (R Z5346 u32 32) u96 96),Z1078,Z1078⟩,⟨Z1935,Z6901,Z1935,Z1935⟩,⟨Z2715,(R Z7527 u110 110),Z2715,Z2715⟩,Z3384⟩⟩,⟨⟨⟨(R u15 Z301 15),Z3733,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6042,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7093 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2895,Z7785,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4754 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,Z6354,Z1487,Z1487⟩,⟨(R u111 Z2334 111),Z7246,(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z935 27),(R (R Z4884 u14 14) u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1788 u3 3),(R (R Z6698 u64 64) u110 110),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2623,Z7428,Z2623,Z2623⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z1116,(R (R Z5587 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1973,(R Z6928 u110 110),Z1973,Z1973⟩,⟨(R u117 Z2739 117),(R Z7596 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3586,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1153,(R (R Z5636 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u111 Z2021 111),Z6982,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2761 53),(R Z7666 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3789,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,(R Z6142 u74 74),Z1325,Z1325⟩,⟨(R u111 Z2216 111),(R (R Z7172 u64 64) u74 74),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u15 Z711 15),(R (R Z4820 u14 14) u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1551 u78 78),Z6469,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 (R Z2450 u79 79) 111),(R Z7282 u64 64),(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,Z3085⟩,⟨⟨(R u68 Z999 68),(R (R Z5102 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z6781,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2671,Z7456,Z2671,Z2671⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3641,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,Z5734,Z1176,Z1176⟩,⟨Z2056,(R Z7030 u64 64),Z2056,Z2056⟩,⟨(R u53 Z2809 53),Z7699,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3830,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1396 27),Z6234,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2263 u42 42),Z7194,(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4841 u14 14) u78 78),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z6530 u64 64),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2490 111),(R Z7331 u64 64),(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3101⟩,⟨⟨(R u53 Z1043 53),(R (R Z5244 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1900 117),(R Z6862 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2698,(R Z7488 u64 64),Z2698,Z2698⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3692,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1215,Z5986,Z1215,Z1215⟩,⟨Z2077,(R Z7070 u74 74),Z2077,Z2077⟩,⟨(R u117 Z2847 117),(R Z7753 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z3875,(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨Z1470,Z6309,Z1470,Z1470⟩,⟨(R u106 Z2284 106),Z7227,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z895,(R (R Z4871 u14 14) u78 78),Z895,Z895⟩,⟨(R u106 Z1743 106),(R Z6638 u110 110),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2581,(R Z7397 u64 64),Z2581,Z2581⟩,(R Z3180 u64 64)⟩,⟨⟨Z1088,Z5368,Z1088,Z1088⟩,⟨Z1945,Z6907,Z1945,Z1945⟩,⟨(R u53 Z2721 53),(R Z7551 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3417⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z3739,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨(R u121 Z1270 121),Z6061,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),(R Z7110 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2899,(R (R Z7793 u64 64) u110 110),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4765 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1498,Z6370,Z1498,Z1498⟩,⟨Z2351,(R Z7256 u64 64),Z2351,Z2351⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R (R Z4890 u14 14) u78 78),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨Z1808,Z6716,Z1808,Z1808⟩,⟨Z2644,(R Z7433 u64 64),Z2644,Z2644⟩,(R Z3237 u47 47)⟩,⟨⟨Z1120,(R (R Z5594 u32 32) u96 96),Z1120,Z1120⟩,⟨Z1977,Z6936,Z1977,Z1977⟩,⟨(R u117 Z2743 117),(R Z7617 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1126,(R (R Z5618 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2004,Z6944,Z2004,Z2004⟩,⟨(R u117 Z2749 117),Z7634,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z334,Z3759,Z334,Z334⟩,⟨Z1288,(R Z6098 u64 64),Z1288,Z1288⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z7122 u74 74),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z2904,(R (R Z7814 u64 64) u110 110),Z2904,Z2904⟩⟩,⟨⟨Z645,(R (R Z4785 u14 14) u78 78),Z645,Z645⟩,⟨Z1509,(R Z6398 u64 64),Z1509,Z1509⟩,⟨(R u111 Z2429 111),Z7263,(R u111 Z2429 111),(R u111 Z2429 111)⟩,(R u121 Z3036 121)⟩,⟨⟨Z970,(R (R Z4895 u14 14) u78 78),Z970,Z970⟩,⟨(R Z1817 u67 67),(R Z6730 u64 64),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2649,Z7438,Z2649,Z2649⟩,(R u111 Z3247 111)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3595,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1160,(R (R Z5647 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2033,(R Z6991 u64 64),Z2033,Z2033⟩,⟨(R u117 Z2782 117),(R Z7677 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3797,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1338 u74 74),Z6170,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2225,Z7179,Z2225,Z2225⟩,(R u57 Z2927 57)⟩,⟨⟨(R u15 Z722 15),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u27 Z1566 27),(R Z6489 u64 64),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2465,Z7295,Z2465,Z2465⟩,Z3090⟩,⟨⟨(R u68 Z1010 68),(R (R Z5120 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),(R Z6792 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2681,Z7466,Z2681,Z2681⟩,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3649,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1181,Z5839,Z1181,Z1181⟩,⟨Z2062,(R Z7039 u74 74),Z2062,Z2062⟩,⟨(R u53 Z2820 53),Z7710,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z3841,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R Z1420 u32 32),Z6257,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2268 u42 42),(R Z7201 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z843 65),(R (R Z4846 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z6546,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u110 110),Z7353,(R Z2506 u110 110),(R Z2506 u110 110)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u117 Z1062 117),Z5264,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1911 117),(R Z6885 u74 74),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2705,Z7512,Z2705,Z2705⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z3722,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R Z1230 u96 96),Z6022,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2082,(R (R Z7078 u74 74) u110 110),Z2082,Z2082⟩,⟨(R Z2881 u64 64),(R Z7762 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z3880,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1475,Z6326,Z1475,Z1475⟩,⟨Z2304,(R Z7237 u64 64),Z2304,Z2304⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z908,(R (R Z4876 u14 14) u78 78),Z908,Z908⟩,⟨(R Z1761 u66 66),(R Z6658 u110 110),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2600,(R Z7407 u110 110),Z2600,Z2600⟩,Z3199⟩,⟨⟨Z1104,Z5408,Z1104,Z1104⟩,⟨Z1957,(R Z6916 u64 64),Z1957,Z1957⟩,⟨(R u53 Z2729 53),(R Z7577 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3566,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1130,(R (R Z5622 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2009,Z6957,Z2009,Z2009⟩,⟨Z2753,(R Z7642 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z341 4),Z3775,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,(R Z6110 u74 74),Z1302,Z1302⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R Z7128 u74 74),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨Z2908,(R (R Z7839 u64 64) u110 110),Z2908,Z2908⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4793 u14 14) u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1533,Z6422,Z1533,Z1533⟩,⟨(R u111 Z2435 111),(R Z7268 u110 110),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3052⟩,⟨⟨(R u4 Z980 4),(R (R Z4899 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z6750,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2662,(R Z7443 u64 64),Z2662,Z2662⟩,Z3291⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3603,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1164,Z5660,Z1164,Z1164⟩,⟨Z2044,Z7003,Z2044,Z2044⟩,⟨(R u117 Z2786 117),(R Z7687 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3803,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1347 27),Z6198,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2239,(R Z7184 u110 110),Z2239,Z2239⟩,(R u121 Z2931 121)⟩,⟨⟨Z758,(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96),Z758,Z758⟩,⟨(R u27 (R u15 Z1570 15) 27),Z6493,(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,⟨(R (R Z2475 u47 47) u64 64),Z7299,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3094⟩,⟨⟨(R u68 Z1016 68),(R (R Z5195 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z6823,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2690,Z7474,Z2690,Z2690⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3680,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1198,(R Z5958 u74 74),Z1198,Z1198⟩,⟨Z2067,(R Z7047 u74 74),Z2067,Z2067⟩,⟨(R u117 Z2834 117),(R Z7722 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z493,Z3860,Z493,Z493⟩,⟨(R (R Z1442 u91 91) u96 96),Z6286,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u106 Z2272 106),Z7209,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u57 Z2948 57)⟩,⟨⟨Z859,(R (R Z4853 u14 14) u78 78),Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z6565 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7366 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u117 Z1069 117),(R (R Z5343 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1919,(R Z6892 u74 74),Z1919,Z1919⟩,⟨Z2710,Z7522,Z2710,Z2710⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z3729,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1235,(R Z6030 u74 74),Z1235,Z1235⟩,⟨(R u57 Z2102 57),(R Z7084 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2892,(R Z7781 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z563 4),Z3884,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1481,(R Z6346 u64 64),Z1481,Z1481⟩,⟨(R Z2319 u47 47),Z7242,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z915 u66 66),(R (R Z4881 u14 14) u78 78),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1773,(R Z6674 u110 110),Z1773,Z1773⟩,⟨Z2608,(R Z7422 u64 64),Z2608,Z2608⟩,(R Z3208 u110 110)⟩,⟨⟨Z1113,(R (R Z5517 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1969,Z6923,Z1969,Z1969⟩,⟨(R u53 Z2736 53),(R Z7587 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,(R (R Z5629 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2013,Z6976,Z2013,Z2013⟩,⟨(R u53 Z2757 53),(R Z7659 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3784,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1315,(R Z6126 u74 74),Z1315,Z1315⟩,⟨(R Z2210 u47 47),(R (R Z7136 u64 64) u74 74),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u15 Z707 15),(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1548 u96 96),Z6450,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 Z2444 111),Z7276,(R u111 Z2444 111),(R u111 Z2444 111)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z987 4),(R (R Z4903 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R Z6760 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2667,(R Z7449 u110 110),Z2667,Z2667⟩,Z3296⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3633,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1172,Z5692,Z1172,Z1172⟩,⟨Z2052,(R Z7015 u64 64),Z2052,Z2052⟩,⟨Z2805,(R Z7696 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u1 Z392 1),Z3827,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1364 27),(R Z6220 u110 110),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2249,Z7191,Z2249,Z2249⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1594,Z6510,Z1594,Z1594⟩,⟨(R u111 Z2487 111),Z7305,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3098⟩,⟨⟨(R u53 Z1032 53),(R (R Z5239 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),(R Z6838 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2694,(R Z7482 u64 64),Z2694,Z2694⟩,Z3339⟩⟩,⟨⟨⟨Z225,Z3686,Z225,Z225⟩,⟨Z1209,Z5974,Z1209,Z1209⟩,⟨Z2072,(R Z7053 u74 74),Z2072,Z2072⟩,⟨(R u117 Z2844 117),(R Z7740 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z3868,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1446 u96 96),Z6302,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u106 Z2280 106),Z7221,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z887 u2 2),(R (R Z4857 u14 14) u78 78),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R (R Z1734 u2 2) u42 42),(R Z6628 u64 64),(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7384 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3176⟩,⟨⟨Z1081,(R (R Z5348 u32 32) u96 96),Z1081,Z1081⟩,⟨Z1937,Z6902,Z1937,Z1937⟩,⟨Z2716,Z7529,Z2716,Z2716⟩,Z3412⟩⟩,⟨⟨⟨(R Z304 u3 3),Z3735,(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R u57 Z1253 57),Z6046,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7097 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2896,(R Z7786 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,Z6358,Z1495,Z1495⟩,⟨(R u111 Z2336 111),(R Z7247 u64 64),(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z940 u3 3),(R (R Z4885 u14 14) u78 78),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1789 u3 3),(R Z6710 u64 64),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2634,Z7429,Z2634,Z2634⟩,(R Z3233 u64 64)⟩,⟨⟨Z1117,(R (R Z5589 u32 32) u96 96),Z1117,Z1117⟩,⟨(R Z1974 u110 110),(R Z6931 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2740 117),Z7599,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3589,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1155,(R (R Z5638 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u111 Z2023 111),Z6983,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2762 53),(R Z7672 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3791,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1329,(R Z6146 u74 74),Z1329,Z1329⟩,⟨(R u111 Z2220 111),Z7173,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u15 Z713 15),(R (R Z4822 u14 14) u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6470,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 (R Z2451 u79 79) 111),(R Z7286 u64 64),(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,Z3086⟩,⟨⟨(R u68 Z1002 68),(R (R Z5115 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z6782,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2672,(R Z7457 u110 110),Z2672,Z2672⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3642,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1177,Z5737,Z1177,Z1177⟩,⟨Z2058,(R (R Z7033 u64 64) u110 110),Z2058,Z2058⟩,⟨(R u53 Z2810 53),Z7700,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3831,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1398 27),Z6238,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2264 u42 42),Z7196,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4842 u14 14) u78 78),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6533,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2497,Z7334,Z2497,Z2497⟩,Z3102⟩,⟨⟨(R u117 Z1053 117),(R (R Z5245 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),(R Z6873 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2699,Z7491,Z2699,Z2699⟩,Z3353⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),Z3694,(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨Z1218,Z5989,Z1218,Z1218⟩,⟨Z2078,(R Z7071 u74 74),Z2078,Z2078⟩,⟨(R u117 Z2848 117),Z7754,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z546,Z3876,Z546,Z546⟩,⟨Z1471,Z6310,Z1471,Z1471⟩,⟨Z2285,Z7229,Z2285,Z2285⟩,(R u121 Z2976 121)⟩,⟨⟨Z897,(R (R Z4872 u14 14) u78 78),Z897,Z897⟩,⟨Z1744,Z6646,Z1744,Z1744⟩,⟨Z2582,Z7399,Z2582,Z2582⟩,(R Z3181 u64 64)⟩,⟨⟨Z1090,Z5398,Z1090,Z1090⟩,⟨Z1947,Z6908,Z1947,Z1947⟩,⟨(R u53 Z2724 53),Z7555,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3418⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z3741,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨(R u121 Z1271 121),Z6074,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z7112 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2900,(R Z7796 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4766 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1499,Z6374,Z1499,Z1499⟩,⟨Z2356,Z7257,Z2356,Z2356⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z966 u67 67),(R (R Z4891 u14 14) u78 78),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z1813 u67 67),Z6719,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2645,Z7434,Z2645,Z2645⟩,(R u111 Z3243 111)⟩,⟨⟨Z1122,(R (R Z5596 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1984,Z6937,Z1984,Z1984⟩,⟨(R u117 Z2744 117),(R Z7622 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1127,(R (R Z5619 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u111 Z2005 111),(R Z6945 u64 64),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2750 117),Z7635,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3761,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1293,(R Z6100 u64 64),Z1293,Z1293⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R Z7124 u74 74) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨Z2905,(R Z7822 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1518,Z6402,Z1518,Z1518⟩,⟨(R u111 Z2430 111),(R Z7264 u64 64),(R u111 Z2430 111),(R u111 Z2430 111)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z973 4),(R (R Z4896 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),(R Z6733 u74 74),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,Z7439,Z2658,Z2658⟩,(R u111 Z3256 111)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3596,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1161,(R (R Z5648 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2034,Z6992,Z2034,Z2034⟩,⟨(R u117 Z2783 117),(R Z7678 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3799,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1339 u74 74),Z6174,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u111 Z2228 111),Z7180,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u57 Z2928 57)⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u15 Z1567 15),(R Z6490 u64 64),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2467,Z7296,Z2467,Z2467⟩,Z3091⟩,⟨⟨(R u68 Z1012 68),(R (R Z5121 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z6800,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2683,(R Z7467 u64 64),Z2683,Z2683⟩,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3651,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,Z5843,Z1182,Z1182⟩,⟨Z2064,(R Z7042 u74 74),Z2064,Z2064⟩,⟨(R u53 Z2821 53),(R Z7711 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),Z3854,(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨Z1435,Z6266,Z1435,Z1435⟩,⟨(R u106 Z2269 106),Z7204,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z845 65),(R (R Z4847 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z6549,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7361 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u117 Z1064 117),Z5293,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),(R Z6886 u74 74),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2706,Z7513,Z2706,Z2706⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z3725,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R Z1232 u96 96),(R Z6025 u64 64),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2083,(R Z7080 u74 74),Z2083,Z2083⟩,⟨(R Z2883 u64 64),(R Z7764 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z3881,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1476,Z6330,Z1476,Z1476⟩,⟨Z2313,Z7238,Z2313,Z2313⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z911 u66 66),(R (R Z4878 u14 14) u78 78),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1765,Z6666,Z1765,Z1765⟩,⟨Z2602,Z7409,Z2602,Z2602⟩,(R Z3205 u110 110)⟩,⟨⟨Z1105,Z5409,Z1105,Z1105⟩,⟨Z1962,Z6917,Z1962,Z1962⟩,⟨(R u53 Z2731 53),Z7578,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,(R (R Z5623 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2010,(R Z6967 u110 110),Z2010,Z2010⟩,⟨(R u53 Z2754 53),(R Z7648 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3776,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1305,(R Z6114 u74 74),Z1305,Z1305⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),(R Z7131 u74 74),(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨Z2909,(R Z7842 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4794 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1535,Z6426,Z1535,Z1535⟩,⟨(R u111 Z2438 111),(R Z7271 u64 64),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3072⟩,⟨⟨(R u4 Z982 4),(R (R Z4900 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z6752,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2663,Z7444,Z2663,Z2663⟩,Z3292⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3613,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,Z5662,Z1165,Z1165⟩,⟨Z2046,Z7004,Z2046,Z2046⟩,⟨(R u117 Z2787 117),Z7688,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,Z3806,Z384,Z384⟩,⟨(R u27 Z1349 27),Z6206,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2242,Z7186,Z2242,Z2242⟩,(R u121 Z2932 121)⟩,⟨⟨(R u15 Z765 15),(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u27 Z1571 27),Z6494,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2478 u47 47) u64 64),Z7301,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3095⟩,⟨⟨Z1018,(R (R Z5222 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1871,(R Z6828 u64 64),Z1871,Z1871⟩,⟨Z2691,(R Z7475 u110 110),Z2691,Z2691⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3682,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),Z5962,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2068,(R (R Z7049 u74 74) u110 110),Z2068,Z2068⟩,⟨(R u117 Z2835 117),(R Z7726 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u27 (R u15 Z512 15) 27),Z3861,(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z6290 u64 64),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2274,(R Z7211 u110 110),Z2274,Z2274⟩,(R u57 Z2950 57)⟩,⟨⟨Z864,(R (R Z4854 u14 14) u78 78),Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z6568 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7368,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z1070,(R (R Z5344 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1924,(R Z6899 u74 74),Z1924,Z1924⟩,⟨Z2713,Z7525,Z2713,Z2713⟩,Z3380⟩⟩,⟨⟨⟨Z281,Z3730,Z281,Z281⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6034,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7089 u74 74),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2893,Z7782,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z564 4),Z3885,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1484,(R Z6348 u64 64),Z1484,Z1484⟩,⟨Z2320,Z7243,Z2320,Z2320⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z916 u66 66),(R (R Z4882 u14 14) u78 78),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1782,(R Z6688 u64 64),Z1782,Z1782⟩,⟨Z2611,Z7423,Z2611,Z2611⟩,(R Z3209 u110 110)⟩,⟨⟨Z1114,(R (R Z5519 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z1971 u110 110),Z6924,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2737 117),(R Z7593 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3583,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R (R Z5634 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u111 Z2014 111),(R Z6978 u110 110),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2758 53),Z7661,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3786,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1316,(R Z6129 u74 74),Z1316,Z1316⟩,⟨(R Z2212 u47 47),(R Z7139 u74 74),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u15 Z708 15),(R (R Z4817 u14 14) u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6453,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2448 111),(R Z7279 u110 110),(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3083⟩,⟨⟨(R u4 Z989 4),(R (R Z5060 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),(R Z6763 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,(R Z7452 u64 64),Z2668,Z2668⟩,Z3298⟩⟩,⟨⟨⟨Z175,Z3637,Z175,Z175⟩,⟨Z1174,Z5732,Z1174,Z1174⟩,⟨Z2054,(R Z7021 u64 64),Z2054,Z2054⟩,⟨(R u53 Z2807 53),Z7697,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3828,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1367 27),Z6226,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2252,Z7192,Z2252,Z2252⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z6518 u110 110),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2488 111),(R Z7306 u64 64),(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3099⟩,⟨⟨(R u53 Z1038 53),(R (R Z5240 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1888 53),(R Z6844 u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2696,(R Z7484 u110 110),Z2696,Z2696⟩,Z3341⟩⟩,⟨⟨⟨Z228,Z3690,Z228,Z228⟩,⟨Z1211,Z5978,Z1211,Z1211⟩,⟨Z2073,(R Z7062 u74 74),Z2073,Z2073⟩,⟨(R u117 Z2845 117),(R Z7747 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z3873,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨Z1447,Z6305,Z1447,Z1447⟩,⟨(R u106 Z2281 106),(R Z7223 u110 110),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z888 u2 2),(R (R Z4869 u14 14) u78 78),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R (R Z1736 u2 2) u42 42),Z6630,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨Z2560,(R Z7387 u64 64),Z2560,Z2560⟩,Z3177⟩,⟨⟨Z1084,(R (R Z5349 u32 32) u96 96),Z1084,Z1084⟩,⟨Z1939,Z6905,Z1939,Z1939⟩,⟨Z2717,(R Z7530 u64 64),Z2717,Z2717⟩,Z3413⟩⟩,⟨⟨⟨Z317,Z3737,Z317,Z317⟩,⟨(R u57 Z1254 57),Z6050,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2121 121),(R Z7107 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2897,(R Z7787 u110 110),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4763 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,Z6361,Z1496,Z1496⟩,⟨(R Z2346 u110 110),Z7248,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u57 Z3011 57)⟩,⟨⟨Z950,(R (R Z4888 u14 14) u78 78),Z950,Z950⟩,⟨(R Z1790 u3 3),(R Z6712 u64 64),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2635,(R Z7430 u110 110),Z2635,Z2635⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z1118,(R (R Z5592 u32 32) u96 96),Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z6934,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2741 117),(R Z7601 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3591,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1156,(R (R Z5640 u32 32) u96 96),Z1156,Z1156⟩,⟨Z2026,Z6986,Z2026,Z2026⟩,⟨(R u53 Z2763 53),Z7673,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3793,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1335 u74 74),(R (R Z6154 u74 74) u110 110),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u111 Z2221 111),Z7176,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u15 Z716 15),(R (R Z4824 u14 14) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1553,Z6474,Z1553,Z1553⟩,⟨(R u111 (R Z2452 u79 79) 111),(R Z7288 u110 110),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3087⟩,⟨⟨(R u68 Z1004 68),(R (R Z5116 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z6785,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2675,Z7459,Z2675,Z2675⟩,Z3307⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3644,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1178,Z5740,Z1178,Z1178⟩,⟨Z2059,(R Z7036 u64 64),Z2059,Z2059⟩,⟨(R u53 Z2817 53),(R Z7701 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3835,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1403 27),Z6242,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2265 u42 42),Z7197,(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4843 u14 14) u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6537,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2498,(R Z7342 u64 64),Z2498,Z2498⟩,Z3103⟩,⟨⟨(R u117 Z1056 117),(R (R Z5246 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1905 117),(R (R Z6880 u64 64) u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2701,Z7501,Z2701,Z2701⟩,Z3355⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3696,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1221,Z6002,Z1221,Z1221⟩,⟨Z2079,(R Z7072 u74 74),Z2079,Z2079⟩,⟨Z2859,(R Z7755 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z548 4),Z3877,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,Z6314,Z1472,Z1472⟩,⟨Z2287,Z7230,Z2287,Z2287⟩,(R u121 Z2977 121)⟩,⟨⟨Z899,(R (R Z4873 u14 14) u78 78),Z899,Z899⟩,⟨(R u106 Z1746 106),(R Z6650 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2585,Z7400,Z2585,Z2585⟩,(R Z3182 u64 64)⟩,⟨⟨Z1093,Z5403,Z1093,Z1093⟩,⟨Z1948,Z6909,Z1948,Z1948⟩,⟨(R u53 Z2725 53),Z7567,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3420⟩⟩,⟨⟨⟨(R Z330 u67 67),Z3746,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u121 Z1279 121),Z6078,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z7116 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2901,Z7801,Z2901,Z2901⟩⟩,⟨⟨Z599,(R (R Z4767 u14 14) u78 78),Z599,Z599⟩,⟨Z1500,Z6378,Z1500,Z1500⟩,⟨Z2362,Z7259,Z2362,Z2362⟩,(R u121 Z3026 121)⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R (R Z4892 u14 14) u78 78),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R Z1814 u67 67),Z6720,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2646,Z7435,Z2646,Z2646⟩,Z3244⟩,⟨⟨Z1123,(R (R Z5599 u32 32) u96 96),Z1123,Z1123⟩,⟨(R Z1998 u47 47),Z6938,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2745 117),(R Z7626 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3540⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31638 ok31638)
