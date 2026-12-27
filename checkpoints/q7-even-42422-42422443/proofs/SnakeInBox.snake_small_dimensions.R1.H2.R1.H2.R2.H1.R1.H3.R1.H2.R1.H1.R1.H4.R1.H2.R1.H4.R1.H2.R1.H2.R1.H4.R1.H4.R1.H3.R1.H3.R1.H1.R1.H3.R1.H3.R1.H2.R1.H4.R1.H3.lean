import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s32980 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326265) (lf 155653) (lf 155653)) (node (lf 4362313753) (lf 837764092583575580) (lf 4362313753) (lf 4362313753)) (node (lf 5570601027) (lf 1144052852273938522) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 6789077437138304417806) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1253521) (lf 3506539) (lf 1253521) (lf 1253521)) (node (lf 12416589993) (lf 138546787385372) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 1130517865612050452) (lf 13893197963) (lf 13893197963)) (node (lf 8523735087) (lf 8117504225823265783834) (lf 8523735087) (lf 8523735087))) (node (node (lf 401425) (lf 1144001175697211422) (lf 401425) (lf 401425)) (node (lf 131404458745999) (lf 1144008871808335916) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 1022438072832983078) (lf 1728595) (lf 1728595)) (lf 16712130775)) (node (node (lf 50029859676187) (lf 963883579015348302) (lf 50029859676187) (lf 50029859676187)) (node (lf 94905178124558541550665754) (lf 1144027563506122816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 1022431477910601798) (lf 68725718491165) (lf 68725718491165)) (lf 3547567))) (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 11208532131) (lf 95663954444316) (lf 11208532131) (lf 11208532131)) (node (lf 15369576645) (lf 1022401787203895308) (lf 15369576645) (lf 15369576645)) (node (lf 15638241481) (lf 1153042460416114702) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 12550758539) (lf 837756396404949022) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 1022431474689376278) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248936113) (lf 8117396151526836600880) (lf 17248936113) (lf 17248936113))) (node (node (lf 10134659219) (lf 95666437619758) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 9372080991117006307372) (lf 11879702701) (lf 11879702701)) (node (lf 14832672917) (lf 1044959919931719728) (lf 14832672917) (lf 14832672917)) (lf 136905775456441)) (node (node (lf 1946378253) (lf 136348368306266) (lf 1946378253) (lf 1946378253)) (node (lf 33539064438813) (lf 1144050653250650176) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523571287) (lf 1044959922616074328) (lf 8523571287) (lf 8523571287)) (lf 3244303))) (node (node (node (lf 1220741) (lf 3244369) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 6442975260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093574) (lf 140754333827084) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 1153022669609173012) (lf 1941675) (lf 1941675))) (node (node (lf 774698310208405636) (lf 86870478536732) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 8486430102297896402974) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 1022425977399590938) (lf 7449747535) (lf 7449747535)) (node (lf 1153051262549885104) (lf 1153049059767681072) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 10256524826167014998022) (lf 102263507599418) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819308711) (lf 9371972905825460846638) (lf 12819308711) (lf 12819308711)) (node (lf 118211661586583) (lf 140752723574840) (lf 118211661586583) (lf 118211661586583)) (lf 2056379)) (node (node (lf 85837127663780156267462668) (lf 1035953267681312868) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823350956091) (lf 963883576398102606) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321745) (lf 8117243009348296425484) (lf 6510321745) (lf 6510321745)) (lf 3195163))) (node (node (node (lf 598023) (lf 3162463) (lf 598023) (lf 598023)) (node (lf 3288670247) (lf 113256140750876) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 140752723230734) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 6936804516513626652694) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955787) (lf 126450682527751) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709976289488437388) (lf 1144001175227203614) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071970524325265550) (lf 1022431475628900388) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056419) (lf 1153042463503122492) (lf 2056419) (lf 2056419))) (node (node (lf 5972893719) (lf 136348368306240) (lf 5972893719) (lf 5972893719)) (node (lf 66524816023577) (lf 1135009369000984634) (lf 66524816023577) (lf 66524816023577)) (node (lf 136903762043033) (lf 1022424880303865918) (lf 136903762043033) (lf 136903762043033)) (lf 9445881521099734106302)) (node (node (lf 34636696838159) (lf 1144050653250650119) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 1135024762163773526) (lf 17114325151) (lf 17114325151)) (node (lf 1062977070778040516) (lf 8117414146134136815628) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3211559)))) (node (node (node (node (lf 286727) (lf 3506491) (lf 286727) (lf 286727)) (node (lf 6510092317) (lf 94564040146972) (lf 6510092317) (lf 6510092317)) (node (lf 13624729795) (lf 1117019159478976608) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 8559964868217642598414) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1646745) (lf 3424627) (lf 1646745) (lf 1646745)) (node (lf 1400875) (lf 1144039658134208540) (lf 1400875) (lf 1400875)) (node (lf 51132727140421) (lf 1130524462681915412) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958095) (lf 8117360116132747804708) (lf 1958095) (lf 1958095))) (node (node (lf 11879456911) (lf 94566925991980) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 963864884700430380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728659) (lf 140754334040102) (lf 1728659) (lf 1728659)) (lf 2089207)) (node (node (lf 85232590831888008332066826) (lf 113258758144078) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 1144031961552699456) (lf 105016045559963) (lf 105016045559963)) (node (lf 16913244364) (lf 1022438074980466758) (lf 16913244364) (lf 16913244364)) (lf 3227913))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1135002771930857500) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1022418279878557708) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150634525732254580904) (lf 6936669407425293664276) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 33538393350181) (lf 9297996769550045495326) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793800333) (lf 1130524462816133142) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248919761) (lf 8117414165925346115632) (lf 17248919761) (lf 17248919761))) (node (node (lf 14161207443) (lf 963865986829303854) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 918829987938271278) (lf 11879686289) (lf 11879686289)) (node (lf 120960373522580) (lf 140754334122032) (lf 120960373522580) (lf 120960373522580)) (lf 136904835801273)) (node (node (lf 33537051025429) (lf 139647037456474) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311917) (lf 112156629221452) (lf 68723839311917) (lf 68723839311917)) (node (lf 8523571231) (lf 1130531064583618652) (lf 8523571231) (lf 8523571231)) (lf 3195157))) (node (node (node (lf 122887) (lf 3178841) (lf 122887) (lf 122887)) (node (lf 88859811084653856798556166) (lf 138546787123228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 1022407284896333838) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 8117423157731438084116) (lf 1958059) (lf 1958059))) (node (node (lf 918828891648401540) (lf 102263507337244) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915728511141) (lf 963857188119035934) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300615) (lf 1130522264061280282) (lf 114912858300615) (lf 114912858300615)) (node (lf 958547) (lf 1153024871048380472) (lf 958547) (lf 958547))) (node (node (lf 10256777031044682629126) (lf 1135009369739460666) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577405079) (lf 963872580610555962) (lf 16577405079) (lf 16577405079)) (node (lf 1108004270019068054) (lf 1022425979681292348) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 14020088513050675216444)) (node (node (lf 4228112411) (lf 1144039658134208517) (lf 4228112411) (lf 4228112411)) (node (lf 34638576082975) (lf 1135020364117262414) (lf 34638576082975) (lf 34638576082975)) (node (lf 843875) (lf 8117261023746805940236) (lf 843875) (lf 843875)) (lf 3178785))) (node (node (node (lf 335897) (lf 3391845) (lf 335897) (lf 335897)) (node (lf 3825541157) (lf 117654187327516) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1022407285298987028) (lf 14564335817) (lf 14564335817)) (node (lf 1941677) (lf 1153025968278323222) (lf 1941677) (lf 1941677))) (node (node (lf 7600770206283894702214) (lf 138547391594524) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637770711055) (lf 9371981904228622581790) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553310987325458780586000) (lf 1044959919126413348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389599349) (lf 1153042463637340222) (lf 8389599349) (lf 8389599349))) (node (node (lf 466969) (lf 139646432968709) (lf 466969) (lf 466969)) (node (lf 11511308769138242289688) (lf 1116994970223116346) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6241869851) (lf 1044959920871243838) (lf 6241869851) (lf 6241869851)) (lf 141304359002361)) (node (node (lf 105014032031887) (lf 783713199668314140) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592317) (lf 1117010363385905238) (lf 4362592317) (lf 4362592317)) (node (lf 1892455) (lf 8117450174931155845132) (lf 1892455) (lf 1892455)) (lf 3375405)))) (node (node (node (node (lf 548875) (lf 3277117) (lf 548875) (lf 548875)) (node (lf 10625756948515482959888) (lf 1135001672419213340) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 1613893) (lf 1144052852273938528) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 1153012773601722382) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 1144050653250650140) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 1022401787874983958) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 1153024869706203172) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 963864887183458348) (lf 14027202705) (lf 14027202705)) (node (lf 35737416622125) (lf 1026915279752134700) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564352197) (lf 1022424879364341808) (lf 14564352197) (lf 14564352197)) (lf 2039929)) (node (node (lf 102815008776331) (lf 117656804606038) (lf 102815008776331) (lf 102815008776331)) (node (lf 1126004373065261210) (lf 125351037239360) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6510305311) (lf 1022435876628267088) (lf 6510305311) (lf 6510305311)) (lf 3178765))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 10773348921001831055364) (lf 102260621656092) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217821732469624815622) (lf 1022425976460066828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 8117261028144852451348) (lf 909387) (lf 909387))) (node (node (lf 80999653353768227677749252) (lf 3441023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 86867458916382) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 1022407285701640218) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248886961) (lf 1153025970023153712) (lf 17248886961) (lf 17248886961))) (node (node (lf 10182728842672787832836) (lf 1035923580867362862) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685090981) (lf 95663954804782) (lf 12685090981) (lf 12685090981)) (node (lf 5973401623) (lf 1022425979412856888) (lf 5973401623) (lf 5973401623)) (lf 1121531562716496056)) (node (node (lf 1946329101) (lf 136348368306272) (lf 1946329101) (lf 1946329101)) (node (lf 12685107373) (lf 1035940071327137868) (lf 12685107373) (lf 12685107373)) (node (lf 8523472927) (lf 8117206980551277395980) (lf 8523472927) (lf 8523472927)) (lf 3326229))) (node (node (node (lf 1171591) (lf 3293529) (lf 1171591) (lf 1171591)) (node (lf 11745435815) (lf 112156629106716) (lf 11745435815) (lf 11745435815)) (node (lf 5973286981) (lf 1022420479036063758) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 1153040261795479572) (lf 2056363) (lf 2056363))) (node (node (lf 81605370651179753903570950) (lf 117656804573212) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304812916909) (lf 86867861782558) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967695) (lf 140752723329050) (lf 131405666967695) (lf 131405666967695)) (node (lf 974931) (lf 8117423179721670639676) (lf 974931) (lf 974931))) (node (node (lf 118208171532435) (lf 9060433984) (lf 118208171532435) (lf 118208171532435)) (node (lf 16577257623) (lf 1035930175722225722) (lf 16577257623) (lf 16577257623)) (node (lf 1777753) (lf 1022435875286089788) (lf 1777753) (lf 1777753)) (lf 1153060609606910172)) (node (node (lf 253975) (lf 1117019160351539302) (lf 253975) (lf 253975)) (node (lf 12819325103) (lf 1135020364117311566) (lf 12819325103) (lf 12819325103)) (node (lf 1859747) (lf 8117315066942334484492) (lf 1859747) (lf 1859747)) (lf 3326241))) (node (node (node (lf 1187975) (lf 3457383) (lf 1187975) (lf 1187975)) (node (lf 7046897705) (lf 6443188252) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 1022418280415428628) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 1153018271965249562) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 783713205506916382) (lf 1187857) (lf 1187857)) (node (lf 105015240155303) (lf 837764092986343468) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858317001) (lf 1022418281623388198) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523817079) (lf 1153040265822011472) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393367) (lf 112159112249420) (lf 12416393367) (lf 12416393367)) (node (lf 16711622825) (lf 9371972912422530613306) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057755) (lf 1022431477776384068) (lf 68725987057755) (lf 68725987057755)) (lf 141304291885304)) (node (node (lf 104464276209806) (lf 86867458637852) (lf 104464276209806) (lf 104464276209806)) (node (lf 35738222010417) (lf 9372062999808240975958) (lf 35738222010417) (lf 35738222010417)) (node (lf 108203214755541699262988326) (lf 1153035863212032012) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244337)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 10625756967207180632080) (lf 918829986595848220) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 11953940559313576148996) (lf 1022395190134030348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257893) (lf 1153025967741452302) (lf 15638257893) (lf 15638257893))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 11745452195) (lf 7895990176750040891422) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 1022418280549646358) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248936169) (lf 8117414160427787976742) (lf 17248936169) (lf 17248936169))) (node (node (lf 1812111379) (lf 1035922481221517356) (lf 1812111379) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 9298185928430976794668) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14161584277) (lf 1022435874480783408) (lf 14161584277) (lf 14161584277)) (lf 13872496543863466033208)) (node (node (lf 102265185853578) (lf 1117010364392734806) (lf 102265185853578) (lf 102265185853578)) (node (lf 1548349) (lf 1035953265466703936) (lf 1548349) (lf 1548349)) (node (lf 8523620431) (lf 1044959922079203408) (lf 8523620431) (lf 8523620431)) (lf 3293453))) (node (node (node (lf 172037) (lf 3457357) (lf 172037) (lf 172037)) (node (lf 15369281699) (lf 1144016568389681180) (lf 15369281699) (lf 15369281699)) (node (lf 127008023109831) (lf 1022438071088152588) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 8117315071340380995604) (lf 1958125) (lf 1958125))) (node (node (lf 95117487743115) (lf 95666437472263) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238057828838834188) (lf 1144001175226941470) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 1022420479841370138) (lf 1695823) (lf 1695823)) (node (lf 1153052362330144944) (lf 1153035865627951152) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10268876947) (lf 102263507386426) (lf 10268876947) (lf 10268876947)) (node (lf 12617973924) (lf 1116988373153349678) (lf 12617973924) (lf 12617973924)) (node (lf 119311441748119) (lf 1130522266074546232) (lf 119311441748119) (lf 119311441748119)) (lf 1007707)) (node (node (lf 6241361933) (lf 139646903238752) (lf 6241361933) (lf 6241361933)) (node (lf 138551150198956) (lf 9371981929517390020684) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510288977) (lf 6936642381429482881036) (lf 6510288977) (lf 6510288977)) (lf 3277079))) (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 1135019264605519900) (lf 15503581351) (lf 15503581351)) (node (lf 7047159881) (lf 1022435872199081998) (lf 7047159881) (lf 7047159881)) (node (lf 7315693645) (lf 8117261029244364079126) (lf 7315693645) (lf 7315693645))) (node (node (lf 96216999387275) (lf 9060483100) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488486564) (lf 1026907583170740254) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936862535504150670) (lf 1022420480512458788) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 111830139851395718072385586) (lf 7969930291925018607676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 125353386082368) (lf 1253401) (lf 1253401)) (node (lf 135252279607446) (lf 963872580879171642) (lf 135252279607446) (lf 135252279607446)) (node (lf 12691900407449987383320) (lf 1044959920737026108) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2089087)) (node (node (lf 34636696870935) (lf 1144040757645852679) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551866543) (lf 9372081009808703979598) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 1153018271025725452) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260709))) (node (node (node (lf 1187973) (lf 3342697) (lf 1187973) (lf 1187973)) (node (lf 15637749927) (lf 139646433181724) (lf 15637749927) (lf 15637749927)) (node (lf 13893214411) (lf 1022424877485293588) (lf 13893214411) (lf 13893214411)) (node (lf 8523735143) (lf 8117423161029972967450) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 86870344810526) (lf 5435957263) (lf 5435957263)) (node (lf 96218744414351) (lf 9371783753541599313964) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 1022424878693253158) (lf 14027448465) (lf 14027448465)) (lf 8523800663)) (node (node (lf 14564139161) (lf 1035940073407561804) (lf 14564139161) (lf 14564139161)) (node (lf 34638710399003) (lf 1144026463994478656) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718605853) (lf 1130524465903140932) (lf 68725718605853) (lf 68725718605853)) (lf 3260675)) (node (node (lf 6509813789) (lf 1116979577059786780) (lf 6509813789) (lf 6509813789)) (node (lf 11806208975238779568176) (lf 136347495694426) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 131407143297191) (lf 1153042460281896972) (lf 131407143297191) (lf 131407143297191)) (lf 3211577))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 548869) (lf 548869)) (node (lf 6509797401) (lf 94562295316508) (lf 6509797401) (lf 6509797401)) (node (lf 5033746499) (lf 1035953265466703968) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 6936651389728249266190) (lf 1908841) (lf 1908841))) (node (node (lf 1384593) (lf 3539307) (lf 1384593) (lf 1384593)) (node (lf 15637815465) (lf 139646433230876) (lf 15637815465) (lf 15637815465)) (node (lf 927853687049044106) (lf 1022435872601735188) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449731119) (lf 8117540254620284813338) (lf 7449731119) (lf 7449731119))) (node (node (lf 663569) (lf 1144001175831429150) (lf 663569) (lf 663569)) (node (lf 7010555477762724118670) (lf 918828888426643500) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 1130524463889874982) (lf 6107619411) (lf 6107619411)) (lf 2040055)) (node (node (lf 50031738724379) (lf 113258623877198) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550600218) (lf 117653784674368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861196) (lf 1130517868967493702) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3383707))) (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 1026916379263352860) (lf 11476967587) (lf 11476967587)) (node (lf 15369609413) (lf 1022407284762116108) (lf 15369609413) (lf 15369609413)) (node (lf 15638241449) (lf 1153049057485979662) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 7600896314765679738910) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306960662733) (lf 1130517865746268182) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040730801) (lf 8560118009296671146032) (lf 16040730801) (lf 16040730801))) (node (node (lf 10403094675) (lf 918829990421299246) (lf 10403094675) (lf 10403094675)) (node (lf 11879702697) (lf 837765194645454894) (lf 11879702697) (lf 11879702697)) (node (lf 120960776290500) (lf 140749300326448) (lf 120960776290500) (lf 120960776290500)) (lf 141303956185305)) (node (node (lf 4093878299) (lf 136347495645191) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860077) (lf 1144052852273938496) (lf 68723570860077) (lf 68723570860077)) (node (lf 6107619359) (lf 140752723837016) (lf 6107619359) (lf 6107619359)) (lf 3260687))) (node (node (node (lf 1351813) (lf 3260753) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 125351036977180) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1022398488803180558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 7010609506107596963860) (lf 1958115) (lf 1958115))) (node (node (lf 918813498284261508) (lf 94566925828124) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460059301) (lf 9298086841542593069086) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465167) (lf 1022431474957811738) (lf 5436465167) (lf 5436465167)) (node (lf 974965) (lf 7969840217733447778360) (lf 974965) (lf 974965))) (node (node (lf 84023517438318590189256710) (lf 1026922978548154426) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819308695) (lf 9371981913024715604014) (lf 12819308695) (lf 12819308695)) (node (lf 135804116066455) (lf 140754334187576) (lf 135804116066455) (lf 135804116066455)) (lf 2072701)) (node (node (lf 1302559) (lf 1117018060839911524) (lf 1302559) (lf 1302559)) (node (lf 35738356146207) (lf 9298122896727891165262) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510288977) (lf 6493947545257412608012) (lf 6510288977) (lf 6510288977)) (lf 3244315))) (node (node (node (lf 204817) (lf 3318163) (lf 204817) (lf 204817)) (node (lf 3825541159) (lf 1135020364117164060) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 140754333843470) (lf 14027399365) (lf 14027399365)) (node (lf 1941733) (lf 8117414151631694954518) (lf 1941733) (lf 1941733))) (node (node (lf 113811198697611) (lf 126452897726492) (lf 113811198697611) (lf 113811198697611)) (node (lf 1433647) (lf 8486529181489698734110) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1022435873675477028) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 1153049060572987452) (lf 2056403) (lf 2056403))) (node (node (lf 204821) (lf 136347495432199) (lf 204821) (lf 204821)) (node (lf 1405158271937216536) (lf 1144016568389943354) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 16711885001) (lf 1022435875420307518) (lf 16711885001) (lf 16711885001)) (lf 1153061709118619838)) (node (node (lf 2080563215) (lf 1144050653854679160) (lf 2080563215) (lf 2080563215)) (node (lf 140200551768223) (lf 1144031961552732246) (lf 140200551768223) (lf 140200551768223)) (node (lf 1062977070778040484) (lf 1153024868095590412) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227943)))) (node (node (node (node (lf 548871) (lf 3522875) (lf 548871) (lf 548871)) (node (lf 6510092313) (lf 94564442800156) (lf 6510092313) (lf 6510092313)) (node (lf 14161600707) (lf 1144040757645852768) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 1153003977508569102) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1646761) (lf 3473779) (lf 1646761) (lf 1646761)) (node (lf 3154485291) (lf 1117019159478976540) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 1044959918052671508) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958063) (lf 1153018272636338212) (lf 1958063) (lf 1958063))) (node (node (lf 14026940559) (lf 94567060209708) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 9371909854331165917228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 1022418282294476848) (lf 14430134467) (lf 14430134467)) (lf 16577781975)) (node (node (lf 85232590957989897477251090) (lf 1117005966212005966) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 103916399583387) (lf 6443188288) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510305367) (lf 1044959921408114758) (lf 6510305367) (lf 6510305367)) (lf 3260681))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 55528357404707) (lf 1144009971319816220) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687948871) (lf 1022420478901846028) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 7010456383720266088468) (lf 909421) (lf 909421))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 9371783745845017919518) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 1044959918186889238) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248919729) (lf 8560136023695180660784) (lf 17248919729) (lf 17248919729))) (node (node (lf 14161240211) (lf 95666437832750) (lf 14161240211) (lf 14161240211)) (node (lf 797232803100295312) (lf 7896134300734210031662) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 120960776175764) (lf 1022420481854636088) (lf 120960776175764) (lf 120960776175764)) (lf 1153058410315186392)) (node (node (lf 51129237069845) (lf 125351037239301) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311901) (lf 1135019264605634636) (lf 68723839311901) (lf 68723839311901)) (node (lf 8523538511) (lf 140752723869788) (lf 8523538511) (lf 8523538511)) (lf 3227925))) (node (node (node (lf 188423) (lf 3211609) (lf 188423) (lf 188423)) (node (lf 10847144904496058220550) (lf 139646432968732) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 1022408384407977998) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 1153025968144105492) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 8926003228) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 9150548917749667250206) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 1022438072027676698) (lf 114912858300559) (lf 114912858300559)) (node (lf 958515) (lf 8117423177522647384120) (lf 958515) (lf 958515))) (node (node (lf 10671562903) (lf 112159112134720) (lf 10671562903) (lf 10671562903)) (node (lf 12819161239) (lf 102260621705274) (lf 12819161239) (lf 12819161239)) (node (lf 9076770979996205891734) (lf 1130512370738184252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050138345532)) (node (node (lf 253979) (lf 1144039658604183652) (lf 253979) (lf 253979)) (node (lf 69823216705583) (lf 1144027563506221134) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 1153006176397639692) (lf 1876195) (lf 1876195)) (lf 3211553))) (node (node (node (lf 598041) (lf 3424613) (lf 598041) (lf 598041)) (node (lf 7046766629) (lf 1117010363385823260) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 1022408384810631188) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 8117306067439661121562) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 139646903238684) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943850287122169894) (lf 9372062969021915398174) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632502292496) (lf 140752723410980) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121131109) (lf 1153035866970128452) (lf 8121131109) (lf 8121131109))) (node (node (lf 729113) (lf 139646903238720) (lf 729113) (lf 729113)) (node (lf 1515689) (lf 1135009369001033786) (lf 1515689) (lf 1515689)) (node (lf 104576584816600607743361050) (lf 140752723623998) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 17249067261)) (node (node (lf 105014031999119) (lf 837756396002066460) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356228145) (lf 1135024762163822678) (lf 35738356228145) (lf 35738356228145)) (node (lf 57731273252903) (lf 1153029266142167052) (lf 57731273252903) (lf 57731273252903)) (lf 3457325)))) (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (node (lf 10625756967207314882584) (lf 1144008871808172060) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 55530505183301) (lf 9371981942711529554020) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282128667113555558440) (lf 1153018271159943182) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (node (lf 11611234467) (lf 1144052852273938460) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947084) (lf 1022407285433204758) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718415) (lf 8117450188125295378468) (lf 17114718415) (lf 17114718415))) (node (node (lf 936845489248256140) (lf 94566926204972) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737416605737) (lf 1116987273641721900) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564352149) (lf 1022425978875985968) (lf 14564352149) (lf 14564352149)) (lf 66527500640313)) (node (node (lf 837756402512576650) (lf 117656804655190) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227824150619963546) (lf 136347495694400) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510272591) (lf 1130522267685158992) (lf 6510272591) (lf 6510272591)) (lf 3195149))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923201055662084) (lf 102261024309276) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 98531217821735768226848774) (lf 1022431474018287628) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909355) (lf 1153006176934510612) (lf 909355) (lf 909355))) (node (node (lf 81000833945388945089052676) (lf 3473791) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90671650296583557193433100) (lf 86867861569566) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 1022408385213284378) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638077617) (lf 7969876242132420296752) (lf 15638077617) (lf 15638077617))) (node (node (lf 1243006692703223812) (lf 1116988374025961518) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12685090965) (lf 1135002771931217966) (lf 12685090965) (lf 12685090965)) (node (lf 48934106488855) (lf 1022431476971077688) (lf 48934106488855) (lf 48934106488855)) (lf 2056315)) (node (node (lf 4093878293) (lf 136348502524000) (lf 4093878293) (lf 4093878293)) (node (lf 16980091067) (lf 1117004865827766348) (lf 16980091067) (lf 16980091067)) (node (lf 12913288357932064948254) (lf 5682263784414951669772) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3162391))) (node (node (node (lf 1237127) (lf 3342681) (lf 1237127) (lf 1237127)) (node (lf 15503532199) (lf 1026932871938015260) (lf 15503532199) (lf 15503532199)) (node (lf 7047028805) (lf 1022424877082640398) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 1153042460818767892) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723237347941498886) (lf 9060433948) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304007577741) (lf 1026907583170691102) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 1022408385884373028) (lf 113813078204559) (lf 113813078204559)) (node (lf 974899) (lf 1153025970828460092) (lf 974899) (lf 974899))) (node (node (lf 14429642899) (lf 8926265408) (lf 14429642899) (lf 14429642899)) (node (lf 104465954029718) (lf 1135009369000771642) (lf 104465954029718) (lf 104465954029718)) (node (lf 66526963769431) (lf 1130522266342981692) (lf 66526963769431) (lf 66526963769431)) (lf 1153060609606910140)) (node (node (lf 4228112399) (lf 1135033558995271782) (lf 4228112399) (lf 4228112399)) (node (lf 12819325087) (lf 1144027563506270286) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 6936768482219049484300) (lf 1876069) (lf 1876069)) (lf 3178789))) (node (node (node (lf 1253511) (lf 3211625) (lf 1253511) (lf 1253511)) (node (lf 11342766245) (lf 125351037190172) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 1130504671472320532) (lf 5302231115) (lf 5302231115)) (node (lf 16980484269) (lf 8117396139432208695322) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 86870478815262) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 837764095133827116) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 1022420480646676518) (lf 14027448525) (lf 14027448525)) (node (lf 8121147495) (lf 1153042464845299792) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877015) (lf 112159112298572) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 9372062984415078187066) (lf 16711622809) (lf 16711622809)) (node (lf 53332555816989) (lf 1130517868833275972) (lf 53332555816989) (lf 53332555816989)) (lf 3162371)) (node (node (lf 104464276177038) (lf 86867861291036) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362575929) (lf 9372081014206750490710) (lf 4362575929) (lf 4362575929)) (node (lf 131407277777063) (lf 8117540246923703418892) (lf 131407277777063) (lf 131407277777063)) (lf 3260721)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 927837185984806940) (lf 2617548835) (lf 2617548835)) (node (lf 13758931139) (lf 1022398488668962828) (lf 13758931139) (lf 13758931139)) (node (lf 16712016103) (lf 8117459183229922230286) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 12550791339) (lf 783713203023888414) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 1022420479572934678) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040927441) (lf 1153024869840420902) (lf 16040927441) (lf 16040927441))) (node (node (lf 1812127763) (lf 1135001673158066220) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 9371972904725949218860) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832836805) (lf 1130522265537675312) (lf 14832836805) (lf 14832836805)) (lf 141303956299993)) (node (node (lf 102264984453258) (lf 1144031962157006934) (lf 102264984453258) (lf 102264984453258)) (node (lf 35738222026797) (lf 1135032458745249856) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510207007) (lf 140752723771472) (lf 6510207007) (lf 6510207007)) (lf 3326221))) (node (node (node (lf 303109) (lf 3490125) (lf 303109) (lf 303109)) (node (lf 11611218085) (lf 112155286831132) (lf 11611218085) (lf 11611218085)) (node (lf 7896134315035445444742) (lf 1130524462145044492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 6936768486617095995412) (lf 1941731) (lf 1941731))) (node (node (lf 112709673787531) (lf 125353386082309) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238059478307602444) (lf 7896134291938117009438) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465227) (lf 1130506870898262042) (lf 5436465227) (lf 5436465227)) (node (lf 1071986469257216176) (lf 1153040263674527792) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1220755) (lf 102263641604154) (lf 1220755) (lf 1220755)) (node (lf 12617973908) (lf 1135002771931267118) (lf 12617973908) (lf 12617973908)) (node (lf 135804250415303) (lf 1022438074040942648) (lf 135804250415303) (lf 135804250415303)) (lf 1007675)) (node (node (lf 6241624093) (lf 139646433230855) (lf 6241624093) (lf 6241624093)) (node (lf 1564735) (lf 9372062994310682837068) (lf 1564735) (lf 1564735)) (node (lf 794713) (lf 7010429357724455305228) (lf 794713) (lf 794713)) (lf 3293463))) (node (node (node (lf 139271) (lf 3539291) (lf 139271) (lf 139271)) (node (lf 8486285992611741450374) (lf 1144026463994478620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 1022438071222370318) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 1153006177068728342) (lf 7315693613) (lf 7315693613))) (node (node (lf 96217938927759) (lf 125353251864604) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707655931444491223180) (lf 1035914782559698974) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781587041621250719886) (lf 1022421580024102948) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056439) (lf 1153035866433257532) (lf 2056439) (lf 2056439))) (node (node (lf 1677910037) (lf 126452763508800) (lf 1677910037) (lf 1677910037)) (node (lf 135252682260630) (lf 963872581281824826) (lf 135252682260630) (lf 135252682260630)) (node (lf 14564384969) (lf 1130531062436134972) (lf 14564384969) (lf 14564384969)) (lf 14093884496544902529086)) (node (node (lf 2080595991) (lf 1144040758250029158) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866527) (lf 117654187360342) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678058756990325784612) (lf 8117396131735627300876) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3309861))) (node (node (node (lf 1253509) (lf 3359083) (lf 1253509) (lf 1253509)) (node (lf 11879653541) (lf 125351037239324) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 1022425976996937748) (lf 13758980291) (lf 13758980291)) (node (lf 7449927759) (lf 1153025968546758682) (lf 7449927759) (lf 7449927759))) (node (node (lf 139277) (lf 86870479028254) (lf 139277) (lf 139277)) (node (lf 105015105904783) (lf 94564442964012) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432137) (lf 1022425978204897318) (lf 14027432137) (lf 14027432137)) (lf 7986798679)) (node (node (lf 972878684850667668) (lf 1117004866700378188) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 33539064487963) (lf 963883575726948416) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725987057741) (lf 1044959921273897028) (lf 68725987057741) (lf 68725987057741)) (lf 3326211)) (node (node (lf 6509813785) (lf 1134993975837704220) (lf 6509813785) (lf 6509813785)) (node (lf 1597507) (lf 138546787385434) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 1153002877996924942) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227961))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 90119) (lf 90119)) (node (lf 4362313745) (lf 918828887084204060) (lf 4362313745) (lf 4362313745)) (node (lf 13356277955) (lf 1117018059967332448) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 7969669057857863204878) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1646737) (lf 3285391) (lf 1646737) (lf 1646737)) (node (lf 15637881001) (lf 1035953265466703900) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 1130522263658627092) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 8560280126788628873242) (lf 1958119) (lf 1958119))) (node (node (lf 5436219409) (lf 783720902088310828) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 9371864818334892130348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761491) (lf 1044959919260631078) (lf 1761491) (lf 1761491)) (lf 17114783975)) (node (node (lf 50031738740763) (lf 113258758094926) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124557991190806554) (lf 117654187327552) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 105181121531399715726917660) (lf 1022435875957178438) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 3178761))) (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 1035923578652311580) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1022408384273760268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016073) (lf 8117243013746342936596) (lf 16712016073) (lf 16712016073))) (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 7896044219945569435678) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 1022435872735952918) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248919785) (lf 1153022671488221232) (lf 17248919785) (lf 17248919785))) (node (node (lf 14161191059) (lf 927837189676056622) (lf 14161191059) (lf 14161191059)) (node (lf 11879702673) (lf 95663954591790) (lf 11879702673) (lf 11879702673)) (node (lf 120960776290452) (lf 140752723509296) (lf 120960776290452) (lf 120960776290452)) (lf 141303956185273)) (node (node (lf 6241361947) (lf 138547525812314) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860061) (lf 927853679867445324) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523571279) (lf 140754334449752) (lf 8523571279) (lf 8523571279)) (lf 3326223))) (node (node (node (lf 1613957) (lf 3293521) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 126450682822684) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 1022399588314824718) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 8117414150532183326740) (lf 2056431) (lf 2056431))) (node (node (lf 7527046280383705464964) (lf 95666437472284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 9371873817837565493278) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302181903) (lf 1130517866014703642) (lf 5302181903) (lf 5302181903)) (node (lf 1007733) (lf 8117414170323392626744) (lf 1007733) (lf 1007733))) (node (node (lf 10256777027746147745798) (lf 1026922978682372154) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454265) (lf 9372062977818008420398) (lf 16577454265) (lf 16577454265)) (node (lf 1108004270019068102) (lf 1022421581634715708) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 14020088513050675347548)) (node (node (lf 2080595991) (lf 1135032459349426276) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956079) (lf 9371909873022863589454) (lf 69823350956079) (lf 69823350956079)) (node (lf 1859683) (lf 6789095450437302304780) (lf 1859683) (lf 1859683)) (lf 3277083))) (node (node (node (lf 335889) (lf 3514795) (lf 335889) (lf 335889)) (node (lf 7046766631) (lf 1144027563506122780) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 1022399588717477908) (lf 14564270277) (lf 14564270277)) (node (lf 2072813) (lf 1153024868766679062) (lf 2072813) (lf 2072813))) (node (node (lf 113811198828687) (lf 136348368306204) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994343) (lf 9371972897029367824414) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 1022438072698765348) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 8117504245614475083838) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 138547391594560) (lf 3825410069) (lf 3825410069)) (node (lf 1405189058262794264) (lf 1026922976333529146) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16711884953) (lf 1022438074443595838) (lf 16711884953) (lf 16711884953)) (lf 1153061709118554302)) (node (node (lf 87421577519247) (lf 1144052852743716988) (lf 87421577519247) (lf 87421577519247)) (node (lf 1144019321196232862) (lf 1026938369496318038) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1044961022799544484) (lf 8117423153333391573004) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3260711)))) (node (node (node (node (lf 155659) (lf 3195197) (lf 155659) (lf 155659)) (node (lf 6510092305) (lf 1026915279751708700) (lf 6510092305) (lf 6510092305)) (node (lf 14161633475) (lf 1135043453861691488) (lf 14161633475) (lf 14161633475)) (node (lf 66527500754985) (lf 7010456380421731205134) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7379454317793767374980) (lf 3252619) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 1135033558256893980) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140365) (lf 140752723279892) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718439) (lf 8117396144929766834212) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 918828890909671468) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959233624260750) (lf 94564443177004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1022420481317765168) (lf 14430134419) (lf 14430134419)) (lf 2023655)) (node (node (lf 85232590957989897477251082) (lf 1144027563976278094) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911211163) (lf 136347495645248) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510305359) (lf 140752723689542) (lf 6510305359) (lf 6510305359)) (lf 3293449))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 10773096719422698307588) (lf 102258876825628) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98530627489893313900199942) (lf 1022421578413490188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 7305604288900155785236) (lf 893003) (lf 893003))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 927828389891932190) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132676) (lf 140752723296278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906513073) (lf 1153024870511509552) (lf 15906513073) (lf 15906513073))) (node (node (lf 945840594210685075) (lf 95666437881902) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3959840803) (lf 963865983809404974) (lf 3959840803) (lf 3959840803)) (node (lf 1761367) (lf 1022421581366280248) (lf 1761367) (lf 1761367)) (lf 1153058410315186360)) (node (node (lf 51129237069837) (lf 125353251864672) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570745373) (lf 1144026463994593356) (lf 68723570745373) (lf 68723570745373)) (node (lf 5839118367) (lf 140754334482524) (lf 5839118367) (lf 5839118367)) (lf 3277077))) (node (node (node (lf 319495) (lf 3227993) (lf 319495) (lf 319495)) (node (lf 10847144907794660253702) (lf 927853678659469340) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028807) (lf 1022413881966198798) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 8117459186528457113620) (lf 1859755) (lf 1859755))) (node (node (lf 43433863667727) (lf 4295196679) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304007577765) (lf 9298122870339612098590) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967751) (lf 1130524463084568602) (lf 131405666967751) (lf 131405666967751)) (node (lf 1007735) (lf 1153025970560024632) (lf 1007735) (lf 1007735))) (node (node (lf 14429659287) (lf 117656670355520) (lf 14429659287) (lf 14429659287)) (node (lf 16577454247) (lf 102261024358458) (lf 16577454247) (lf 16577454247)) (node (lf 1108004270018969750) (lf 1022431477239513148) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 114852565098911132447113276)) (node (node (lf 2080563215) (lf 1144039658134208519) (lf 2080563215) (lf 2080563215)) (node (lf 69823216607263) (lf 1026933971449806926) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892579) (lf 8117306059743079727116) (lf 1892579) (lf 1892579)) (lf 3244321))) (node (node (node (lf 598057) (lf 3457381) (lf 598057) (lf 598057)) (node (lf 3825606697) (lf 1135024762163740700) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 1022413882368851988) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 8117315074638915878938) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574581174406) (lf 139646432673799) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91277957943850287122169870) (lf 9372080983420424912926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396644407632502259728) (lf 140754334023716) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389566565) (lf 1153042464039993412) (lf 8389566565) (lf 8389566565))) (node (node (lf 5973155865) (lf 139646432968711) (lf 5973155865) (lf 5973155865)) (node (lf 1515673) (lf 1144016568389992506) (lf 1515673) (lf 1515673)) (node (lf 1810525) (lf 140754334236734) (lf 1810525) (lf 1810525)) (lf 17249067257)) (node (node (lf 87421510402190) (lf 927828389891653660) (lf 87421510402190) (lf 87421510402190)) (node (lf 4362592313) (lf 1144031961552781398) (lf 4362592313) (lf 4362592313)) (node (lf 108203214782563847118798918) (lf 8117459182130410602508) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327)))) (node (node (node (node (lf 548883) (lf 3309887) (lf 548883) (lf 548883)) (node (lf 10625756967207314882576) (lf 837765192095219740) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 11953832472922519257092) (lf 9372063007504822370404) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282196222757367775272) (lf 1153022669206519822) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1812062219) (lf 3449251) (lf 1812062219) (lf 1812062219)) (node (lf 12550774955) (lf 9371720695450234617886) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939107644646129676) (lf 1022408384944848918) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718383) (lf 1153018272770555942) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 94566926254124) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 1135001672419639340) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832787653) (lf 1022431476434206768) (lf 14832787653) (lf 14832787653)) (lf 13872496543863466164312)) (node (node (lf 86871821664394) (lf 1026938371845161046) (lf 86871821664394) (lf 86871821664394)) (node (lf 1126003273486385306) (lf 138546787385408) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8523620439) (lf 1022438075651555408) (lf 8523620439) (lf 8523620439)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 1035930175722176540) (lf 95119098552483) (lf 95119098552483)) (node (lf 118211393167559) (lf 1022435872064864268) (lf 118211393167559) (lf 118211393167559)) (node (lf 614443) (lf 7231862348601457147924) (lf 614443) (lf 614443))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 1035914782559436830) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 1022413882771505178) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248690353) (lf 1153029268558086192) (lf 17248690353) (lf 17248690353))) (node (node (lf 1243008891726479364) (lf 1116988373152940039) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12416491669) (lf 1026916379263762478) (lf 12416491669) (lf 12416491669)) (node (lf 5839052823) (lf 1130517868027969592) (lf 5839052823) (lf 5839052823)) (lf 1024123)) (node (node (lf 6241361941) (lf 138547391594592) (lf 6241361941) (lf 6241361941)) (node (lf 139100906021037) (lf 1135019264605683788) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321745) (lf 6051198665889813790732) (lf 6510321745) (lf 6510321745)) (lf 3211543))) (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 1035940071326973980) (lf 11745419427) (lf 11745419427)) (node (lf 5973352521) (lf 1022425976594284558) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 6936669408524805292054) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370723245044590043142) (lf 8926265372) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915460010125) (lf 1134993975838195742) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 1022413883442593828) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 1153029269363392572) (lf 811059) (lf 811059))) (node (node (lf 14429708439) (lf 6442975239) (lf 14429708439) (lf 14429708439)) (node (lf 135252682408102) (lf 1144016568389730362) (lf 135252682408102) (lf 135252682408102)) (node (lf 12691792317210438467608) (lf 1022438074309378108) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1153060609606779068)) (node (node (lf 253967) (lf 1144040757645852677) (lf 253967) (lf 253967)) (node (lf 17114325179) (lf 9371972923417646891086) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 7674638245168773726220) (lf 57731139018789) (lf 57731139018789)) (lf 3195173))) (node (node (node (lf 1384583) (lf 3228009) (lf 1384583) (lf 1384583)) (node (lf 11879653543) (lf 136347495645212) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 1022420479438716948) (lf 6107537483) (lf 6107537483)) (node (lf 15906480301) (lf 8117414153830718210074) (lf 15906480301) (lf 15906480301))) (node (node (lf 139279) (lf 927828393717252126) (lf 139279) (lf 139279)) (node (lf 131403519221927) (lf 8412553061706957799468) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858316945) (lf 1130506871703568422) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147479) (lf 1153042465382170712) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393365) (lf 112156629106695) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 9372080998813587701818) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605901) (lf 1022435875822960708) (lf 68725718605901) (lf 68725718605901)) (lf 3195139)) (node (node (lf 855771350710796430) (lf 1026907583170199580) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575921) (lf 125351037239386) (lf 4362575921) (lf 4362575921)) (node (lf 135805324288199) (lf 1153040261258608652) (lf 135805324288199) (lf 135805324288199)) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 963865983540641820) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 1130484879725854732) (lf 15369543875) (lf 15369543875)) (node (lf 15638257833) (lf 1153030365788028942) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 8486285987109820284958) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849485) (lf 1022424877619511318) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040927409) (lf 6936804530807277813808) (lf 16040927409) (lf 16040927409))) (node (node (lf 3422740499) (lf 1144008872278605868) (lf 3422740499) (lf 3422740499)) (node (lf 11215908654132681310224) (lf 9371981911925203976236) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832836757) (lf 1022438073504071728) (lf 14832836757) (lf 14832836757)) (lf 141303956299961)) (node (node (lf 837756402512576650) (lf 8926265434) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738222026781) (lf 1144039658134208576) (lf 35738222026781) (lf 35738222026781)) (node (lf 8523620383) (lf 140754334384208) (lf 8523620383) (lf 8523620383)) (lf 3162383))) (node (node (node (lf 565253) (lf 3490127) (lf 565253) (lf 565253)) (node (lf 15369314469) (lf 117653516058652) (lf 15369314469) (lf 15369314469)) (node (lf 8486430125394151096454) (lf 1044959917515800588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 8117360107336654782484) (lf 2056429) (lf 2056429))) (node (node (lf 112711552835723) (lf 126452897726469) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292645) (lf 927828390697353246) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 1022421579353014298) (lf 5436465223) (lf 5436465223)) (node (lf 1153052362329948336) (lf 8560280138883256778800) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1253525) (lf 918836587491065914) (lf 1253525) (lf 1253525)) (node (lf 12349374612) (lf 1144009971320225838) (lf 12349374612) (lf 12349374612)) (node (lf 119311441649815) (lf 1130524465097834552) (lf 119311441649815) (lf 119311441649815)) (lf 2072827)) (node (node (lf 33537050976269) (lf 139647037456480) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738356244527) (lf 9372081008709192351820) (lf 35738356244527) (lf 35738356244527)) (node (lf 794705) (lf 8117234002149041668108) (lf 794705) (lf 794705)) (lf 3326231))) (node (node (node (lf 204807) (lf 3244381) (lf 204807) (lf 204807)) (node (lf 1384489) (lf 963883575726948380) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1130524462279262222) (lf 14027399367) (lf 14027399367)) (node (lf 8389501005) (lf 6936768487716607623190) (lf 8389501005) (lf 8389501005))) (node (node (lf 113810124972175) (lf 125351036682247) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488486540) (lf 1116979577060327454) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071971074416656526) (lf 1022424878559035428) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023651) (lf 8117540273311982485564) (lf 2023651) (lf 2023651))) (node (node (lf 204823) (lf 126452897726528) (lf 204823) (lf 204823)) (node (lf 1515577) (lf 9298122885732774887482) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 140752723607612) (lf 16711885015) (lf 16711885015)) (lf 141304358953151)) (node (node (lf 2080595983) (lf 1135043454465704056) (lf 2080595983) (lf 2080595983)) (node (lf 12819226783) (lf 1026938369496268886) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076771388835266596) (lf 1153022669072302092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326245))) (node (node (node (lf 1384581) (lf 3391851) (lf 1384581) (lf 1384581)) (node (lf 12416524453) (lf 126450683084828) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 1130512368053829652) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 8117450182627737239578) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 86870344859678) (lf 3288473613) (lf 3288473613)) (node (lf 105015105872015) (lf 1026915279751872556) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 1022431475763118118) (lf 14027432081) (lf 14027432081)) (lf 17114800375)) (node (node (lf 1269787) (lf 1135019265209892940) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 113255738097728) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332555702301) (lf 140752723673156) (lf 53332555702301) (lf 53332555702301)) (lf 3416479)) (node (node (lf 4362330129) (lf 1144001175226662940) (lf 4362330129) (lf 4362330129)) (node (lf 4765294659) (lf 139646433230938) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 5682272792713718054926) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277113))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 155655) (lf 155655)) (node (lf 6509797393) (lf 963864884028997660) (lf 6509797393) (lf 6509797393)) (node (lf 13624713411) (lf 1144039658134208608) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 8117243010447808053262) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1384601) (lf 3482023) (lf 1384601) (lf 1384601)) (node (lf 8560118009301034123428) (lf 1117018059967332380) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 1022438071625023508) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089199) (lf 1153042461221421082) (lf 2089199) (lf 2089199))) (node (node (lf 9731956877) (lf 837764097751072812) (lf 9731956877) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 963864884297777196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728707) (lf 140752723427366) (lf 1728707) (lf 1728707)) (lf 17114783959)) (node (node (lf 50031738707979) (lf 113258623926350) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559979) (lf 1135024762163740736) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980353229) (lf 1130522267014070342) (lf 16980353229) (lf 16980353229)) (lf 3211529))) (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 1017906985415508131) (lf 1116988373152940060) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1630279) (lf 1022413881831981068) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 6493947549655459119124) (lf 16712016041) (lf 16712016041))) (node (node (lf 11476885643) (lf 3506557) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 837756398552432670) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 1022438071759241238) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906709713) (lf 7969840213335401267248) (lf 15906709713) (lf 15906709713))) (node (node (lf 10403111059) (lf 963865986695086126) (lf 10403111059) (lf 10403111059)) (node (lf 11879686313) (lf 1144009971319963694) (lf 11879686313) (lf 11879686313)) (node (lf 118761350267028) (lf 140749300523056) (lf 118761350267028) (lf 118761350267028)) (lf 141303956054201)) (node (node (lf 15944730714125) (lf 139646903238746) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221912093) (lf 963882476886474828) (lf 35738221912093) (lf 35738221912093)) (node (lf 6107553823) (lf 1044959922884509788) (lf 6107553823) (lf 6107553823)) (lf 3178773))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (node (lf 10846892702916925472774) (lf 136347495432220) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4899528773) (lf 1022401787338113038) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 1153024868632461332) (lf 1958091) (lf 1958091))) (node (node (lf 918828891447050372) (lf 95666571690012) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460059277) (lf 963857187716382750) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364581849158054887438) (lf 1022435873004388378) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958563) (lf 8560136028093227171896) (lf 958563) (lf 958563))) (node (node (lf 10256777031044749778950) (lf 1116994971095728186) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416508055) (lf 9372080992216517935150) (lf 12416508055) (lf 12416508055)) (node (lf 972895731106496662) (lf 1022424880169648188) (lf 972895731106496662) (lf 972895731106496662)) (lf 14020088513050675347516)) (node (node (lf 2080595983) (lf 1135032459483644004) (lf 2080595983) (lf 2080595983)) (node (lf 69823350956063) (lf 113256140849230) (lf 69823350956063) (lf 69823350956063)) (node (lf 827491) (lf 6936669403027247153164) (lf 827491) (lf 827491)) (lf 3490077))) (node (node (node (lf 598033) (lf 3375461) (lf 598033) (lf 598033)) (node (lf 3288670245) (lf 117653784674332) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 1022401787740766228) (lf 15638012101) (lf 15638012101)) (node (lf 1941709) (lf 8117423158830949711894) (lf 1941709) (lf 1941709))) (node (node (lf 6420178585566483398790) (lf 136347495137287) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 9298194927933650157598) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632502292552) (lf 1130524463755657252) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 137455464104146) (lf 8560280146579838173246) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 5972893717) (lf 138547525812288) (lf 5972893717) (lf 5972893717)) (node (lf 11511308769138242289688) (lf 1035930175722487866) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1117012018962432152) (lf 1130524465500487742) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1148555360443678910)) (node (node (lf 105014032031895) (lf 1144052852877934716) (lf 105014032031895) (lf 105014032031895)) (node (lf 35738356260913) (lf 1035945568885276758) (lf 35738356260913) (lf 35738356260913)) (node (lf 1062975421309026468) (lf 1153025967607234572) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3309863)))) (node (node (node (node (lf 286731) (lf 3244349) (lf 286731) (lf 286731)) (node (lf 10625612833327407104016) (lf 1035922479140667420) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 8338874188302428700867) (lf 1144050653250650208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738633) (lf 1153006176531857422) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 3959808043) (lf 1144040757645852700) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 140754333892628) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 8117414159328276348964) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 927836090164428844) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 1144008871808548908) (lf 1450033) (lf 1450033)) (node (lf 14832836819) (lf 1022421580829409328) (lf 14832836819) (lf 14832836819)) (lf 2023639)) (node (node (lf 102815008776339) (lf 1144027564110495822) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004373065261226) (lf 139646433181760) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8523620443) (lf 140754334302278) (lf 8523620443) (lf 8523620443)) (lf 3326217))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 963872580610506780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1022424876948422668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 7674539170375017906196) (lf 892971) (lf 892971))) (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124849165) (lf 963857187447767070) (lf 33538124849165) (lf 33538124849165)) (node (lf 8117504253868195217548) (lf 140754333909014) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248886993) (lf 8117423173124600873008) (lf 17248886993) (lf 17248886993))) (node (node (lf 1220629) (lf 1026916381478387758) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 963865984212058158) (lf 3959840787) (lf 3959840787)) (node (lf 5973401671) (lf 1022424879901212728) (lf 5973401671) (lf 5973401671)) (lf 1153058410315055288)) (node (node (lf 51131384569883) (lf 125353386082400) (lf 51131384569883) (lf 51131384569883)) (node (lf 11658900736126696652828) (lf 1026932871938179148) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 8523538463) (lf 140753059471464) (lf 8523538463) (lf 8523538463)) (lf 3293461))) (node (node (node (lf 581639) (lf 3277145) (lf 581639) (lf 581639)) (node (lf 11342766243) (lf 112156226453532) (lf 11342766243) (lf 11342766243)) (node (lf 5436416069) (lf 1022418280012775438) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 8117504222524730900500) (lf 2056395) (lf 2056395))) (node (node (lf 81604190059559036492267526) (lf 9060220956) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511117) (lf 9371909846634584522782) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 1044959918455324698) (lf 114912858267791) (lf 114912858267791)) (node (lf 974947) (lf 1153042463234687032) (lf 974947) (lf 974947))) (node (node (lf 10671546515) (lf 8926216256) (lf 10671546515) (lf 10671546515)) (node (lf 16577454231) (lf 1026922976333267002) (lf 16577454231) (lf 16577454231)) (node (lf 1108003719927611542) (lf 1130517868296405052) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304224522429)) (node (node (lf 4228112407) (lf 1144039658738401380) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893935505438) (lf 1117005965339394126) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1859779) (lf 1153011673955860492) (lf 1859779) (lf 1859779)) (lf 3277089))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 1144031961552699420) (lf 7046832169) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 1130500273425743892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676909) (lf 8117360110635189665818) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574514024582) (lf 139647037456412) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 783720899605282860) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396644407632368042000) (lf 1022413883576811558) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023543) (lf 8117540284307098763344) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 139647037456448) (lf 10268893333) (lf 10268893333)) (node (lf 2039993) (lf 9298185936127558189114) (lf 2039993) (lf 2039993)) (node (lf 53332555817037) (lf 1022425980218163268) (lf 53332555817037) (lf 53332555817037)) (lf 17249050873)) (node (node (lf 104464276209814) (lf 963857187447488540) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362592305) (lf 9371972927815693402198) (lf 4362592305) (lf 4362592305)) (node (lf 108203214782563847118798886) (lf 8117504218126684389388) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211569)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207314849808) (lf 95661806960668) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 97926681079912863791333380) (lf 9372063008604333998182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757233557544) (lf 1153024868229808142) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5033385995) (lf 3473785) (lf 5033385995) (lf 5033385995)) (node (lf 11611234443) (lf 7600842271570151194654) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301387) (lf 1022413882503069718) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040714415) (lf 1153022670817132582) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 1026915281966759980) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 1144008871808598060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832787605) (lf 1130517867491098672) (lf 14832787605) (lf 14832787605)) (lf 13872496543863466164280)) (node (node (lf 102265185853586) (lf 1035945571099918422) (lf 102265185853586) (lf 102265185853586)) (node (lf 1126004372998013082) (lf 139646433230912) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510272543) (lf 1130524466708447312) (lf 6510272543) (lf 6510272543)) (lf 3260685))) (node (node (node (lf 106501) (lf 3375437) (lf 106501) (lf 106501)) (node (lf 11611185315) (lf 1135009369000722460) (lf 11611185315) (lf 11611185315)) (node (lf 127007486173379) (lf 1130522263121756172) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 8117306064141126238228) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000834017453136398098436) (lf 3539327) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90673421238059478307651596) (lf 1134993975837982750) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 1022418280818081818) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153052362330144976) (lf 1153030368069730352) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1243008891927830532) (lf 1144009971790233646) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12684927125) (lf 1035923578652721198) (lf 12684927125) (lf 12684927125)) (node (lf 119311441748167) (lf 1022435875017654328) (lf 119311441748167) (lf 119311441748167)) (lf 1040507)) (node (node (lf 4093878285) (lf 138547525812320) (lf 4093878285) (lf 4093878285)) (node (lf 16980091053) (lf 1144026463994642508) (lf 16980091053) (lf 16980091053)) (node (lf 794717) (lf 6493920523659648335884) (lf 794717) (lf 794717)) (lf 3227927))) (node (node (node (lf 1630343) (lf 3473755) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 1117004865827602460) (lf 15503515811) (lf 15503515811)) (node (lf 7047094345) (lf 1022431474152505358) (lf 7047094345) (lf 7047094345)) (node (lf 8389501029) (lf 7010456384819777716246) (lf 8389501029) (lf 8389501029))) (node (node (lf 87420906365067) (lf 6442680327) (lf 87420906365067) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 1144001175227154462) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416656582) (lf 1022418281489170468) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 679987) (lf 1153030368875036732) (lf 679987) (lf 679987))) (node (node (lf 7895918115861830975622) (lf 125353251864640) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135252682408086) (lf 918836585008037946) (lf 135252682408086) (lf 135252682408086)) (node (lf 103972048137830297584074776) (lf 1130524465366270012) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1139548160517701820)) (node (node (lf 516127) (lf 1144040758115811430) (lf 516127) (lf 516127)) (node (lf 105015911243935) (lf 9372062995410194464846) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280644) (lf 8117360102938608271372) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227941))) (node (node (node (lf 1646727) (lf 3309929) (lf 1646727) (lf 1646727)) (node (lf 12416524455) (lf 138546787336220) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 1022421578950361108) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 1153024869035114522) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 963857190736281630) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155279) (lf 9297996777246626889772) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448521) (lf 1022421580158320678) (lf 14027448521) (lf 14027448521)) (lf 8523800679)) (node (node (lf 14563877013) (lf 1026932874152804428) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 112156629106752) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 1022438074846249028) (lf 51133398229021) (lf 51133398229021)) (lf 3227907)) (node (node (lf 4362330141) (lf 1035914782559158300) (lf 4362330141) (lf 4362330141)) (node (lf 4362543153) (lf 126450683084890) (lf 4362543153) (lf 4362543153)) (node (lf 128108608413863) (lf 8560280119092047478796) (lf 128108608413863) (lf 128108608413863)) (lf 3178809)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 95663551791132) (lf 3422871587) (lf 3422871587)) (node (lf 13758963909) (lf 1022399588180606988) (lf 13758963909) (lf 13758963909)) (node (lf 16712016101) (lf 1153040261392826382) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 12550758563) (lf 9371729702649489375262) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301381) (lf 1022425977131155478) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248936145) (lf 7969822198936891752496) (lf 17248936145) (lf 17248936145))) (node (node (lf 5570224147) (lf 837765197128482862) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132547092496) (lf 9372062976718496792620) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14564237461) (lf 1130524464560963632) (lf 14564237461) (lf 14564237461)) (lf 136905775456473)) (node (node (lf 1946378261) (lf 9060483162) (lf 1946378261) (lf 1946378261)) (node (lf 68723839311931) (lf 1144040757645852736) (lf 68723839311931) (lf 68723839311931)) (node (lf 6107619407) (lf 1022438076188426328) (lf 6107619407) (lf 6107619407)) (lf 3211535))) (node (node (node (lf 1155205) (lf 3178833) (lf 1155205) (lf 1155205)) (node (lf 15369347237) (lf 6040322076) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 140752723214348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 1153018271562596372) (lf 1941707) (lf 1941707))) (node (node (lf 112711552868493) (lf 86870344319004) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511147) (lf 927828391100006430) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523106831) (lf 1022424877887946778) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153052362061512880) (lf 1153042462697816112) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1237015) (lf 927843786745823290) (lf 1237015) (lf 1237015)) (node (lf 12617810068) (lf 8486529190285791756334) (lf 12617810068) (lf 12617810068)) (node (lf 135804250415255) (lf 1044959920468590648) (lf 135804250415255) (lf 135804250415255)) (lf 2089211)) (node (node (lf 51131384569877) (lf 1035953267547095140) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738356244511) (lf 963883575995449422) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321753) (lf 1153002877862707212) (lf 6510321753) (lf 6510321753)) (lf 3162395))) (node (node (node (lf 335879) (lf 3342685) (lf 335879) (lf 335879)) (node (lf 2751782949) (lf 113255738097692) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1044959917650018318) (lf 14564270279) (lf 14564270279)) (node (lf 8389500973) (lf 1153018271696814102) (lf 8389500973) (lf 8389500973))) (node (node (lf 96217938911371) (lf 125353386082332) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 1134993975838244894) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416623758) (lf 1022425978070679588) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023635) (lf 1153040264479834172) (lf 2023635) (lf 2023635))) (node (node (lf 3825410071) (lf 136347495432197) (lf 3825410071) (lf 3825410071)) (node (lf 66524816023593) (lf 102261024571450) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564384921) (lf 140754334220348) (lf 14564384921) (lf 14564384921)) (lf 1153061709118619886)) (node (node (lf 4228112411) (lf 1144050653720461432) (lf 4228112411) (lf 4228112411)) (node (lf 17114325167) (lf 1035945568885227606) (lf 17114325167) (lf 17114325167)) (node (lf 128108474179749) (lf 7010609501709550452748) (lf 128108474179749) (lf 128108474179749)) (lf 3162407))) (node (node (node (lf 1646725) (lf 3457387) (lf 1646725) (lf 1646725)) (node (lf 15637749925) (lf 136347495694364) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 1022431474555158548) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 8117459189826991996954) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957261) (lf 86870479077406) (lf 5435957261) (lf 5435957261)) (node (lf 131403384938639) (lf 1135001672419377196) (lf 131403384938639) (lf 131403384938639)) (node (lf 941365585509941392) (lf 1022435873809694758) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712130791)) (node (node (lf 32437673631771) (lf 1144026464464650316) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665770) (lf 113256140750912) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 140754334285892) (lf 68725987057693) (lf 68725987057693)) (lf 3514795)) (node (node (lf 6510092319) (lf 783720896249823260) (lf 6510092319) (lf 6510092319)) (node (lf 5033730115) (lf 1035953265466703962) (lf 5033730115) (lf 5033730115)) (node (lf 8781695141208057757862) (lf 6493929531958414721038) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309881))))))
set_option maxRecDepth 524288 in
private def p32980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x163c5e24cf599ea2f4c2cf8bec99eb16842d28bc097b31cfc5ec8bfd17bb2f1c2d58bda97b31cfc5df8bd197c6164c5e54bbf8b2a16645df4b85972e26de5c585a11709257648d862712b21b6c322895d0d7a0dbc49d86db0e5e26dc27c8565011926de36d872f0aba26da4d7c5b71b591e4e60889af17f506360c68792978710a47a84b9b887e13825b7c05300aa0d6a444c89511121b625a7c88d10992c663e48af591321e724e9c211138f21344e2c88d0f9926de39f89b718022f642cf8bf2936f27145e18be092bb25744db49c58b2a16ac5e849b78db626961b7872e92bb246c35986270e7e2574608873f1802193c322858d0b162f645f984d709ba15840848f3492cf226c3c9495d92361acc31389590c9e19144ae8bfb134a16642ca8bc917c213742b081090119257648d86b30c4e2564327864512ba259c2b089af8b422faa4b3c9b7011a04242d284dd17a1257648d86b3179925260aa8358928b0eec1aa493b80a601541ac491b8db6242e1b7872c920f256437086db0c8a1d044d78bdd128a187c35c86b70bc21cb42f18281022201140468f3700ae17f448d8907127625744e283a3047e242a483c7411abe0ea41cf823f120d246e32286e10db617f402b874113a625244b389c5073608fc48d49c59ab633d42f58d4a928b25643228fb7128a0a0431386b892b31b6c32286250d6e11a4395494597ba26bc4a289c717361d046af8959065227124e3c94517ba26bc32886450e821af45cd8d5f12b2043c16e89c5969e0e8c57e495992ae25640464945935e25146af83f51a5125165ee89af0e8227146af83a9073e2bd44a289431f8127165ee89af0e822dbc4e289c7011a0ca458c839b1abd3ede4d78d5f1a860fcc6af8fb70e822d3a7dbcb9b074a290a5eec9af0db60dd43978177067526be36d836f0e5a1cbc7db8fcf1fa626bc5e686db0e5e15745fa85a117c92f362de8d9c935f189431389af0aba16542c78bdc935f2f344d74fd38db60dbc7e8c5650e5d3f3e36d836f0e5e159436d836f0e5a3edc39f8d430c4a189c32786451f7e2e741fb8d290d6604246ce8fcf18c526be4d689af01193f3e26e84c317a93f363ea8786979b1cfc27c8bcd180e16945fa4fcb8dc614927e4c5590f1701bc3c5884e9f873f0c3c44fc788aa05ac2e1855909de3f164268fc3911a21027e0c32901191f5e3d0888d0fad3efe4e589cf01193ef6085808c9f7705e404641998aba15220cbc199004e065a5e1c5a517853ee616783b89f6f1b8436d861f0e5a0cc42f14fb5851a0e8c1c14fb386421a2c184483d8816101429147058e7e1c143468760903b219441e480b903a202a438c88710e13ec618882ec915722ac401875b8e6e1d6c369837e9f5f3c6c44e4f258e760efc0c28faf070218d47924faf877e3bfa7d6c10901d13eae21585ec9c5706940da8e2a9f5313cc26d4fa788ce02323dfc8990f7d3e963e78fa38f1601ba7d0c7cd0ff722343fd485190a21ffe43187fe9f3f17dc31447838f061fa27cec6670d6d3e6e34586bc90ff21fc31b4f998d0e1d7a44fc7070ebd1df63be889e9f2f05f47c44f95853619527c9c0e509b93e4614a838e915b14142a44855915a21527c7c4391df51d9634387649e0f1d047834f8d854206447c5c3d31ec90e3e3a0838e9f131d041e983909f0f141c28480329f0b1d041ed87669f071d041ea8ef69f031d041ea87669eff1c3c0aa835a8a9b1c3c1ad45478a9a1b7c2a34f7d8d1219527bdc48108fe00ca7bcc7370e8a3dde7ad8f758e6e1bdc33c875a9ee7173434784390e1618027b8c4791ec53dbe1ef87609edb17342e8825a90f71e0c43d86369e7b18dc44e88ad10f521663348f3d05b20c8412d477f8efe21627b5c47d08f600ca7b4c0a9081a04ac019486f90de22c27b3c5cf0ba200ca7b2c741072d20e644388389ec719d479c4f618e6e1d6a725ce4b0362379a7afc0e505360f5c1844f5d8e1e05541ab4f5b9eaa22aa437c89510dd3d6614782ea871f0f4c1c74f5790aa3d56456889c8fdb221c3f64f5381de03b4013808102ad0fae1f583629ea30d9c03787fd0f1722143c54f4f8dce04a41ab45f3880a10f217ac0550be60bd412d40c1807e0b3c0604f4d8f52063644d87ca83170634006818a9e9703ec1074125824a1b9a7a4c70f02ad3bee3868efa9e8f01040ba808c9e8b17342fc86549e8708841204f4180ae102423c843a9e7f172c2e784249e7b09d413982d89e77116c22e84ac9e731d0414a86549e6f015413b808c9e6b015c230808c9e6704ac0ca4f318b9a1cfc38286e69e5f0b547944f2d9e52030c33a82d89e570e240c94f29807e03023eac89b0fa93c9e037842d0f0a20ae44c882a9e4b1b5c2b54f23821a030a790c73d0cd61d4a78fc46b011920ee41d86370efe220278ec69709c13c6e456880283eb05540fa4f098cc23c2278cc5cb0bc13c5e3db888d0f41206e38786e68f031e0440d4f158e9618bc1bf4f1384760232788c23f1e1f172c21185e69e1b1d041c74f0587021b2c7824f0b915e201645088049e1302bc15c4f0785360e3a782c3830c5e1d1a41fc79d113220fa781c7370d020a2c3ad887d8c6e22bc450887c9e031ba432e87469dff1ce40c2838290330c4434083c507f21d6c40c8efd915a22aa77dc5cd0d2209643004ef98812110a77bc7090ecd) (ReplayFast.packedGroup 6 0x218c40a481390c6204a3fac8630fe91f9e43187e68fb7218c3ed477591361dd2410c89b1041203644d880c8f83226c3e0477391321dca3efc89910c11e3e44c87de8db3222c36c4637910618da3c6c8810c6d01be3c7806e8f0f1e3403747858f0e01ba3bdc78500dd005e3bd80168ef31de400b47778eee005a3bac775002d0dfe39d837e870b1cec1c243818e760e023a2c7350e891d3639a874c8e971cd43a54f018e6a3c022b5c7390ad517662e385d88bb7171c2ed45dd8b8e1772204c0570811400e334900292371cfc48d4fad80a23eb2489c5cd12253fde2798ff69fe7199c7f945578e7a155a7d9c2911f651d9639f87649f331cfc7cc489f8e7e227a7a4c0531e910bd613a82f48183043406045f380ae17ca7afc6971ebd3d0e1398f4284b7015412d443f80ae10fa221c057088510f602b843c8877015c21d444180ae110277cc0571df11d8e39f87628ec31cfc3b0475f8e7e1d7a3b3c73f0ecd3bde39f8ef68483010c12047558e7a1d52063c03f018d030e01f80c2844f1744113440f8b9e103a075c05101d503be02880ee8c031734300415780a6055a076c05101d9039e02880e681d3014407440c5807e0312064c03f0191178e2e585e28bcb172c2f245ff8b9a17fa2fec5cd0bf917ee2e685fa884b011421243918e820e421c9c74107250e563a083948bcf172c2f347578e7a1d5a3a9c73d0ea51d4639e87508993014426445e18cc617827e1c6691f853db602a8f6c9e7f011479f4dcf855a0aa46e747738ee6005a80ec0e70146406e0528654a03310fc2e7901788161b9a80ac6e7025a403a809c64d05420a7c37390118a161434019500f8c9a192c0558f66a0173b241fb8eac8993042c265900a88131324204843ca01b1b74395500b814a03a2804c29b07a20c227f3c5cd04b23f9a803c3d31efd401602b8546a0070ca47f8437186e60dc2800ce71034237627ffc7010aba1cba5cdc02b09022e6a5e4c5990b1e2f227fecde5036239227fdc19f036237227fcc17302e21cba28ac5150dcd3fde344847909b90dc61b8808c9feb1c0c31383710e592ade0108023032927ee4fd8ab7172a07e452449fb93f607dc0ff8a8093f72b7c10489fa9fe71a2427986bc9fe31a2427c86bc9fdf195c455c6ed051e0f2c34088038e6a22aa3c1c78310053fb637686570e8f1cd43a34feb8b9a3f9a48dc6fd12351fae44387ea9fd30104022856d0a511d2639a87489fcf186c37f89129fcb186c7aac6850d7122ae3a38f5511553f8e49585a512493f861e283c1123d3f7e0cf81b11b8d3f76454878107f13dde39a8f770e8d14de29b86e69fab0ee419f4fc3807e010c190829105b50bae18882ea9b3b192435e4d7f8fda201a6a5c041008631061b7833c92fb097c68249799faa01ba1cbc2ef05ee0e5a4b9c06f1faa02da4b8c68b05360f44186495d80f201f4195491b8d0e1d82489c6850bf90bae14582ea920f241c4b245e18b961782483c8e91369178630f85e091d3082447445578ca2246c2ab8043007e241c489803f008a193c258895d12f9241e6208557007e011448d861b120e193c32b86ed1a9612c401f80450e7e25c44ae897e92e300fc022874112ba25e449e897112e60f042b88f789a97155c01f8043123619444894c418aae00fc021891b0ca2352c489c6b305b63102487c90f0b4a244a620c6b3188133b62ae854498831cfc620891d1226163c48a4c41807e010c620486d910e21b2620cd2919da0aac6204d4b8aae00fc022864f096200fc022894b12bb36746bf848b1881256639f874105ee0f922f6c6790bd924a642188850f9d1e26446878900dd1e764238211102e1f42399c4ed0ac33f0c03745578aae256448d86270c8a24a435e890712ba352c30187330ac21ca43ce808d02ee363a7e6c06f1f9a08b26c7c6ed0cae171c19e833b04520e642ec8747109b21ac44a88a28f3b350c0b48d9d02060ca40868109064a3104631809100922134068879d11321f245e68741042e08441d583b91abd213639f87410386074c1f28d6c8ac3367408187111b4a11540b585c309da2104446884d0ab1155e36d89591236189c32289290d7a352c30d87110972367408185610e5e36940b585c30aae11047ef81091fb9155e6ce8da508aa12e437186db0a5a155c426888d108213bc6c78fdf0a960424791c1710119363e242843d0be600ac6bf848b1e4631022b0cd9d1b1e158404681090986318a6c7cd9d0972110425e8d8e9fa70bc412d4d5b90921ece44c87b29a971914327805100ae136c6a587291ab63f4c7efcd9d1b1e12fc6314fd38dc6014c02b86db0a9626046d285331b1d356e0298cae9253246c4ac8fd30db6356c39786b30c4e24a47eec3730119342610889c5938a1eda494cda51a521b8c36d86510c8a014c028805500ae32bc6318d09060e363c2a582e70a6624a23d4c89b0f513f4e4ac8907123625746ad86b30c36180c388807101e2043c27c84fd1fa53f6e2ba8bb69fb3271c10c4fd39a5231047e98fd78b1236b27eac9670f0d3f4e6d2816b0dda195c2e387330dc615b42df81b90a4610442f985d71b1e21ac22588950ab2228c4268747111a0fd47e7c7cd0431356e6ad84f90aba2f627dbc1691ea1356e39486270aca02346a5c05500a61b6c1ac4cf5822e050a5ecc73f17b22f1667a858b0b1a)) (q (ReplayFast.packedGroup 6 0x1952884c05502de0944046510784d200ec025815f1f4544163898364a207086c03180650fce1ffc3ed824b06ca181411846ff8ace1bfc37351018a221b9a87fc4cf01d543f601580c28db321c436c50fb8f6e051287cc117026143de2678440a1eb01ac033806d045a1f6c3d7879921e704c4878c00d016143b60358067001e004c87650ef86921b9a876c0b1211604c2875c09b018543a60538194a1cf186421e50e58496438e3c787d2a1c3024406880b312ce1e7a84bc131212e050a069c09101a51f0e08d818902861edc3e150df8fce093286ec1890f7e1e4286dc099020e03a23adcefd1e361d6a86bc6dd06b11b5639d86d510ee201c459875a8dab1b3c36a90c59ec242f6785837ea12b3dec84a50af84fa0902851c70306a9405e2ba857914a13e9e0e6815d1d66046c3d087b7028530760228fa6915b3e8c03787b9106a051400a842c8beb11542e181030e65145601c803718390d1634484f30cce42bc35d8725217a1a2427984790cce431426b90af0d76118428a8345115a405c21f45158d1213cc23c84dd0cce431432a84d7215e1aec23082850e4a015c85185f50a2a041c7a390d70146041c86d4ed98b7a3b6286dcf29052643667c38526a1af028c17d810701ce199c25483e10ee21d5c1638f28a1a71bac3788717112e223c4368efd0bae18ac7b050b7909a175a28ac4b10a2a12ca857c68909e611e426e90c50cce1ac486b8655215e12c434484f308f2137408484d70cce0d1486990b71e09435e1b790bd8e7a42f286ac8951a9d434e1a283411225434608d81409d67025406844eb88aa113c75944e789ce019c27550cf8e1a1802862c47909e61a242e685cb218a1c94142862908c2135a862c4f30d12199c35d90c51fee07ac23c90a300a2038437281e91ece433609d812ca18f1a041478802a18b11e486290c709b9432e22a8d98a193086c12550c78dba173423c810905ee42dc0738f05013212c2862c47909ad430e1d88394a183361467f85eb1b41256608482f712b22e6a85fc7db0f0d42f639f8770a177082454450b9868a1b9a857c281215d22b61a188ac90df1bdc7ba886f0bd93c1622d8f04a16f0a0402b8479214610d40468171115942d637b8f75205621ac45850b3843608b2858c2cb048142be16090a6a15b015c80c50ab971e42a65fe820914f1429e17b810906553de63768f78a14b00ac79450a3808a00fc25850a18cbe1d2a84fc741072a1934373509d8e82206a84dc68f04ae180284cc131212f1ea43da50958d1e1952849c09b0329424608380c8a11f09ac7d1508d8dd21d22845c7970f5942261e8829b1ec9421e12c835aa10b19743a55083824e055a840c36f067541fe38483d50ec141f61d98752934b1c0c4d245fb8d1e1c2c21c85fa911b1c2434a888ca0f70dbc19c507985220b72184c291061141de1488654a0eb141437343d98d2a0f643b35073847e0cfa838cf7b0ca941be8098394a0931a3c824506d813200ca835c65f0e8941a632f83ad0569419e11f85e287270a841c942ed819a1a0c1765065901e1eac0984fa59f4a083a831c65305b941860428424a0bf0ec416e505d8712065a82dc23f0cde179a82cc39b20af0a341c1505586ba1c62829c6570dda1d12828c2951e19413e14f82a11f0d413604e8f28a09708dc16c50498872135a823c65f07521d1a822cf5b0e8d410e0858308a083101421d503f8e8e3ebc1c0503d8a0a148a81dc29d01b20c227a4c1271e9140e620a882900dd40de3358750a06b0d7419c50338142039a818c5630e5d40be3be8890a05b05e42b3502b8dd6181438b50298f0e1f9c12340ef814203ba813c7870fea0c72812c8210829408e3d9877aa0430284074501f8dfa1d7a80ec695113d3fee32e87449fa719b42118f189f8f3ebc1c14fb5821603b27d5c693113d3dbe33885870ea13d4e3c387f5063d3cce32b874c9e5b154c38a4f2b8d261d7a78ac10901d9136632384d89e0b101421f4973806e25ca6c7c7351b1d33d639a8f149737014480e48a180422e6a42cc05510b1226e01f8f2c91331cd478248198e6e206244ac1031f8d224e37d8faa87d709b41f5488d8e7e3dba445c1b51ff50e5e3a08396910f06cc7ef4885809633d22f6c5c90bd9220e02a8fd291031cec7da487f80a63d4a43cc09b1e5521d604d8f328be317242f843838e760e0a2ebc5c70bad08be01d822e846300ec118422d807608b220bc03d082d105601e8414883300f420c40b5806e02d2058c037016102ce01b80b2816f00dc05b4145809605120a1c04b028505260258148828f012c0a3414180960502099c0390265033e02480ce81a7012406940d18092034206ac04901a909260268248849701341254247809a091a09bc039026d08ce01d8232849b01341264135807204d2098c039026110be027842e8863013c218442d809e10b2219c04f086517be2e485ee90d322844344779910a1de2412c88510491f9644287e48fb322143ec4797910a1e5a3f9c8850fe51e8e44287a2908722144214831910a20c23bbc88d0eed219644688749047223441147e3911a1f8a3dbc88d0f6d1eae44687aa905f223441747c790ca1f1a43bc88710fd21ae44a889290bf22544354817902e217a414c8171051218e40b887890a7205c4294847902e211a41ac817106921864318876902b) (ReplayFast.packedGroup 6 0x172c8ec85bd14f5476622b81030b9a476c53f8a8b148e239c52b860923b1476e22b81030b9a46ac3028611148a238452a91d98416122c3c28c1b23af1ea409b51d594aa181452951d3807200f463c51d1a38a30ac0d88c74a38b06cc8e251cf804201c406151cd9b32170c6d04b918b96068c1ce8cbf196217545c851cb8dca149a8e4c04d0092312a8e3c09901d547160db8c1aa387470c69082611a09470e137826519dd47066908d5907ea06cc1d751bf8b7a16ec6c851bd9906170c63f51bb8f72050a8dcc19f197d46de0cf8cc2a36b06d465351b38ad2329a8d8c1431ab615528d7c1a101f6024c0e280b1031b063410851ad985206c463851ab8b96173453e860514f546a669d87131b3d469e3728522a34b133c21e51a382023d4a8d0c04f0096327a8cfc171233b1b743728548a33736bc8cccda30e2635028cbc08d01723d9a06ec0dd09b946568ca85c30b82367a8cacd950b7e36428c9c3290d794646236918c90c321843c3518f918a231c046518d9b46170c6cd518b893e46262318424a30f0c9c14286b892771b7449d4b5b80822d6a8c2c6dd0b9a17441ab835907ba096a143c251050d460e2b98b8ea3031284291517fa2fe30e40d88c86a2ff06d40dc8c1aa2fb34fc1fb8d20a2f3335c2ea8d2ea2eb34ec1fb8d1c98c7369c0d28c62a2e7213c2ac51718f1245d2882c179011a0a0413e82daa033043c27f4f9f84b60d62711c5ab157d2f062d88bc09c431b74321864b0dca014c02880570a9e13844c985ab1311387e0b18265224d2f763ac8bc517b938766a083f71a49385619086b89c2307dc5534dfb83022d7a631cccf1b4e06d40dc8c8b187a2d6e0918b5981363d9a4f0cc3f036232324d1c1f715b924d60c18bf890031dac7cc478b8d263bda382c5a10b1e2d6a2a1cb590b2a2d7a099c4611f3d017e025805f1c1501863c5855480bf013c70e8c6318c215040268e11009e38746318c610266017c0b8817322e6385470f85f70e26388a02fc13300c2017c0268e11009e38740298c6306a20d1c80c8e150bee388c38985671c3d04ce030805f009a38440278e1d00a6318c1a583511c32406412c8705126a27841e2896280c3017c0268e11009e38746318c610a8245e202fc04d1c22013c70e845f00be45c4030405f809e38742308e2308be387c0268e11000e017402f8dfb02661ebc3ff8347220a3852030c04d1c22150c0278e1d08c2388c22f8e1f009a384402e806100be318c630871306a20d9447386e71002145c42989a31c4215cc2ac4f9f84f23e7a8bdc825109d45e60298351068e1cb42fb90188a870d1c70a45418a82150c37351778f961ea409851758f9a085a8b9c089087e102c1a886e6a2e30d441a3872ea2df0434794516d853e3c3238ec10d022212c2356c71d0dcd1a8e35686a30ca945368b58a2b229a28828b5c6871f053e0634387071f011cae2ae872aa2d317343859074a2cf149c2548524a0fb199483e51658e060d5a8b1c6650ea51b0633383b322b51afe36086390d7d224e2e48892a2c31dac83f515f8d0e41fa7e7c7891f9d457638191568ce319c48adc5870ead4566282909ca2af1d043735153901622dc7b04fab84f60caa790c7950161289e4b387ee943b3d84319837e913f1a1c44f423994424534515823914521ba4513876d143928963bf88a70e9528768a68a2b047228a43748a2714371bf47cc49ff8cde08fc48dc61f0bc508e63328239144e285c8a68a2b0ed2246c1f0883783fe27a211cd14d145608e43b587508d8b1cfc38486e684731bac511914d1456161c50c8a1f1e421d3c1d983b7047228544ff85e70bc6198414684110c322894362883722a6139450d858b1f562872362c475229a28ac36386c510f6162c33d8a1d1f56286a790c6eb14464534515876b1e4145561f08766a2a715b42488475143d454621185e08cef1c343734239943e08e42c78a2a84731bac511823f13fe1ba45148f21076628541468a1f1ede286423a866107321b2c36386c504720eec1bf880710ee19dc2c5889f143908e63748a290dd6288c7908331047a08e4382825b229f1c241aa514d8b1e287a788c6751e21452e20d840ea29322cc458886d206b21ac2ec8717045240d28a3c3370a554516282856690d321a4448514385c20b7411b829700654506381836f06ad419e3379066a27f189c6a5808ca27b0ba4123513b81ea0fcc0e3820ea27304a437351378132041c79480c321b6039c23c8697222944d60b9853d02ad12de08b8132895f12dc31f84ae895712ac24e86548f3b040c3ce84e8a2670a7c1ca513182620d8c897c7ff0f5d1ec622383fd02621ec420a42ff85fe4452124c5eb049144b608187cd1082084427481c30972436a895c0fb006e058c09b87ad0f2e3e8c00280b2a2531ecc3c78141048e070c17180e6a24f03ec01b804b022e1e14353c7a9224902de0d880b68d371a9c34d8654a24b06c409851238232067c0984fd980da01a40328fd90aa94486394846d0c52179c39486630c51137e41a87bc89b3136426f43198f0e1fd418c4829882a20a43cd511f810e159a3b1c70907c21d8a565c531159544760408566a23705040098246a233118422051178dbe149288ac67520ed444e24f85248f6320a43d85111889a1e22887c70d0d2209642fe510d8ce61d5a885c499094e))) (q (q (ReplayFast.packedGroup 6 0x317c0e19197820e02640734c9b8ce619341db82d91e7e08ec339864d076e326c8ad813d0276473c8cb51c5876e09148f18a7d82b210041228673076e1d4c3ab864d05be0b7413d833b14fa477c28e91c494fb47943cbccb9034230aa0acc3b70c9a19cc0ac879705be09ec16e47978ce60edc0ac808314fa1d5a0acc673076e1d5c122815900e229f401180210ce60edc3a987570c9a0b7419d851d156e066c78683db0d6a46fc71089bc82b3173c2e58673076e1d5c1bd90b5080209143268c9b0ea60a9483281590212043419d81231ece1474047879723a605a48ec8d591aa211648f341598ce60edc3ab837b0c9a326c0468a7d02b219cc1db824520ca173c2e5875706f642d4200864d19361d4c152833b024605dc7b3808f01421e5c8e991d91ab2351c6158d5118a21164138803d01f61c4c0248b64a3b306dc1f98c3d185e30d460c845904e247828e9cd2b036e30a264dc043007e0b7a1bdc401048a19cc1db87530eae0a9403b807f010a11141bd90651936478c19d81231ece14740478797a38a1e5c6ac90d30d6a28623cbc74307e60ebc4088797150a30f407d80b0a38b34fc69b90d30d6a170c6994c9ba0ca0a948e28d591a5609c40b491e70596026c8758b5b19b23d9c25484a523a6049c6a38d4d19361754081804b23b1479e0b4827123a230ac091803701f63d9c28e80a11aa23144389804900de3e8c42987fd0ab208241b451c5a0ca06dc8f191c5187a30a4091827102d20fcc7b385210a3a02846178c351832478601e8713009203d47a850658c9a0b745ad833a86f711140428401048a19cc1db87570c9a0a941bd8f3f23c205a48f382dd20ca47ac1f981a3199e32d465f8271020200f42c380c30132311c28e804923d2331a8f5c169088a01fc03b8d591a1a351c13883f7020200f48f58f670242326c0258f52a3d709c4222809918a214740248d5123d33e8c38987fd06d1479e1db837b048a479465c81a123c630aa8f2c1b7034630848f1c2cb0671478669581a3196d0dee1db808b08020914339875306f6477c69f86b521a616f469951df876e100412286730ea60a943a191df0d6a434c54283f30b7a35328efcd59199e0fcc6ac85cb0ba20ce41d790b1102230f43cb914981f6233604980b086f719341db8445080209143398753054a0b6411488890e861dac1bd85c59ab234341fb8a8486f719341ca85c50b9617341f98a8506f6333a444cd2b1a1634fc1fa8a848803091433983b70ea61d5c32685cb0b9a0a943a186030d5e1dac35882dd05b24194114827f067618a403b844508da11845ad84011a5634dc6858d33196e0fd42e1880f83462902200c64d072a17142e585cd23be10041f9837b196a09b446691e08803343450c83f714810dee1f983af148e290c5168a451496203c37986eb0e760de41bd8f75104622cc458914910da222432c85db080210528efd1e3009e477c1368d0d034632d28f1cd49034633028efc16923c2068c6868d4707ee477a8f0c169196a32e465f83f123bf00f48d150b58b0e1092832c52106752d967d187fd06c9091633983b70ea61b9432685cb0b9a091414286290d6211b423382d9066a149a50ccd4d0b863542409c4a5018509161228673076e1d4c32687570c8617342e882a50e86286440986bb05960ca442c8b6521a62a14105820d03fe477c54290b507d229f483251df8a420cfa832d1dd1f9a41928eec26b04ca334a832d1c10b96419467c8cd30baa23748ecd0bf0465470601e803b19b94196026877b0f0e1ecc3ed90b31962336c1a190d119253f3622b84531ae12d96832852114fa2d941018207216a068c6588cc31f9a32ca85accd91a9a33cc7e6c03b04d6115c0268b9184363f325b2cb650a3a2e425b2c64d072a2d925c8ccd91a9a33cc6a8803b04d6040c22b804d043605ac7e64b658b96068c5c88cb1197e17545b2506594fa3cfa409c64d054a1ad4252810f05b243ac19a88131e7f3cfc0d981a318cd3cfe63a819f1971204e08780c3013243ac8698a85041608340ff881318ea343465c8c51007209bc08c804902621e9c3d68af51e7e3e8a409c10f21d60fd4636881319692a162e585cd148e290c3028a449027058c01c90d3021e030c04c811902621e9c3d687af0f522bd440983af041a0fd40ff8a85189a3cfe75984450972406250cc2450ce619341db87570ea60a943a18d5914321ad4252810f05b243ac19a8ccf191606a408c816320ca470250cc3b71ab2091433987530eae1dac32186bb065228640d18ccf14fb161c8754a199b320d742e585cd0b7a290453f8a7d14f62a0c1f490b4848b19cc1db87530c9a0a9416f82dd04fa0cd435a8321048a19cc1db864d05be1d5c3a982dd0d6a0cd43b5835d0b0e104479f844508ca2862545d1d70f0928668e88a1921a646f401c8163026e1eb43d48a85150f03ec0818c32950b172c2e68a8b150e2374542860d1f452a2e8ec8a8b11ce18247d151d98c0a18444708784a1a746ac53f4a198b9635648e68a4114fe29ec54183e921a509162e885cd04b6192c25891d123b2322c61e8d7b1b3234140b180fb0916113c026897314aa091450c51d9a3a247648e98c7f1ae230cc67e816308a603ec8ee51d9a3a2474c081845723b231e46178cf902c64776026826523b71e243c2879521e71ea487951d9a3a2) (ReplayFast.packedGroup 6 0x21f2935c44b250145ee228917a8d9f074c367520384d2480a353c1630d4d45de0b19176a48305749205223888e488a900c2652401419631d9064a3eb013c8fa51ef82c647ba895c1b1225544c60b29130a1cf117487345f582d617d2809c7412025342608d8d08a3fb05748fe52518b6e4942382c15d24d5150e3828542a24f0574893513b82d244ea890c285224144260209108a55b116495652c982ca04da963c165240d49ce07c9272816b03f405a521381f2484a90bc0f9242d48462299210a35f05748d74a85807e2a128f6c10923d9461e3349186a24b058c89250e181e64382124c26504914a26134822ca02f15c480b502b8de640aa92fc27f24bd11f623e9288803704ec00d523782de48da90cc467243142ce12f90b2a29306848a452c586de428a449c67b1125426e386909a81a703cc06950b184f642c2442c15b110917b637b85ec910709d44414a15a29a2852906c0992419017e024805ea38f041c8e3478b87c21e2a820c45b2081102622e84088aaf18f42ab45f388b617ca7a1c0431e854b0e34b80e5061921f62e4887d1ee94b061ea8f0ca0f30c8483c4f998dfa3e6295fcf1b06fd4af61db8752a2c31a1c8b051538782060c8a983828ec31c243b052bb8c5618bc8624fbb85023eea95cc10f019121ce4108872a4bf119c92f45198a321b9a810c1e520414a060278533115b22b48fa800125014ade78c8240a03709942ea821b045d0bbe08480eb05de406a95ac6890d764ace31f84dca56305b43c452af8cd21aea956c16d0e261562955c03d10461e240058414a553043494652a7821240ca41fc0f30122130c2de9217107e13a287ac6490ca61382878c131054a43c2876d0ed21e94a9608784a521d54a8e2b4929c9cc30fdc73052a1838e479a94fc6390c920b6294ec5b714e13c7e1418f1e815302a40538654a4e3043c93840bb817600ca94dc7cb04214a6608884fea52f1a2423c92958cce19528bdd17b08293e663b68f98a52704245cd449188e61242948c5cf0b9a1b9436e8545223b117421e46cf81ea1f343d08217078a0352366caf50f66034400681408617021488e43038616192418146378d9e1b3431b5287a50e12b2947c8a510da1772946c09b1e514a2e33382830d6630742565289817a0a5c05552878cea3ca4257528583121efc3d347f3822e1fca91cc44f07fa12f491c50f982b643e22f1c6630bc5437e86f88328bfb10ec2fe843ea50702449414f0f8cda3c3a941c0f301654a063dc8144a4ff086c123527da216030a93dc03d089e3e8a93cc3fd088e105293bc469011906360c680b2a4eb117c0465273812a484a938c4a1018549be7d187cf0421204e0878812a4db1c6c89c526b833e0714108526989fa1092170cfa30f72050216bc2d70c820b82933c12b0dcd436629681448037009c011801b005a4362932c4df0861498e3da87a924c3056c25b525f8bbe18a28bdd17b0aa94976230843ea4b711b42b352598952030a92bc4a109fd495607f848b0165494e04980b2a4a3058c0e892409a1305740e28d09028542663ff87ba8fe7056c84c87f2a49f0244926c0f301a1492e33186b8a49344e40ab4367841e3e841b3524782f23cda1a7c34f0dcd491622f843aa4871f2c10c5241822e47ba91fc099020e030a91ec1e5210548ee1fe92398a6a10b291bc12103d6055a481c9031202023291ac4690acd48ce0279110a463006c011808ca45f0064010808ca45b112425e84e8a1e7259c879512fa25e04da414c015001a123c41480b2a457123c0595229810202148a25227809607147d25225880e1092911c04f07fa40e2910c2850c51487e0e881488bfb1a3c2fe512382c6448a90ec12b0335027604e809f0ca9486e01c82190f961f343d48789000e04c2428c55910a20da290cc5df0849485e26181d501a1485617480cea42712fc068424580720912908c3fd0bd610ba907c1e92065464e3349192a10705cc841520d820e3ca2905c5050a9d132e26584d10ca920b622383fd085a1054410882ca4131ba43a3510d876e4432269c4d309aa1952903c119026102d615580b4857700c421b825a85670acc31782ba938f08444e38554a407086c3f387ff0fb6480a902c21b009a1e143c387d50fce1ffc901c22d048e0c441b15201809a11342f587870fce092a847c03b02c2012c22c908ea3ff057408d81c51a1205028fec26907da0d8a8fdc25b0052039a8fcc25f043608c28fbc5050aba149a8fac8311f46000c2165171820245c28f9c4ff23e3199c25a42ef81460bbc07551ef836a45de8bb82109e3f044478f51ed85e6096c01480eaa3d700f42288fa2a3cf02540674887910e36cc0d18db88f2f1e5c0db81a31841479616c82df021a030a8f1c5331955477e8ef8d0d07ee34aa05bc0fb016d478661985c31869477e1f983f51a1547765ac81a31431471605e8f669f9b16ec6d04fa781423d9a64dc0f51f4d2d6666385c319852a168e78b5894fb170c69b497d81ea315a0acc673076e1d4c3b7815891131b94208852690230594098480d82b61fce08b81408b8b3f346bd844f1b3110068ee897d19d10ebe009822c86f705ac0b18c82848b3e8c3d6813082b30edc1528743048a10041bd815914fa471464d888902d217141f98a851a42333c1368101075e204440687f30f960c5c89d820f05c6)) (q (ReplayFast.packedGroup 6 0x1cce2278732a7e74ed4334832104a21ae435e846b0c514fc67d187fd06c521864308614a7df135c9f6c45f087d067609380a103394fae3b5876296cf1c0c3984b518d0e4d6a51acb51146a2d9a0ccc505033100b6014802d03354fa607283dd02aa07ca51ac20914694f9e35d86bf0cca1dc29f2c6fd0ecd2e4612f8b90a2371edc3f1911aa7c7024406753e1859e4aa29efc04d1f454a4e08492930d1203b29eec465008a01440848fbaa3cf073407a87051632479a766c3ef1d994f6e29d84d8a7b3199c9ebc7710d71451e23c84f309593e76350809c9d7b13cc3448f9c9bef37dc97b8ebc909b4b5442690529e1f3c3c2119146a7ab25e48a453ab8d160a4419093ab05b94f4e8d8800100c14f461ce839b14254f3e08b82448b931ce42e44f958e823e529e6c73d0dcd4d1e1d39346a6230e7c988513b834644ea9b0c66726c14d36326934ca3b305a48ec5205807648129e5c6670d7121a6434902aa793058c12253c788d213fa9e2d20d1e0a4d829abc4f309ad0bc6178887a8cd719ac9ab53c381ca3c72248c473092112ae332868b0e7a0564886832105220edc2555097822e425a9e0c28f06fd4efe1ce839f15254ebe38593ae96fb2df42c78b7ea77b21343a253bb880a109270ac6690d163852513c68909b50c5e5138316a0e31a2483851b182c246c29dcc5230a4a107c9dc48778b8e196439d8681051e21da41dc73d10754c268489309090213729dcc13d01194ede14892eca57b19cc95e53b585221a2c1908304a7671c2c2f953b183064bfe2bb92fea75f10e42a753ad8c7e191c35c53aba47e0c1a166c2bd059a19529d4c29506554e9e1d28a40a74b4aec822483b8d2e20ea9d1c18315a14e8633486b8842b0a047a342138426018c10a539f88d613fa9cec0a903354e6e7a18358a18b0f2c340828f21894e660e38fa4a72f3c6c433533788ee4cda9cac0e503e54e4e32482dc9e33198c78c53918cd20b6a9c7c66905b94e362d08ac89f8f3f1c3a451ed84ea47b29c5d37d14660e7c5405389a5724bdc35e53878e0e1b9a9c2c6870ecd4e0e77e87e8a703010c020833e9def1a1c77b52d782de4b5a9bdc3c526e521f633c887c9f17031c96f82a11f150cbe9bd832e8ee719943ab432f962a0eac50541f587ba07d2196c32f065a1dcc3e9822ca6ff16bc5ed537d87560e745b5537b87520e9c54053798d124dde27986baa6eb03947fb53738d023d829a5cf7517cd244e38689129c4713cc9a5936297832f042d78e2297832f04564537187561d22591c3c516454dae9b593710b6216a45e3537197fa169c5e9536f83e607bc05080eaa6db075470b536b95c22b442d28abe9f2b1a2c7ca53698cbe0ea482252cd8d164b32285c5490a8e142c21e4d439a860fdc694536787820ef459e487b84ea0caa2e4c5c908ee21ea9b2ce53036237e23b0c3e10ec10e2e1c58654a5c313cc97053638cce13cc987536189e64d7e23c84b0a6bb19745d7535b87c23bda83bc0a9263512ae25582dc907719cc0ac9076892320ec24853598e0e4d529abc0450086179a9aac69507c61d9a98cc65f208e0c441459319114914360a9850d02594d4e3868354a6a31864887534f8e1e25225dcc60517714d3636e83d31f1606445b7818f1ecd404e3879012a697483426d5349951e21ac8158a88a68f0a2c188930ca68b02740635343830a05fc53c53418e060dbc398533f9d5e3a8299eca9503ee284a99dc97925054ce622b87888f331ffc3cc53378d0621da300c05500ae180299ac65305b51f9612387e50f714cce045825a9d5f0fb4757533187aa4142997cb190421063604980fb03420632974c3d525d1131e06584c6a65b060c993532b87ba421a994c3dd1eb94c9e1de828f07054c9632d85d6a6470e74146930d07de4162990c0af1bc121ee33d887aa63f15ac31a8382a63b026c0cd531ba4ce066a98cc7eb056d4c5e0c18ad6a25b1e2489652cf85264b3a98ac69507be3bda989c17f030a29da988c39d07362842987c47909654c360578661056d4c2e043808106554c2608680c4a60f39140d88de0a60b0a041954407880e120a701c1d103aa380a700c1d103aa3802861c295218541461d890509bff07546ff530387aa3d943248f829bb739cc0d08ddaa6032a240fb8ae4a5ff11d42b552fd813a030a97dd1e501360b7a97cc3b51f214bde08680c89c7b18e432384ac9c4f38f40da8e26a5eb0f4478343d787ae3c1a979c4710ca94bc6037884709d13ff67fe81b5037236ea713c1a51c4d38f671e819f1cdd4bbe087928ca10f1c3484352ed85ba48fc18452eb80a601440f952e99e1a192477b52e78c5a15aa7c9c6971f254b969718191031e3d9c803870f04aa40448ab52e385360f5c7b252e188f2199c7fb920d09654b7e04d80c6a5bb19a435e504b8526412a96dc17102ad4b6612c870d221e0d54301835d0e2d4b5e0908156a07f0a6412a82268c673fb444e8f1b1dfa1bb432b903f07061b4c3198f60a5ab195c37685d8a5a7196c18881a1056d4b4612b8226a59f08dc11352c1a50244ca83fd07f0c924b0295fc89d0c664afa966c2910cd21952965c46108754a06014802d032941168228f60a2a70e748a9521b82c6486a913c15d244d21460b68850a27f189489f46ff8b9a1bfa84ac5cd212922b602588aca0df1d04837487d8e6e) (q (ReplayFast.packedGroup 6 0x90c09388eb11de172c3258f671ef202842f785f10cf6109c2708a648a030f44828908911d623bc381836f22824b1409385010b96190c9a68f671e86028419e900925ae15747ff86b10e6114061e892c504aa42248a0812706de4bd41d98a9320a2284c1cc817d11d623bc8ae85011ed229e45128a5b1f623d0c19e813d0a0a3e1c0c88156944b197c2ba8475144a15aa7d8c66d1f293ea60ff820913f93e3e23584769ef32a445448605151d3cf632086490d713bfe07d81630362083a77ec68b201139ee0d281b91b9535fe0da81b91b7d303e2348fbc981b16f47794c099dea170c7794bf997f23afa602c9e1269a45625fcc3ef1dd12fa631c92b293c30f4c5f4935913c2269c0aa899d0b324e544c149e197d24d644f088eb0b1e23524f0c041007e1d045fc870f13c241d25fccbf907a62fa49ac815522821dc25fccbe907664bd25f4c3d3200e3d7413b8f6d22b12f3e2e085bf1de12ece312862701192e4e03980771f32159c383850514fd2da6344805700a211e47d44b399f2618d49e14b1385163ec256ec3a90cbe0f149b98311051622cc45787eb0efa0adc0dc874a94ff014c02b854e943b030c0648669013926ce02b927493470e8482b493587460a3445ac3cb103b1a0425548038aea3fea3c6c65f075a1d3239dc35503ce0d62363c1b11bbd18d622e843e89c71dac44643bf8e122002144cbf91726268c5b48a7f073a138c60783c103060efc3bf873b051230343388bb327621b5c1c0880b116e18d45f485050b4a2f3c2d486c715b91cee31a8be90e76302438585cd0512303428293cc8e77268c5b48a7f1726138c6078289181a19e437b83b716260a348a946c7a7ee3dd4604463789020384270463589c6168460742ed851e0bb46bf8efe89c718d42718adc8c6b0a249f58c0c89c70a24606876b2661131e2e386571e7a3fb2144c4c715ba2d4414444c793462da45c9839f077e1dfc0c292bb1e4a202c45487490e961b2497344778b9a172c31442898512197432b865f176630147888b128513268c5b49405181e268c5b493fb181e0a2433f8bcf0cf230243408b391f1e39ea144cc0f0e86268c5b484ab051218d4147828d16722c4c334832108ee22746078efd1ec21be45f48f7518121a2c1df881d0ee21af42718efb04b23e3c2138307098e2f3a23bc9a316d20a3423b8b128c330f04255c80309561b2c85e44ab9ec21b0c401447794fe268c5b483a508ed0efe45a89a316d22e4c1df86690c32303495e83b70ed6303c1e08f75181218dc369937b167212ac12c93aa8c6f1864606873d17260efc45a92bd0ed6303c4d18b69078229fc1ce88090c6e287230cca7f13462da45c9839f077e229c7f68c0508ee3c4432e8bb288ef3fb43a58c050b023c445d943bf96260efc589880913462da41cd88b508ee2ce41de93c1264e1b4c9bd8c0f0ec62b740bf8a7e88ef20244d18b69111a303c1e09059126a29fa1dfc80913462da41cd88b5114e0a3439d89b316721864607876b181a411c32f8fed0d8e1b2c602837f26a20efc6048bcf17f219ec23b878c8c33268c5b483c10c323dd47b08c090cfe3bec5e784391cf72fa42d08bf89367268c5b4839b116a202445383bd27821b2c369904726f630343b58c0e877f268c5b483bf0f162b724d8c27f0481268e4d889a3211126c69d283d3280226c41d98c0c93632ce44d88f7916262e4c18892e50e861dc475892e5134639ec7bc8a7f1eca0684150916f1bcd26c69d289a3136626c41ed8f650c9a1c248279156a8034e947c489a397f22e4ca008c0f14fe50bc1ed89a2a85f500477b8c0ea80326cc4d885a90b422b745f4818f03223d9c8ac52e5a8022ce45c9942f181e0f1c56e8bf9136626c497285a117d150bea009315167150065c983c5181e1c249fac3bb27094e9656e8b9303ee29fa998c89f28014afe04d80329ef33de49988c0e9ef326cc33483b113623de45fc90c3052a1d0497d82370b4a16a45e78add031e06447b390709ef3414453f8f79181e0f6c56e81f717253de67bc8c0d02b24afa7bcd05117f229fc1dd8579257e17342e58c09180a195c7bc52bf97f20a543a092970b4a2f3a95dc57914fd18de37b86f9181245a45f44619a57e1be45f486f718123e3c5e7867f0d22443c2e68759051a1b4c5c987710c320f0439e86652576301432a880b0cb611c431b52bf8ca61bdc60486f917d24fd45e785a517f14aee146837f07362e4a368c6d70da21b241cf83c125764e9495f8746a85b07bc05081f2a77f4efc51c83ab16e950ae0218041067950a627a80dc9f5f2e3c2c68b8097a32f145e847779f5e4f0202ec7ab0eee0174098535788f24d5a872c21b21ca42caa13c04d17215096302889291030e8c44094239f5e3fb2a10c0ad26c53cb637a8f2ca83f118421e50798cd241e2a0ec7710d79506e1d28a4aa5331adc94c86b8a8331dc475e54179d6a17547455415810a3d0438e541398162a3c1048b9e90f70424179887a9797166c5e545ed8c0a17b2a08c3991fd9503e1cf83c12089503634484d6a81702bc6fc540982d208647d0cfa106c5501e1f28354a80b0e9453f509b88724ebc824909b02a63deaa01c28f266d50062c885a317d14ffe14a83b1071d4ff631486bea53f19a494f86bca7f70f045c953f9878218ca9fbc155275d4fd62fd86af2091) (ReplayFast.packedGroup 6 0x1cb435a86ed0cae1c442e685f106760e647f688a510da1fac2ee803d08a60ae428682d50c2a182410689bb150608141008fa30ffa0d948d6420d8412083410588ed1f461ff43d68365026e31c230acc0b04122a3a286c6dd0b9617342e882411e8609741ac89cf0a1a276430a8c0b10c60834105806e8a1b14341fb8d130bd633ba286ccf10bd634c215cc33b073208a436e85cb0b9a2e7c5cb860911023d0c580850d06aa02b415c828d05162d541e88b26910325b41528a4b040e080c7db91a31a1514365cb804312761b742e585d104823d0c1aa8359110232b4286814f1712165c55c4cada01e07ac55c8591171d220636e8359127617442e790bd024e00ca2f8c04308d224ec36e86430c96172c2e88177066e147c8ef860704823d0c580808306aa0d644e781211ece17c4440851d014213848f9488187761b7432586e50c9a427c0558b5503d622040e58ab88be31b743728b5b0132427c2f883e502aa4aca303c0430c9a18ec16e823b021e0232143c6dd0c06272c115873110c211a439686b506c21c4449d85cd285641ec19e8177050e32b4046825d0a3e47043039178995b24ec36e8083021e042c7b6835506b20484807838920ad0a1e19e8177285611a449d864d0c760a1c0468c0f021e3bf416d83b88c0f05a460b83f702022e7c4b68606982f33542ea8d1097af128421249c98dca14a2430c36104561b7430189cb0e621c4449d86430c761aec9fd81731392273c4ea88610a3e0cf25ddc3a9263127562e585d1008609ec7e0824090c3190c31d86030d7624ec2e685d110c209d412d832528560232430d1790c06171443049cf8b9a173c29e843e93931b7430189cb0456158c39849458b9a174444193fb12761b742e5900721620cec09092d7246e1cec807486184e247040b483c3009a25146708cdf020617ac43049458baa086c6b88d6f020648021e1ccd30baa33e21b0c5cb173a172c85d42eba6022e72115c60304562c7a15acd510e2634aa115c9cb0b9608ac60a8603056a1dc48cd42b58b9608ac60a85cd0c06272c5ce93fb1826183430593d50dba15440b989cf05d63efc192832916360ea47b6894505690bae321863b08d21dc435b42b58b9a172c6098b410cfa2e7418786e9139a272458d832b0cbe411c14580f1078622941b087eb0fda1e1c15a82eb0fb647e24e7c30f0b9a172c60986f30dd227344e486dd064e0c8c13a8b1b16820d5432f83a9208e4c64145867d0776229445187eb0fda21ac07d82b505d61c648fc8361217d08ae4e593d50dba173432b86ed195a0c3c5eb89d513b2305c3078611139e278c19c8399241222943f58bbb064e0c8c13a8b1d16860d5498c828b07760ad47ee833d0baa08ac389836101f61e1c3f3824b19f2147c67f4bbb8b9a2f5c60b860313962eec65693d512764fec4e786430c761dc435b833d233204440b79276939f17342e5900713c6273c3b88d5c97e324ec36e8321064e0b3c7b693f706a92f5e3028289139632b49fd93d50b9a1dc44f18bd703fe2baa5ebc6030c76190c35b86050b9a2eec2e585cf269a05545b98bf1073e35748038ceb0baa35f423184251e0a13cc6c6842b17ad2eee4eb860513bd2ee65dc8bba9e273d9c31d85cf228602e47894d6b855630ba656c603163f18ec32193d6963b2c7c3028b1c93b701144ed4b718ada148a4e5c36f1395276e2e585cf08c649a41b849cb8c0618ec32193d706de4f545b889cb0b9a278c4ed86030c76190c35b8d6b195a35726b5c1110dca172c2e79007066633ac2ea8d7d008a118c2128fbb222532b62e585cd139f0eac7bc49cb8c0618ec3218b710d6e0dbc14093d50b9617342e889c9139a304c5ce8c150c1618344e58d8d0bd6341c1a0834704b60bcc6b58cad1c2a318458d81e1075235741998c8d022e056c0a087b901ea3e8a4e5c5cb139e272c08882810dba1b842e6845d1f7e3eec8cf90ac96e30dbc3b847818b960eac54443f98b96272ca0243c38b96272c187832506522d0458d9047075222a43c083f9077a0f0c5b8934d15c9278e5cf86051741276e4ed860513c53f767ee8feca80b4d34980540194963ea454153fb8dba17342e883571106435a9fbc6dd0c9a18ec16d93eb06420c9c1ac83e520ae053c0f5900ea7d7193431d82db06420c9c7b653d598222e8c1048a92a78333a41558c3c9fb74f042b88fdaa7832ff42bd8baca77b038426e53b1836606ec645851d1b4d4eae9de85d6a74b307c650848b19394cc61ee8d68a5cf33ac69282ab187d4b9613c8f6ca57717342e7941ea17742ec6034bc39a42013c69f85cd22fa05a40808b9f17862e22959cb89172e49d62c58b8ea17b1b741aa838901421cec2f883e4a0af1b742e685d104b60d5439d83e4a0131b7417b82f306a9401e2e585d105923fee13d82409f7b33942ea8d769f6311942924fa7985e32fc07d816327a934b600691248c0f181c7a84d0f99be362c2ea8d6e944b049c7d3467b9a5a0fdc68745f18c861934128830689ef190c325808909ee055c21a84da819b17342e8825b0dba190c32585cb145618a4042846b08c2483c26d8a650be2033439d89fc8be331343588c608bdf1d045488a1311d623bc97a83d107320ecc1ab83551526096412a865f24122294438868b0bde1b9c83a8f8714f229bc0c885a313f917be5488a8f0de6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc3c78247064a0d0c6b483bd036228e2192c6dd06b632ac1f281c310190c8e066820d064a0c8c03c934d06de021432685cb0c7617349108c3d0a024cf4194905e8a03020c7b68d0506ba172c2e882a5048233a415582af1a423564084833318be322c0d88a93151245341748fdc86470c94066835d041a172c2e68501054a4c14303860906220c8c5a046098b9617342e88d21184e0a1497289b10c521184233846d006e03ec6778cd5088a11ac6898d111a32013412f8d1507fa05ac3c2848b20490c8e32d8b4716862d141d483228c0f0dbc06645018a0217be4758209137114069a6933d019a0d74106864d0b9618ec2e6836f07620b7c114833523a22a4c5448a8f1522104e43492d487f330f465591af199d0c9697a832507f24d341d8933c87f33f0c48e4325a5ea0e64066835d0b9a0dbc1fc865b064a4d3420981f715262a3c1918a9088272bb45748aeb06470c8c90443258dca17344f289d711d63fa44ef86ed0f1a0c8e817902a854f181c314420584820cc416e40cd819a0a9c19c864d0c76081416d942b07724d341918399267a0ae41fb83ed184e19ec1c483d10c2a104c0d083248827172c2e682b907ee309c0d08a9315122a3c8a68fed0cfa104c4524205854e0c8c06683390732172c01f80ad0bde185410282a5077248349a690890a0207dc0e3914d06223132280caed15ca140454f460788ce044a2f7c93b16b60cf2102c03f0646033419c82050772284c9a685ee840b0a9c1918615019a24ec30380cd067a15b415383231c3a033419c8399041a172c2e68521238218241028a9315122a3c32b86ed1fda21341d888a5114628e443687ed10d606142eb89fd22fa1abc4308d3320562a443918a7d150521862e68a8f07ee05a41f68d150cf6040c22783dd284e28ac33e8f58840b0a9c19180cd041a060c0c091c11c3a45f410282010d5e218c6858cd71a6634bc1f7844f0cf6509c4308cf090c7387435791c107ee0fb466a8d151a2219ec227942719de21861a58279230a3db41e88aaa8c2b32d41fb8cb68c1342a41914607a2ea0cf43038c0114f215fc5fe4607807e181c5498577027647145de4607807e15e42ba8a5b02764712280c6ed2631104e3f68b128647033419e896912da25ac2e58b9d054e0ce449d820d0dba190c525850106ae435c1918ab9269a46141dc93f704ba09e41528d3f255e348463181690a4212948d18d7b08262de2191c50121ae1b741ab8a4b019a0cf44b58339127608340e1832307722d541f293f702fe0bf45ad8c910bbb073462345018bba140455c45dd92d624ec066833d02423d9c525812f1746172c5ce86ed0cae0a9c19c83990c9a18ec7c683b916aa0b6c05e80ad16f216043a688a70f8e07040c18b8e8a03140452545c984f2096a191c6dd0b9a17441ab90d707120f4412d82791956071466742a7819a0ce406686dd054e0b3c9f5835506460f4ca0085c915723ea457045c983ee14060fc8b9689ef11b423b4323854e0334a158bf0854f0ee49fd80cd1276083436e82a712ba4d3419e832307120d5413a8f6c864704844ae930b0c9a172c2e78f65064613dc80790a71e2a022c1419363187a369c2128c631af6123c52d44f78c96043497b920d2516333c62f8c63064b071c4fe432382421b74321863b0a3a1484191810d25ee0cac25282830d6e1cc43b8432392ba403c78a93610b110a9e84493fb024e05f48048971064a0c8c1cc80cd1276083436e942b067a4d3409792d72212156c27b8501054e2e8c0fb8aec854f4d3437285dd0b920a9c2f7c1f7152917262b685810af24ee45d642a78b9a0fe432f86ed0e9a229444e88a710da1f1c96a81c103ee0a9c5748ac50b922b5a280c5010bdd17c63588d5c8a1b0214041847686c3347467282ab18710bae17592e68573342c15c8cd685d7190c372863b271212948c042b9855630a206bc26904da3352066c0d70452010c49d820d0dba172c2e882b906760d8418793fb04f605bc090824113aa3d9c1908f6d06aa25140aa83e520de028427b850d05d64b5442f88a3019a177655c8b8f0b4e2e02066cfed07e60eac0668d3e8a1b2e8c57681f715250d8615c80d7045224ec106864d0b96174458f89b120ca0e548ef85cb173a2e8c5aa92d510be228ca0d8fec8573035c32185cb0c76174480382b913624f5a15cc337200e035c10682b922fa143215cc23b066e1b942e684770457497c089c46d0a4d035e15c80d701b20cdc106850d0b9605ec0a585dc81b304f419d40d78dba0ae439787310d62172c2e889b10c4e18941158043127617345d980d706ae435c12d82fd01b20cec09d8f1281b30b5408940d78dba0ae4398804312762ecc39786b10b9617444d886270c4a08ac1b0833707620b542f88f670226035c06c8f6d280d17c6106850d0b96053c2eec9fb1b1e4c02286c5cb173a363c5d1436180860cec0908f12857308ac49d86430c760ae435d93fb02e6158c4ea42b9808624ec36e86430b9618ec2e886250c4e26c439191930d7a02347fc93fa845708ac143c6dd0e621abc397422b841a11a4388893b0dba1b842e6822b1a7e1cb435a917d1a4225a4136855d178642b46c5422b8452172c2e886b30d5e26c470e8b9d17464b5442f88a3282211a419d81770c0d08369ea89cb04560d84430828704521b74301873108d2) (ReplayFast.packedGroup 6 0x348418883ef1f524cc45154863819a05644758a830c8618ec35d8863232a1d3c50c93d114724d347d448638dba172c2e6846d244211dc04382791f5225242b3478184561e0435a86b11b320334106811302b2284c54188eb1f5217049a68da714721d3c1cd8d588f0308341158a831b5e1acc8c8867a8a0311b433d42a783620684633420d8456044c06685010e8a0834690820907ea26e44de82a6841b044c10685010e8a03340ac85cb0ba226c43c091df0e9e45d410481a503722c5c30a928d184e0fdc15c47818226083428087450d5e03340ac85cb0ba226c42e68325224208240ac86e5162e148c2c383a70e9e03244308bb68e8b190c31d86b90d7a387438ec2851f1d140611585010c0f1ad43598dae8a0308ac08980cd02b2190c31d86070cf61adc10489b9137a140233dc28308ed181e089822b019a0564321863b0c0e1adc236918d162e3dbc97b8bb7015e30fa303c07f00ee03340ac86b1041214066318b170e9e0e9c6ac42eb8b9617447fd422b8b9a0bac28081130b9608aa280c2890c0a302a175c2eb0225083608980cd02b2190c2e5863b0b9a17442e78085010603c41208629041a140435d810f09fa13e421291c10c0e27346098b1b182a301c5ea860b0c1a07fc10593011f461ee42c98bef028e055460f8c970556324a303c5cb0b9e021421285d102b2020c12085cd163a2ee460b8607184602bc7bc46078baa35aa280c0850b9a172c04186290ba203340ac82410c86192c31d810d02221adc1758b1d0a021c745dc86071f7a1d3c33d85d5185e0abc6a3467b99c2308c2458cdc8c0f17642ea848919c11766617848d1ae1140632585cb0c76173c85a84b308490bae2e585cd180e08ae1048f78841b02142e685cb010618a42e880cd02b20904674807100f2190c31d820d021a044461e86b704562c5c1578d590e9e318c541422b810a17342e580830c5236642e88159048247342e08da70e9e147419f420d810a17342e580830c52044c06681590c8618ec35d8d21041a2c5c1048a1282270bac28080cd0c8618ec08986bd172e05642e585d1174217345ce89e3045626c43758b010cb62e7c4b78a4b232a1d3c19c833f06ba40ac44b886d0bb228648ee82a9055e2d6c61345018c86044c5cb85cb174217345ce89e304561b74325846d244211dc04382790ace0d6429e84d71f5d0bae06681590b9617445d085cd173a278c089822b13621abc7c78285019a18ec3a8815916020cf428e82ea845717345cf86f30b962e7437580cd02b22c0432d86430c76348435c8b970456154438a889710da17641548d590e9e369c8c18a4a84572e5c6d0855317124674525815503f22ae2106c5cb0ba2020c08782412781044e2e685cb173a278c321863b0226083408886b70a0208aa106c1130b9a172c5ce89e3019a25ac4b786430c76083428087530ea21adc80384691f7617c628e833c8a0303344b5896f14964ec4153cc630e9e3562106c1130b9a172c5ce89e3041a1ad4115d1cd172d08360898ba1019a25ac4b786430dca18ec3a986b723360a04199836d011a118c29341138b96173414186291f1e1ac4236918d172d0336066836f02262e8c2e58b9d0dda195c2e68b9f019a0834142835d0dca2e84314832508da40ac448877d16e21d12106c113174608ac08980cd06ba08342e585cd173a2e7c1b78ba12056225c448886d0efa4b547f6822907320cfa115c0cd066608346ac8113019a193431d8335174633a41158c3d05be0abc580422b92de19345ad839528362d52089c6070ee2044c1068dae8227181c089822b019a1b942e585cd050a18a4192846d054e1ac429389e716b60ccc3268395277e3572153c2851f1e19ea089c22b019a0834089836f0b96173428082850c523e3c1998077054e17c433dc6430c765072280c3331ab20eac47782a78c9a2d6c1ca93be822708ac06686430b96173c0898607064a0a9c33d84250a020a049ec467b8c8618ec23186bb059e107c97b4501819a044c3038325054e0e64115803f06ba1b7432186e50b96173c212916727b205e4187810d1f763efc7ee83bb16dd0c962e585cd050a0c92209d16708490c8e321863b0d761c9435e4113819a0dbc08982a70456033458f810d059e4f84982908907710a9e11580cd0c86172c31d85d106de0cfc85893d68227033408987292395044e0668285022508ae06685cd0c0e0dac15383350456497c089422b845603341918607054e0cc4114835d041a17346ac839f0f0228d42098b7282271b942e585cd022618a2115c63b0c9a17442e580cd0646181c1b582a704820cc416e9079066a0db410685cd13ce2dd45a389d5077a08ac1ce867b24be140233dcc8b1ad20d0c1f28cab0c13070c3f945018ba2172c066836b054e0904198863b0c9a0b741b689e713aa0cd4372811284571b942e6822b1ab10a9e06683230c0e0dac106864b0b9618ec2e682a70a020ccc30486291f1e119c258867b16422dd45de839b10c330ac6a3848b1a9919ee325863b096219ec66c8c2b1a8e35342458b05055617c4686467b873e0ea457c4609987a33a46ac82af16420e7c57c4501854e0c8c7ea432588ce18a2153c0cd0c0e0dac372864d0b9618ec2e682df06660a9c326863b05b60c8419182df019a0ccc9f582a5041a30f46748d050802322c859821b0fa6)) (q (ReplayFast.packedGroup 6 0x17342e787a70f5a1ecc7d18445089235bc86c843e802703540978013067903e62e885cf007e4afa009c1e11ae2040c01c82e501aa34bc0b2801318a601243c2896701f21eb4029812f0c86172c31d85d10b9e010c5768131022a003408c8033197e026c61780b1054a26c435d401381f21eb402980d51a5e05940098cdd008628949038cbe802703e43d6824d1a2207846b8810305ca014c06a8d2f02ca00e49638131197e001c0098a250f0a00fc3ea8c2f055608b2126c0d51a5e4b1c65f81e520124a9a07cc1e11ae21f6418c810501f209346888c5319f20f9e13a82f31ed90c660f08d7105ca035469781650072190c31d8fa3009e01340248d6f19f2314c18c808b08c23db417986ba863300e40f08d7105ca035469781651f46013c6b788430b9a173c21e89cf097235d42dc84ec85cb111422a844915f235d20f0c0d5025e0cf45768d111a5e0fdc0f08cbf0232035469782e52261078606a8d2f02ca078407d80f5185e314c01f8051144a327458f81d1212d078606a8d2f03c20fdc18c41e181aa34bc0f082e584e209b46bd86b31a21078606a8d2f02ca078410781d71ac2070c172879507ce0354097833c87cf03540978d2f02ca00e42e585d106760d8c89887fd022a001c00681171f4621e464e8869185e35ec05882a513610b9606a82e51a5d078606a8d2f025e078466e8aed1a2209b43e682e58ff605941b141e18f9a1fec0a2c16504d20d8a06ac12f0dca14a41728d1102021fc40b181e101aa05149528c2f07ce43ca4ebc26f24652336087810b185e314c1f3809101611fc60f080d5036206d461792a51aed171617b920e85cb0b9406a43199a220b9635a8d7c83c332fc0a281358f52448a06ac1450faa04bc01c86e50ba2173c0f080d519f2013412681351a2209840b182e51ac20c6417182e718a601442e287f1007e041c04c803313ae039a3f8c5c501aa33e409a8d1104c201340f08039185e0f9c7d345c5826a344406a8cf9007201340a287d5049a09840b181e105ca358418c82e718a6014417187a90ba2173c90780a100f2041c0198c2f022a449218cc1e10f121fc43d0864b0c760c7418c83f5054a0f9c6be8d47185e483462992a1197e4b7c1c484ad0e9e0ee2172c261009a0b941f7902687cf172c2e882a5055642bc66e413587ce314c09a8c2f012205143ea80d519f2093402681e11ae2259c01c816314fa06c466e928304be1e243e687a1119a074c2e28d60919b034427282108b8b2c741a18c9c826b0f9c6298281028a1f5406a8cf9049a01340f080390b961744858810d19ba097c09a82cf27c20cac65f82e3012a058c0e387890f42033a09ac5d10b9642c466e80d519f205143ea87a91a8e42cc152916f013632fc08c81a902690f9e0a287a900a2058c1f3803f01323d9c08a8a951a8e06cc09843e781aa33e40a287d5049a0f9c0f081630f52259c61781b121e2337412f810905020cac1718b0087cf0144140814512ce172c2e88043048242c419882a5185e351c0de90f3119a056c65f8a25193909366b885cb0ba2041407c80ff1a22314c61790b1153e337415290b281ab07846b882771eda035408280f91a220bcc62941e1888a093206ac0d5068e32740ad83411ac22c1401c8fa30f72171206ac2771eda0b8c1a08d61068e32742e585d116421eec3dc87f50f460f9c68882f318a607849f180d5185e12e425f90b11ade337495d826b1af50f9e13b8f6d05c60d046b085cb0ba2099c66e824106620a946a383e7063505163da814516430d1c1a08c9d1ac217160e7880c879b0a143948f8e849b172c2e68d7108aa17146ba87292441051667c87e10f961b7432185cb0ba205141a18767019a35f45908d7b04ca09342f58d6f079a091c10d8cdd06de09f412081590ee10f366b086dd0c861d9c0668d7d02e2193417182e905ca0f341e283cb18a6344414081090d6a2cac7b281e520652cae6b88aa1127207944d991b9237e058c593c103042109366b085cd049a092c17283cb0436344451a8cdd20a20baa590cd610dba190c6be8cf90c961b9432685cb0b9a1c9435792210d6235c4230846d1a220c146b784d70a8a35d4172852f097a2caa575cd1115d635ea0a2c7b5193a056c08b8145163f14b42e685cf0a6214d46ba93ed1add2c760e68c5302120bdc90781c5197d2c6e02682650f092c16026804b19f20d1c64e4b01809a33748e0821b205121a62228869089a2be64e78d6e95db401c19d4aeb8d6235f2574c4450cf61712572c2d524192a7e04c916e952b02640604a7da00e0bac6a382a5036e02c250cc0910b9a173c90b924d1ae212e4262911d1add284e131824693cf03d40808c4c93cb09e47c749e3838a071c62249df808217442e780a1024600ca4ecd343262e27f24ebc1eb025927363e4820e9397325465585eb193d26ee69581b323a62d6c6384971912e36024b6c4b90be525a64b4845908ae36424b4d0cb1b412526226844b1b4125162e585cf2315225e6cc85eb19f9220632b86ed251e414a434c45308b235d2431cd6f0baa337a3c0c5d519c517c66d78d7d0baa33aa106c18f03223d9a089d3bf16aa506c5d140cd8ba2172c066815902261dbc7fa82410c761d4436e820d0be21cba115c20911d508361b7811382261e043a280cd02261e04106822b02b2284c54188630d5e) (ReplayFast.packedGroup 6 0xd0464c4c9b8b9a004c231919d1e0a25248d085cb0b9e109424286e50a4a2c7402285d1066a305464d8051021604140198f47011e09741408c9d19a7040407d8c26993b32b464e878512ce02cc65fcc350b7e30e24a4c9491b0a11646c54cad82d605746524c9d9f461e143e78967042202cc60f81c51841326e60a91a118be316462d8c491832311462a845902d616fc13580fb192f14cc0304c79809e013467d4c539b32123461e4c2f891a4a0a60bc16b02d234da60ac03b006e308a609c049002617340e38bef04220b8c3e487cf15ea3acc25c85f317e23e8c01d8ce124e6337a5f8c25d1eda10025f7c1c7265e4a824bec10312f92fae25f879c97cb00e401d8c6897bb190c32584d7238d2f5e6d091e31b152f56655844d193d2f0e6638ccf0e2632da5dfc11b23611c963928324977b2bb435d4bb98a422bb25d9c4a9247d2eb61428f469757133c2f94ba58c8618ec35b4ba39b3212fc6c54b9f82b6425a5cec4b90b324daa5bcc4b90b322f725bac5cd16e713cc2f94b718c8618ec35d4b6f82b64f3a3e1c5690a6a1f0a5aac6af187d2d1e22592b0968b367c2998ca6949b1b942e585cf1f6210922baca4d019215d40ac8a6296871e9442384ec9683195c3768f769657032c321864b0b9a13742f94b218a6646c258fc71305112c762e585cf08c62f5a582cd890a6a329a580c3cb01992be65df8bdc95d71bb432b93aa953f2a7c2978531193d2a7e6c28535194929f62e585cf013612a48309258949f014c09380f888271b942e585cf08ce104a50cc74f0b11277e22f89ce93a714cc68448cd8aaa21243d9814691031b74372805300ae152a434c05120d91e3684791728c6b05dc91a45b582423d9a21ad0170b6a10d22ecc5cb0b9a47522ebc5c1037229422dac5730aee2ed221ad017150215bc52c424d894a4ae20eeca770af6293a06ac57d0afe2eaa009c0d51aee093465f8569002630bc0d6929c802703546bb824d197e15a432586e5002631e402086dd0c7617342e885cf03ba014404c920d247e00cc0ac84ad0242327458f82e50a9e11748d242e597b6299c2bf8be083bb093465f80d50c86192c62981dd09721374270845d03c214b41728c9b19390b9637289cf0a45077662980d50dca077429182e5098613146b88d6f08d2273a172c0d51aee093465f85690b6e2f1a0eec24d197e314c0ee80d51aee15a437286dd0b9a173c64e8b1f05ca2b4456385b50a92153c6b8846908790b960f6824d8c961b940098c790dba190c0918105049a30bc5ad809b00a6015c55b8a7f033632742708f85163e2f144c8424d802631e408280ad049a192c31d80d5096a314c6bb86431ae213742ec85b509862e92126c01318f2041462980f301aa35dc12681111a2207542db81b914321e7c57a89670f92233410881691a5d09360098c79049a11a4325863b01aa02b425a810518a603cc0488d770c8613fc25c84e1139e32740f180d115ea1f242db81b902ba0842126d1a701ab004c63c851d01aa16ec6ba410580a2277a06ac1051aea03540098c7900821b74372824d0a5a152453f92910a8a05bc09084cf086a3d9c62982e50b0e175c27c922e8baf056495c8c2f01e600dc024801318f205bc020825d02d607540308a1910d22bd46bd87c9050a3c7c3578e1d042d0b9608286e50dba035412685452522133c7fb8588849b35d42b685cb03c235bc2978a6917ca09345f58589094a0b9458485d7045222022ebc5cb17ca195c37685cd17ce193431d82df05b60e643a688a510da175c301860505121ad480642e58b962f9432b86ed0b9a2f9c0098c790dba0eb43c68d47114a21b42eb86030c0a0a241998730849b29a40ac8587257204cc61741e18b9a173c31a4133961202bc5d341058026147463c40d5802631e454f8105197e072c06a8c9d02ba29f43de885305c903560828cbf03962a7c0098c790082014c0908f6701aa026461781a1049a35c4081816b13a6078206ac01318f2048402080531ece023c54f80d51ae2190c3258c5309ba130c90b8a610f4214741008b4f03c235d2082ca9f1ae2004c63c8041024614746ba816b026607844248af50f6604140298a251ece314c0479216820b35d40b58105028e327254fcd71002631e42dc824c94fb046c58f814281ab004c63c80d502d6093206acd7101aa32fc0e58103002631e410b87cd169e0b960f0824d8a3a35d20f0cd71002631e422a8555163e04cc0908c9c8267004c63c80410c86192c2e685cf0a5a2c7c2978c9d1ade014c96b8443277a3d9a06ac103002631e42e5851d1aea05ac22a8105042e1f343fd8b4f01aa34bc582833519ba47043c485590aaa097c13587110a5e33e46bd81331add04160098c79008207440ea8c9d18a6014c51240d582d60d8c138826d15d5004e06a8d2f02ca041400981e11a22093461791b907ee04040da8d77254a35c42de82e51ac2075c3f8cfa1042d0c6610b87cd0ff60faa172c105002606cc6a391b90712065c0f08d110202035469783f7020a004c8dc81650386079c10b8c9d0f92045c58f87b3243d093608281b100250786082801303c206c461741e1820a004c8dc81b327c2351a082c0d51a5e04bc13682691a222bb466e401383c235c406a8d2f02ca004c64e81170262093408293fb1a21093608b804b1ae2035469781650072))) (q (q (ReplayFast.packedGroup 6 0x430467f879d163521460599283012631640828cc68f3b30d4326863b0b9a305c199833505be354467182af141d09de09c80bb186a175c6d08d8501f600dc2e585cf0026118c21284850dca149402280550f3a31640858105198e024c059879504ee4ee23cec0fb006e17342e892830f2a1e4457a827704b60b8c9f181d3039a358c1a58ca484ef097413b8c172465175e2e585cf0026118c21284850b9a17cc5d584b918b210ae0ea90e08827190c32685cd0ba209dc12d8f370682044482141398176192c31d84b30272104c6cf8c35091a175a209c1390206004c2e585cf0c7602ec32584b3084a116c2338445149a46540b584130aaa213c5a788430f9a10ac3ce8851037206ec6188c2b009e0cdc66e48519872362401b81b7009e35547d1833304e234ea3cec84302060864277879d006e12346c4804f1f4609c41358d3b066a33923cecc31009e337411483370c2a0fcc615442b8206004c2e585cf0c76192c259842508ce11146d38c5309dd104e0b581390026172c2e7863b0176192c259842508b6119c2228077149a465402285cd0a5a104c6318da71b162f5c62992d714aa070c215879c882718ec32584b30dba104c138826b0c2a21443988d3b037212342ec8a5690a30cd42008cdf0a660d1c649461598460cd461444138c76192c2598615232a104c01b8c15066a0cdc6148c2b0e260fcc4284615809e3624618889503724d04473441382d6040c8ca8fa30f0a213c4b38559082622f43cb83330c2922f68ca91aa912b362461881b9091a1762209c1050a5e36246188c55037230ba09cc0130b96173c31d80bb0c9612cc212845b08ce111452691951b2230cc6cc8d8102d600dc07d804f027214bc030413984e209ac699833519c102ee00980450dca2c7405d80f1020604044be8d1500a202647b384130a4a014402280991ece04e45e1441388260a0c09c8c1c81771b9405d85249103071c5f5478d8f1a332c0cf8c868f1b06940da8c668aeb36540da8c7e817702ec0098b1d0c86192c2ba8105149e2d6c02b8881239e136c24288950f1a317c5eb8ba313011e3602b8a4f195a25a48ca878d0c22211c42984ef1b22360465088bb8a661552308c0470b961844302860d117601ba308c0470b9617344e088bd0c2201ba3c6c057149e32b44b491950f1a211c42985591b2231646c284bf09d11e363218055008e25a48ca863b0d76293c65685cb0ba242c49f084010f1a01bc0dd803b19b12256440805700aa172c2e688e311be2344860897117ae181444a457593120ccc2ba8b45996a06940d18d548aeb18ec4c483330eae0cd4372864b00262c7405d8969232a011432186bb050204345c88b4502d632b46c88d9f00a616d47a393b90132116c62c84db1b0a12fc2ba8a5e968b190c31d8013163a1aec08682810c9a0ccc1ca8757066a304c65c8401168a014491f841f1e8d2d166248c4b168a314265cc3e7068e47fc6224b918c9a0e546678cc7196232e40b5803b04d62d1465983e70682311c65e804907d23f3a5a2c03b009a2e447e783a9073628da2dac0530b6926260098b1d017646544c48c1700262c744b486430b9618ec2e886bb21620ce406082cf01324bdc2428b44931302ec0098b1d008a190c2e5863b0ba21aec858833901820b3c01092f718c6121430a8989034a365444a8d9e996b332c0dd8cb89787009c58e80450c8619342e5863b0ba21aec5e180c1216245bc20f91e49787009c01186430c761aec8b7810d064e02325a2cb45199e304c62f4b4592d226246098c5718b2313c38988949313331c6618bc311291e366cf8ce50f1a329a30acbc3034a46a205dc013082604f42e585cf0026119c212848508262c748ca85cd131205ac05d80570be63c145ad84b90a5a152c6ca8d2f1985152e22a84e91f8a155205dc98902d6172c2e7801308ce10942428413163a465405d8d811b1211546a3807504ba0a1413c827f05062d6c6988cfb19be344c660804d00760fdc0d28fce817726242e585cf0026119c212848508262c748ca86dd0dca02ec30a8d471986293c5ad854b194214cc4c946158896013c0b5807504ba0a1413f828316b632d46588615007645c403081c30a5a14cc96b8c9081772624225804f02d6172c2e7801308ce10942428413163a465405d81a5034636546aa833719ca00ec6a3825d050a0a0c7d1806122ea1f3c2968b45042e070c96b4d4788ee274e3888894817705f4225804f02d6172c2e7801308ce10942428b1d008a17446a38d6108ee1c444e98053024202ec60e4d6184ba0a1413f82831a6633846b08d149a8f112c027816b0b96173c0098467084a12142e684ef112a21044238711169e1f44314925f0aaa084412e852d0a66070c3c492d70076324a4c4c5cb0b9e004c233842508262c748ca898916b6351c6634d6187ee00ec7e74d479b3e34be0d28d118ad229c267cc1c724e526266c8805100ae2da462c8d85097e26224e9c895198636044e98ca093b7276c1924cef8d5e368a66ecc15187a30d461c8c2302d616fc66e4c9d81ea1734009919d1e0a252465691a1163a305464e8c3d186a30e460f8c31184616fc2998cdd84d6018264ec013163a305407a85cb0b9e118c2128485008a190c2e8809125061e543c8878915ea09742008bf100aa0b8c019808d019e044481d81cd01ae) (ReplayFast.packedGroup 6 0x2a1c04c9258840f05ac2aa88491056081c081810112fa360468a843307ce225a103c555109e152c8fa8d808407004c05a89450b9617342e785f308b63c1425c84250a5a148424284a901a62a1c0b585550a96214c6198c7f006e06c446b806e827305ac00980b5128a172c2e685cf1b32473408181390be6116c78284b9084a14b4242854a827305ac00980b5128a473409c8c3d0406366408189691b16013c01b87890f9a08440e187850f5204d42908061191614b45eb912502e204540ab41399b16013c00980b5128a366408191cd02d625a42908c8b007209da09ac013016a25144b485cb0b9e305c1038139026a36846cc8c3d239a040c29084a91916109401c845b1b16013c13bc0610f0a2f5c3d48a4f2246333a09ac013016a081c09c8c17128a25a42e585cf0a4204d469b8d33185231c42e18103095200e4212845b1a62013c03087850a661ea464c9123149e32da09ac013016a25142908385040e04e436e8731182e25a409a804906e60c5c2e18c331766315a09ac0b5002614844a285d71b22320c61a810314fa09dc3c2813516b1175e05a80130a42251438982890b8646f461984a914fa48fc8db8b5912fa10ae08c8244870b190c31d8bbd17c90dce00980b5040e04e436e873100922c7c18bcc351766316213bc0b500261e1403787a910a64ab46418c35224629f46634207840e09bc138826b1a162ee466b42079a7e09b41348d21177233a209cc0d301f600dc60b8013016a25144b485cd0ba204e469f82030a42322c90d83ed22fa35a409b88830f5a4f7c6824203802606c42908c8a827302d40098139040606c42908c708407034c36e873121a504e606986dd0e62004c05a8139163e1484641413981a61b7439881b121a5034e00980b5128a46fa05dc0130a4202d637280bb0a4a034c09c8cbf037206dc6aa8333016a034c09c8203040e08243728525006e06e40d08d9f1b4e34ec66584590e2609c40828c5b00923d4209cc0d30dca149413b803701f606e40d081b71b3e332c6aa816b020a0ccc62d8d3b009202d46d384590e2609c47e440b581a606e437280130272118c29281a11996041462d8091036e35541998d3b01f6172c2e78425090a1acc1c283371a3a45d468080d719ca0b9c1558317016909de06986e50272149405d8c39037630ac1998b55185230d436e8c3d0e622c7a10ec28708ed034e13b86e5002604e423185250b96173c21280bb008a1b742e685d1043a034c47084fd06e6231c07d842b0bae220c13a8f47011a05bc1ab45d79a4222f468e442b8026011409c84630b96173c212821d11a2238413b816b017617341b988c7006e175c5d5889510a210ac4bc45d7817604e42e585cf0026118c2128277043a01144708373118e00dc468816b129231e42eb87890f2a2142470c21d0dca04e42928053004601cc49d8c9b066a3272428c21d04ee05ac2e585cf002604e42318425090a02ec02285cd06e6231c42880b31e0a023c8ce81531ecd2346372852504ba10048e1833527f6014c08893b890a300dc0599283001e317c625920118a9175e10e827702d6172c2e780130272118c21284850dca149405d804500a2042c1b988c701f6214412e93b886e71b7446840d3843a09dc0b585cb0b9e004c09c8463084a121437285250176011436e85cd0202175c069805102162eac4a4837318f2214446388d186e21cc2428c105006e1e243bd87950166023c006800f012616d4659912919210dce10e85cd002604e40698bab12921b942318525020a175c080827702d6172c2e78425090a02ec0228373118e214402788dd11c2239c3028d8a90a300dc2e589730f120a9415587951e86494c65840d38dca004c09c84630a4a08742eb810104ee05ac2e585cf084a121405d804501a622541b988c708562142463cc3d187222f62df90d286e71b743988373082522562e585cf08c610942e6804f00922dcc62a442b88b210ac62f4851806e172c3c489730f2a0a9415592831e8631222ebc26f04ce09b467483351a7d10ae2e585cf0026118c21284850b9a25242f984b90855034e080830f043a09dc0b585cb0b9e004c09c8463084a121405d91c32392175c01b80d31a0a312c22c933a81a702ec09c85cb0b9e004c231842504ee08742eb803723920c3c8e1810102d612140698c5f18b6116458d85bf12e61dec7e7896706221e3c059800f048d034e01b85cd25060b9c3ca87910f122bd44a4896d01a5175e3268643061e0c1c61c8c19184a16fc1738a20843b09dc0b58013027202ec36e86430c9a1acc66983850bae0c1c10e8c25183230e461382e70b7e231c8a68bef13b630843cec35906aa079c0cb421d8026118c359816b0b96173c2128485043a347462685bf2506259c3e585db83aa08422ebc3850dca149436e85cd00a22eac4ed835906aa151491b438580aa175a10ec16b0b96173c0098463084a121410e8d01189616fc94188d912ce276c3e58cf1043f0fdc10c421d8c9a190c00984630d660c1c30185cb0b9e109424282610f3a4a0c17387950f22288c50a82390fc62bd412393e32542086c10e821f03a60e149cb85da8f3b004c62d85bf11b2276c62783f7281109de13b8cef0271175e4f289db050d09de37280130272118c29285cb0b9e109424280bb186a03ec42889670bae00dc6d082771292)) (q (ReplayFast.packedGroup 6 0x192c25980bb090a11942e685f31756273c25c8c5b194e078c87043f98026000c28d80d30b6e30e407d863b0a3e293432584b30d66369c1918163007202ec242844d07f2316c941879512ce1eac9198b1b21f209c46808ca7068e34ea1fcc0130006146c31d851f149a192c06984b30d6616dc6d38c390646011402883e7144a340470f8ca6870b03ec1bdd123211610aa191c63b0026000c28d851f149a192c06984b30d6a3232069c0d30b7a004c58e80d30006146c09ac5b71b29034e09a93e1021a17442e590b100262c74001851f08ca011437280d3020625f463f8ce11986014404c83e727ba448c7b38cfd1a661ebc0968173011a0a0c8818d9881a704d49f08013163a02ec001851b0a3e293424280d318fe319c1918c43038e0dec3d28af5108e1f24108806b09d22cac25f8c7a86f7071c00980030a3e173467c8eb312da31ea191c5d10b9642c400980030a3e034c6348b1d18fe04d49f08be50176146c526848508ca0114372805101320f9c9ee8f6718d631c4096804d04be05a44e78c7b089244b2069c10d002602ec001804501a6014404c93dd1ece04548bb81c32012039a069c13527c2004c58e80bb01a617442e590b10026000c28f810d008a11947dd833c840704640e3917681a7058c029805701a6080c08b917713c61772101c0130006146c28f8a4d090a327c6228c910892220209ac5d10b9642c400980030a3e0cfa069c97d0026000c28d8d9518ae32840e692408177004c001851b0a3e45fc05a93e10176321c0dd8c748177004c001851b036a06cc6aa40b58026000c28d851f0f19000e00985cb0b9e02d44a2800308ce10942908485095204d414180bb01a6351c64181b1186904d60098003016a251409a8323064904d600980b5128a172c2e7800308ce10942548521216a180c2b68135190630d40d891bf14f62bac5404135802602d44a2800308ce172c2e784250952148424280bb01a6351c13f833c81a730cc0d88c7e817702d400186030ada02ec5758013016a25142e591bf14f502ee00980b5128a172c2e7800308ce42d48df8a808007172c2e685d10006097405d8da101a609bc1328d1919fe42c41c2825a817702ec001825d026a004c05a894512d2190c32685cb0c7617342e885cf040609ac1bd84a9084a116c1fc834104b60d1c2ac824121620cc4976455998d2338466d8c9319be170c08b81cf16410fe62e585d1238642c4200437b8006080c13280bb026a004c05a894507f233f42e1837a87f302ec001820304d604d412e826f040a01941a383f8840b19342e5863b0ba2081466a43f98b9a174412d82e306820f9c1c28c691846336c6498c49039e4f8c78b880c870b172c2e88241200e41e21bdc37b00d2019412e85cb0ba231ac8e18c25080232540d88241054a43cc8d787cb196608440e681cf18960c5c67b437b80d2019412e85cb0ba20d1c6358c250802090415291c3036243cc3e5821904ef0d1c200900719e60fa41a18cf6840702ec001806900ca097409a8013016a251432685cb0c7617448e68c8b0406090419882a51ab206cc13b8c3d05ba43cc3e5821104320fa46b4834319560fe40e68c5f062f04242e242778176322c05a81350006004c4a291cd04060cc46ac81b30b9617442e784a92162109469091c308b60fd47ec834717ad080e032801308022fc4674834105c6099c1a38d691a4232ac0e783e7101a317c3dc91e70f46333c9f18a7d1879074e0d08d0881a736841358ce28007004c05a85210006320c1bd81350406081c00980b5128a3644081896906e6331c0698a7d1869034e0018013016a25144b4837b1906364408181350406081c1b98cc7007236846c292330f9a034c02281b1224e08446528053144a0d0c62c81d31ac5080e0698013016a25140018d91020604d41ae89690b9617342e785f308b612e42128521090a12a41bd8c8309d230d418b81b11082235c3c44003802602d44a282770006170c09a8013016a25144b48203040e05ac2e585cf0bae00e43c2806f12ce1ea441a8559084a02141c2837316b218448758c328c2336048929127002a3284218834712e1156600980b5128a170c24284a90ab230ca2ebc003002602d44a28521237904e63c289670855000e09a8013016a25144b48203040e04e40b5835d0006121429085d70c220c5c03086150a5e31ea30ac20702d60d7418b8fc900c246ac0d8852f1861184605a8013128a25a409a82030b9e172c00184850a42175c308842501120214103816b14fa48fc0618027011e185401c83730f1201846608c470f4214b429992131922070c0ab461598f6319c62184bf168633e2308c20702d6004c4a2838518fe00e403045d7802625144be923f150d000e00980b5128a09dc05a8013128a25a409a81390406000c103816b06ba175c308831700de211c4a2852109de31fa308c013128a14842548c7f18f612fc91f8c428baf02d4009894512d204d4101820702d600e4037884700c213bc1c24559836210be69680b2885706849294317807200ec01b86151835081e63c83472341000e0b58013128a01142e58207062e0e142748841108e1eac5a785590c22000c2908c7b0072448c0378cc1009246845128c54800720bc9198003085e18144d54385802625142978d8086e7067c21543178026251413bc0f112fa) (q (ReplayFast.packedGroup 6 0x293424280b7163a334c8bf80d304ca087c3e587cd03f6309c4eb8c30843f004c001851f0a3602dc58e917f008e334c0348163149a121410c82450f5207ec87c8c27043e307c1f783431859091603481630026000c05b8b1d008e334c13280d30c0600e423280450b96173412281790826470c1038785089a363439382890c1e182c6014265816e004c001851b0a3e2dd4526424580d2058c00980030a3e146c05b8b1d22fe011c6698219002602dc58e821f0006011c0698cd300d2058c01c851b0a3e29342e684f30be609146858d3104de013c2268784848b01a402380130006146c28f8a4d090a09c41fb8d13089a44aa10fc047184e0fdc61440d38026000c28f851b016e2c748bf804719a601a40b180d3043e09143e582190d5e3872122c0130006147c28d917f00d2058c8eb421f81a6004c001851f0a3602dc58e917f008e334c0348163149a121461e917d03f6490a069c0130006147c28d80b7163a45fc0238cd300d2058c526848508ca1b743728179079a30f469080d3084e07ec3e5821907de36bc6b487270686153c2b341fb92ce1ea421740b78c8618ec02380b70d75034e03480130006146c2328da71b16273c1fc40b78006004c05b8729064902de05d806902c600e402380130006146c232851f0c86172c31d85cd0d7a1c8c314807504ba09e405b85f318f2034c3d5878903f611242ba92c91a6507ee03480130006146c6c48d31036a4b22069c0bb00d2058c02380130006146c28f8a4d090a1f3442080d309de11246898d891a620fdc0da821881a702ec0348163008e004c001851b0a3e15d468a821f1a6502ee02381030202345205bc06902c6011c00980030a36147c5268485097202dc3e6884109ce15d46998d1507ee040410c40b78c96190c26b87ab0c76004c001851b0a3e293432584b300d2058c23280450c86173478289cf0a5a137404c8f67022a04c48da806902c643ea034c0470026000c28d851f149a121423285cd190e31b408080690be63c144e784b90aba31942db81d102ba02dc1928c7109e60fdc63f82171252139a05bc01300061734034851b0a3e17cc0238a4d0c8618ec9bb4069808e004c001851f18da040428d8c87149a1214325863b18f602dc2598c7f0b821124277884100d202d40dd8a4f18ea31940ae80bb07ee31c46468725191609bc919833117c902ee00980030a3e18ec28d8a4d0c9631ec05b84b300d202d45278c6502ba026c242804718da040463f8449190e170427788470fa221143fa821703860734621810701ce483417182a5063501a600980030a36147c5268485008e31b40808c7b016e31fc2248c870b8213bc42387d1108a1fd431d864b096602ec109821900d2057418e8c6505c6293c63381c717ba310a05dc0130006147c63d80b7008e31b431d864307ee31c464687250d7502de00980030a3e02dc64580130006147c3578c8c816f004c001851f163a306c01b851b22fe013c0238c6d020229342428465008a190c32685cd04de113405d8c7102f2104c05b8c6b021617ac1838c4325060b9c3ca8791166e1e2457a81fb27c502ee22680470026000c28f8c6d04de2c7460d80370a3645fc0278101190e05a41fb85b71f9d02de02380130006147c6368b1d1836146c8bf8465008a193431d85cd02f23cdc63585eb016e310c0288c0f220a09f463482ab141d02de00980030a3e11940bc80451e6e31ac2f58c1b0a3645fc0238c6d149a1214321864d0b9a032c94182e7060e1e5449887e3011a092413e821b18d1011e00980030a36147c5268465008a192c31d80d30966044435980b71916091463d804704e20994638924718d5011e05b80130006147c0238c7102d2034c60d80fb006e18ec28d8a4d0c9612cc3598c8b0646044405d8485009e11349198fcf0f2a0fb4941842b18ee310c2e28c66808f034c00980030a3e02dc60d80fb006e119431d851b149a192c25986b31916044405d8485008a4f747dd8c4300a6011c02b928318ca31ec3ca815d222102de00980030a3e034c05b80fb01ea30649ee837b95da0cf205bc163017602dc13bc7950f5604da122c013000618ec28d851f149a192c0698b75096502de31d80130006146c28f8a4d0c96034c25985cd0ab20dec05b8b73186102de2ac837b016e058c13b80130006119431d851b0a3e293432580d309661acc05d8485008a0e1494180b3011e0014006824524a2175c02989cf1ece049c66045d78b9a2f545d58c448ab309dc00980030c76146c28f8a4d0c96034c25986b3017612140228c3d070a4a0c6678c5f00a228941fcd25119550dee0278163007202ec2268a8b016f18ec00980030a36147c526864b01a612cc0888465008a09c41358265016e30a49238c24816f004c001863b0a36147c526864b01a612cc35980bb090a4a0c05b82a505d610041f38c4884ef004c001863b0a36147c526864b01a612cc35980bb090a321c61c8da70ab2058c07d8d89009e113413b9283016602dc62d800d054a0f9c12282eb080109de00980030a3618ec28f8a4d0c96034c25986b31b4e15646c4844d187203ec643816300720c8c05d879512ce1eac91987cb163643e41388219194e09dc69d432381a6004c001851b0a3e293424283230b6e30e407d85591b120fe41bd8cca8ab3004c001851b01a630e431d851f149a) (ReplayFast.packedGroup 6 0x167c4d441fd80aa01443298647061906f60de81fd043e26042d08984843f16ac2d2899083fb0154029870f06b60f740fe85a90b6226120fec8f50b4a23ea0dec05700aa0144029869721ea0c341ee81bd0e1e482a0dec1bd0b5e16a44c841bd91ee168447d405d8b4e26a202dc10b099e13fa02cc45b2775002602c800b0012001c002805b037a017479040a581d600ac01480a3014a3d14999843c830f0bcc26991ed0bf20bba0a8c5130dcd045608a8002825b000c952811588222722034c03f0ba2173c4344063800610448d340179112000a009c067000603ec07a801300c62a1c60c86b307ce30f461280d318620ff42f58017183e01a4610811b038a045421884df029104560698535186101a600180d318620ff40828c1b03a214d49328884802f03ec0318013150e1acc61e80f518320f9c61280d3186217ac0348051144a005a034c0030b9617340218115137d005e03180fb002603d460c83e7184a2a1c3598c3d01a630c42f5805100061b74372864d0b9617346108017008205bc0348c2b072a28d41bc8c2d03d648dc2a28c0f039609ec57181158baa308a034c017008216d403180fb002603d460c83e7184a2a1c3598c3d01a630c42f580030b9617348038c230baa01a40f58ae303fa2e62034cc210dba190c32685cb0b9a30b47b281c9146a2b8c06f876716022cfa00bc0fb00c6308400980f518320f9c6128a870d6630f40698c310bd6014407880030b96173403490071846175400b89bf043e3d9c61681c9029e2b8a00bc06301f6004c07a8c1907ce3094611821b00062a1c3598c3d183604640cf80d3186217ac1fe805b00ce00f40478115185a072400b8779106a1f1490884310b3e062208ac343067901a66108c1b033e0f9c61286b3187a1934615839500d20454616834315da0ce208ac5cd06f2072451a89eb0bd603841328c3080d30f9c61286b3187a01442e6821f185a0de40e488c9146a27ac7b385eb02a2078461840638026040c2e585d1007e42c4034897d152a02641f38cfd00c604b408a85b5067d04b62e885cb2162338485982a52551045608180690026000c2e885cb216233840c385d51b3225f41f38051007e02647b380f10dba1b94096835b050600fc36e86e50b9a173c17b8bdd24ba3cd40bb854880c7040c03485d10026172c8588ce112fa0f9c67e821b00a200fc04c8f67022a2a54031806501e21f4c3ec87ad045e44a4650422f807e0c1a0c3c1030ba2004c2e590b100d233844be83e719fa086c028803f01323d9c08a8a9500c6061c3e987d90f5a08bc6508307949e16d479f813118fd08be031806501e244a20c3c21b00ca08bc152916e808f018c033804680d3004c07a80690d6a3182069c4cf04c901a603492a5000610440288b5b139102de001841110c617ac1e1406980a200fc04c8f6700260f9c35985d10b9642c402d80f100d2034c7d680eb05c60e5c0c38265029e045400185cd1922324c64a8c9f1396086c1fe8249146a02dc3f042658b9a173c88e41878c0e004a069c0130d66034c35a8dae81a7174400985cb2162026403484b9099e03c40c381cb01a5061e1f380030dba190c32685cd196632c46488cc12422086c10f85eb10661d9c7b28cbd146a1f9c06683cb0491034e2e880130b9642c4359809900d212e426786dd07ce019407880030822190c0c3821f0ece034c06680e705c609941e18863242217ac86f42658b962b4c2c78ad8843f07ac17b80e6830f000c2e585cd1926272c40985d523662ffa069c09900a200fc7b3814f03dd02de001803d0b96173410d85d50eea061c5ff406983a2004c04c8051007e3d9c06085d10b9642c408a881300d20f9c031806701e2000c05b80eb0972133c0698cfb07fa14d4023c0470285034e08a80630282019c03287bb0f6a1ee43d987db0f8220c43e480d3034a087c66f8d490b6e15a410d821303160e6c116421fa476000a069c0032476330205dc3fd085902de2e880130b9642c404c8051007e3d9c1f3806505c602ec3dd80b70fce32cc93f8cb0817704540318140816f004c17b82e3013203041f385d10b9642c403287bb102a1f9c05d80b719b649fc67b40bb99e649fc66c40b787d20de41e7406980260f9c031806501e233946808ccb0436071403480eb05c602d63f2814080d304fc0318067000612e42678b051b12050c1fe80478f7220c421640138202040c4f38cd31a2a026400988131a39004e66989e700a215b401f80991ece000c20886e5027614a2001c013008e000c6698b1d0175000e03481630072011c00980030a36147c5268465008a192c31d80b5016e12cc8bf80d30f6a087c1328da7060e083c8ba8dab02f2104c39385671a0214b458d8885089a329c4e78d88860f087c00980030a36147c526848500d202dc61c8385199601140e88ca700a628940ea8c5a84cb087c00980030a36147c52680b70c76192c25986af1b55081612e826f04e209ac1028d0a816f004c58e80b70006146c10f82458b7a365210fc5b7016d02d603481630026000c28d851f0f961ea4069917f016a06d452784b7194d034e009800300d21ea489180b70a36147c526848503f643e40698b1d043e293c65085c1194d087e05b80130006146c66185c11995034e05b80130006146c2db8c38816f01a40b18039008e004c001851b0a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ae0eb81d51c3115661f68ec889cf0e947e3412986b60d5409492da896f3af47f9828309e6199c344847926c612b4086841100063dc47ca832a8967025407a81cb0f4e1ea457a87bf0f963acc0c4858d0bb512ae0b581a50b7e084224ac61d1ea903a626480ed01d213fc051868b2529124e25c8b9d26d6163456b43e98a6a3422109c3e90346084a243c70f20e904e601b813888eb07140a1420381ea080a218c7a310620344008842c885f0ff42238418885700dc07f878687f3113c01e810302d21e121e8d271102614aa1e7c4cf01d10f360fb8136878f049c0f38878878b14143808cec873703ec2154397872e30442be8a92872f15ec2c08a8286ff1c0439543799c8e06c46f14325805600bc0cd432387ee3b3218ec10b21fd0c6e0d98810860b3d3410c40e382c2050a055c29d01c602aa0fac80910161dfc454856b0c5a1d2a03fc3d10d160a6c182407d90aa3c6c792407b803202347dd82830e5901e600c81111e3e3eec39640458cc6246a021c1670a62078c2aa8d5b1109010600c80531e4500fe0d392c6803b00f4245844f20710066a158019008225ac384801d0da64fd401f401da7020e6400e83970dda195c021874d114621ac6a5835d0082258400c896b003a0e5c376895320561c644ad85531e6214144a640439a960c6a01fd3810732010401f8939063a2484147801d072e508c1bf404180821a1c9ad81f4808300642f7403f803a1cd400c831d00f601e4020803f0086011403e807f067e0e641d8916b126e2474475865f0516269c2bc832312fe0f347df85c70dda1d34452933726c22632191c04100860cfc00c916b11d600744d38579076224744b5831d126e0e64189d3470fd6229484241f5862607d445f431b8ada0c8a189c20903ee23f213bc653096108ae281856a84031c241ea8354803b007448340359d5a37641578e8a803b0efc00c89b9045625aa00cc03504ee25941e780190ede4e043a7832280330c4c335827712ae196c332873d06360c3c100828b054a1a0418e803f0032007402192e727020ecc151893907961d6c36a888f08e2352c32a896128561a141ae902b12b50c6e1e7827704020c4c145868106364e041d988cb12720f2c3ad87e91a964c34192894a863709dc01a896484ef0c4c10082770de24e041cc839b103109de1008313078a0a2c01a831b26f622cc45787eb100a0de4335827713864e041d9839911ca251c158d2d3134509de01a8201078a0c4c340831106364dec45987ed06f22c4c152831d12ba010401f8043008a087c3b783991d1638fc75a8dd91a46206415880f3012205940d88f03090e09dc059431b806a0c6c1bccd4b13b90c6e37b8d4b0cca19ac39e8201078a0c4c14582a50d020c7400c801d1386274432d85cd0d0a4e041d98399128e0a8c97986d486270c4c9c0421f8cca087a189c035062626d44b2803511d10c560d88ddc86270edc48488c30412245210fc76f0ea5080618e807b00f201f403f918f12420824496405d879610c201ac3f9063600d43a1805c806b0104021833f0732087c39b831d006a255c484892105161a042638475129d00d6a15835d0082010c19f8399043e0c7401a842f1172241449788c5078e0de47f688a51072160405786ed0cba4da47ee82090c6219fc18a83130402124c3998494885f50ac1ae804100860cfc1cc821f085e245c46d8819015e1b0c98c442f878a1a04a15835d0082010c19f83990e82087c32e86ed16823f7482283110df224648b4891087f3010402183f907620cfa1fcc04520b6087c32e831d079e0fe448f894312721a041e286ed208a1bc46a5894687f3011482d821f0cba0c741fc8957115624821fcc04520b6087c32e831d1fc210c449788c50c66060c49543cf87324e021e3c31d0082011437886f9126647dc4934379878e23c460289270b4224aa10fc21f063a010c02283cf0bce0de44a5892312ee24341e286ed0cae4e041cc83b1218e24f21bcc043008a0f3c2f384ab27020c741cc83b107f218bc315865712ae24bc4a188db078a1d6c4d6889d0afe352c9b886e906f10fe601f804526c20c741fc842f051e3f8a255c03f008a4d844874431851e207210fc31b063a0104021833f073250ac1ae821f1296248c4bb8311078a3f72217c8b5063a00fc022892112463f849b084ab0cfe24921fcc93f0b4a25021bcc03f008a0de44bd43cf8cce19a448643cd8086011433685e6845f199411743c380962dba1cdc35d28550e5e1cb831b13590e5e18d89570412236a1bcd361131616944d0421f807e01149b0821e864701ec020804500fe0c8a192c07b0082011403f8587064714ac8a28528863b01ec03c807d00fe007a18dc043008a0c1e33185e685df1b7c29441f583fe07dc46a41bd9b720684714405d87724e0200fc05d011a06f418381f501ca0f7400f942b068e07ca00fc0e507ba007c96183030ca62ce47c986b3221d07d60de830701ca0174046922f24620bbc0fa430780ba023410f805d011a4c544c689b90b1a269a10fc21f133a16644c142ef93c2066a117c76f0ea1087e2c785a5130d06f602e808d262a06f44d388f90b3a26720dec05d011a06f498a89010b2226e20dec5a90b1e23f202ed31500a2015c0de805d131e3c740fe89a907ba240c2c889bc80bb4c540de805500ba240c1ee8f7f1336) (ReplayFast.packedGroup 6 0x24de13d8281067924d62e08eb88407384c71f82031ce124ce7f686ed216d24c61878930925f09b4497493187ea402a300c6910c0124be0b2912f06d124b60b1820e9257174c02c489585562252494d35501d51b5602586d4924f034457a89cc924b174431d92b70679248e22c91e8923b49b40ab400592ce001405843f98f520fe20ecc11b03b1245e2b8857f14f1209633391468f631cfc39e891d02c616ec2de89171b26162428d84851ae62094662819f0232448c3d887a71b061ecc49088cb194614f4533858f14dd24862ca891f8b1629e2412c5bd122e16ec6c9873d0a361624327863d096224745e68741032e026c0e1819b024e328c3f981b31a9e0304489400b82c6448c1b987ad0016209420a491d8b7616f448b8d930a3a320248dc45f0a7a24660b98566922f16f42db8d96922b1ecc40649138e7e191431e873d0ee2244639186ba921f16445e5490d8c76192c25844e581fe1dec3c48af50f2a493c27280b29213242475082671d192426134826d1d111fe674b82611d49033e1078b19019d0ebe1389338828309a48fe87f70ff21ecc3ea83af0281241e0ad880d110f42641b14393872600ca0dec1bd036e221a0decfdf0379003e173800e920b06840cf8dbe83c7112425e81e29207240c4828df9091237aa482c48b091a3bb2481ceeb1be2123c77944bf9c2612fc75b463384d209b4745401d889e007201ac0351b9e18ca480ca3d11fb162c51f48f98b1e299a47ac41b006523c639b84b08cef173433b48eb8cbe24d2474c1232125239e3b592bc8fc301443f048e588aa2efa26dc6450c9e136a470c03923b5236e02b84611759235624392d688cf043c231925685eb05ac4e342cd84420bd402a84670bbe3d0c16687372449234609392da9197045c90f46978d2e135a464ce49033e39e2463c63b0ea123164ec8aaa91871d6445c88a991522c3245fca69117b168453848bb965e168459848b99172163c2ca8b0691732c3c2c58b0a916b04240464185830a27cc9d18aa6830b06146fd8a32830b05fc0c28a70912f223c44b8ae117da168c5fe48ab80aa09e404648a98b422c2244bc89726fe2b4244bc5a9271920462d085a514b91b1e36381b310210abe15788958baa20e20ccc7010331223e447859d0b2e16445f1488f911e2b5c2c58ace911f16542c78ac6911316f42dd8ef091072f042ce85990b2a2aea43ccbc510f1181e303858f0b3a2af2440d22f2462066a43ccaf917a22ff2434c2fb09921952431c9b106711b1e3638e4290bf4b147a18c4090a33d0c83d483990722bf2422c28f07960e0a41ccb110412283241ac6e70a4620ce2088002903b063c1c848198246065240ac6eb10be40d2408c1b71b7518661d4828d0c311f4613f828506791de62ca858f17c1053e12c814e8d1f0aac8a445d7821e0b1421bc09d24f90c360b0844b11750a761f68217138a184205ac5bf02d645ea007c26122361e84067800d001e02d214cc1cf028d03ce079932f0bad053e34790cf086e03941ee830d053a0a64019814f26551b5e13d833880b7117402d468d8306268a1c0c6d7070110e60c1857909cd05ee09e817a814716442c68439262a1de4346935b1f06028c54b8aad15460efc56185710d92060c4f640a38d1a4d6c2e687090b22162c05187d110022b323e8c5910b164c54346935b0b9a028c54c8f83154a2abc2b886c9030627ba3bcc439262a1c242c685910ef21a4c795878b1f062a7455a8a350ed62b9c2b886c9030627da3bccb51158110e621c858f282510e621c858f0b1a2e041048a648d930e7c993880b03ea22a436487488873163c2c584388c3b16ec75d40dd89f20372129c2530c3a244a2fdc73d1fad10e606680a31712082453740a38e1a1a3c3008f73087217ec12b81530dc61de4240904909c2028c34d41538bf63dcc13c825708721c3434786010fa215149d7815302e61ce43f084e0881f11ec20748098e6a103a3fac037007600f401c8e371b6a12a471a47ed8c3e1ada37ec6fd0e5d1f9604d81928cdf0e7c1e08f61115e20143be87490d9633d21f5c66f052a0ec4861823f1e224bea0ecc1d902be184484c83ea882710d406a8bfa8033006420945b5803216d23f0c019181d083600c820c8fa700644d947d18032426a3e2c01920e11f0600c90128f5f00647dd47ab80323c7a3d2c01918c51e8e00c91428f330064827478d803242523bcc01920211dd600c90148e9700647b4437180320dc239cc0191ef51cde00c8f6a8e6b00647c3473380323d9a395c0191e6d1c9600c8f3480670064019408d8032023238cc741032d1b560b08c968da7006433491428d871ffc2154695855a3d4a335c79906d118ce6f182ab1d2118c63768f328c5b1cfc9c346158d2a1a3412d461182be0502196c03b0659010e22a8042830f0f9c0c341fb81f607ea263c04f168d0f2639a84c685db0f24176460f8076509a305c739280516e634485b88407067c101421d88d6087206ac57301a9181e3ac8b9c8bdf097c87245e788f250a21e7c10b079d02ee22380ba815712040554009855e00222eec25f24fd175e07993e28b8b099c90245b988f2388a2d7c3f71d5d15f60b0926a8af700f49114575a42e16f458c85da803b122c955879501660014008801c88630b2c95441e383c6056c08b8535086246ea021c5b90085)) (q (ReplayFast.packedGroup 6 0x3fbc5984b758af216845344b7387ba22ea5b7c57915052d569c58b4d274e2e524fcc77113f22d525afcb5f0af228ca595cb2b14812d5677088bf120a06940dc813b1cee4c746f149f9a7162e124fbc54316d927d64fa89f90c0a27da5a3c10b278d2c4e34f8b12968719a47be4b3f8c7e191c35e40c7a41a031c95c809f09b92ce62c48b2f241a3fda599c1a118752cbe2c4851b26c12cae5c58579172902f605e8434964f2edc0578b1696431a145904a99a7b62a62590cb0927f92c7e014903f01d52c76001848f091230ca58dc15507ba0d4a074c10b01d12c4e354865492f7253416d8297101116be2d7897b267d2c466088933180d2c3e23684690d7507260e481cf038a39e20e4ce590392399a585c10101f6375a584c46d08d21afa583c00308a6111c6c54b058c0a2132580c6430c761ae43948e1c95ff014402b84d895fb3b3c1f68ee895f3178442f4af787722bae193832901192b9e33c8bf6861307cc1c481ec81b71a2c06d830895c73fcc3918ad98cce4de206ec0dd0c7e3fc256bc05303d92b4e1368fb680f7014403d4acf8c9e41da566c5b718192b1e9738a02920f3a9472f89071c7d264631e864f09610c564c883f7062927164e28e3e958b16f41084945839607444a24475823611d24fec60713f92b0e3d988ca8b4f2b0c53085a714e12b0e2c8859b14bd181e3038ac1950616a453846078b22167453c449389264dac3038ac48bb703d42ed4575820615d2499c6571265074e07d81d281bb1a2406e429982ba0a6223ac15d08e9084e0e4821284bf097c8644abd873e4fe20cec1e503390d5e384835695771a249ab461584e6185255ac16127a501e62348078955b1a2c9f9413981f604e2555ceb103be39c2500ca01191127f64f889fd0b1e27ca552c1d103aa381a4dfc1a5034230e2487d36b0c0e243a04ec09d137d2a8e0f992eb024e00ca550d20d058e132a54ecb9716fe16945c549b9809e012470d4323864626e47584a9989b214dc54bc64b0c86137254ac741041a1b9a545c00102912a1e5438a7d8b1a16645c74a6594fa2a2c532858f14bd2a2e2c6859914f12a1e5be8b8094fb2a0c53085a514e10d9e08083f704da0d9a52ac5c1164d26fe4df8f28949b1de46004a3788f24a1a51ac653044e1ce2512c8c311722c5a00ec0fb0039288e16a8f2f01060902408ca231022297c2d58a66944729bc53c859f14c920ee86d9197247e483423c883a9427173c2e6864b0c864fba507cbb7175228362d08ba6940306d40cf8ccc93db15fc2b98b32924328fc2d08a3c917f22fc47cca83124229ba45fc8bf124223e24c2c9ed140226140d18e30940306cc4f6c9ed130a39124f6c985033e39d24f5c58102a218f432784ac93cf279c0d181bb1999279e6ab81a51975278e6aa81a31995226e0d881b51bdd08960148225113527860e581d11cb1273e0e589ce93bb39ec6fc81a11d0d258604d896093b707540e88e0a93930ee416a833c920b06d44e447d781f602ca07fcd7f26c903f607e80ff1d7117ae48285eb1c6508ce3eb823281df07a407749d7836e06cc6df49d183a237fa4e7c1d11cb527361d083a526222bfa4e4c1bb1c8d271e72f87f31c7d27160d88dd8936b26d472981a51c65270e9888a01075228da4e0c19f036639da4dfc675058e195207bc0f71d8126e61f68ea492f318d428f84ae9117222c4bc81a5037236ca4dac19f036a3a1a0d3c1a70352378a2f5c1b11b9503de74a85eb1d6d003e07b800e85ef0bdc78a49319262402c1f98ea4936701dc0398566935b03544bc49ab86661cb24d4c63b134f1d444d0c1dd1b55267616792f69337266c70781cd1cb52236446887e931f505c760498d931a263a4cdc1c7038a382a03dc10900f526461fb8e40931f3a040cf8e4e931b06d40d28e2e93170dcc71f49899eca0ee24c3ce3f033e39c20eec0d503b926160da81bb034a38a24c1cf83032d25fe4bf8db7036e38ea4c0c1d503a23822007c15f001d25fe0d881b31ba5031604d80c484ef190413b4973844a428a4b8c97112e637840d08e7492e3068c0dd897091eb3e0c1dc43a7873a0eac1d38af683f707ec94d45818c76192c25644b58c76192c25a44358e6e23d44044393a2da20741c9441387120ee20eec43503ba29c206ac0d5082616042bc8ba892fb05cc98a8f9e92f70fbc7654615844218524bcc88b1c6206846de41f983f2082470841f9954207e45a649778116447a153c2a71836067c6104973837206946e34971836e37224b6c0bd017e4a1a47fc1f7041223fa16fc63b0c9a0b7a4b5d26707124e724b4c2c105a619524a1c9431d8e0fd475149658c76193416e49618246066a0abd35b02ad257631f90628c7318e49c9495b92b606dc0d981bb1b79256e98381b5037236e24abc3db03e5254e22f8440929f026c90e4915922a1e9a1abc3d506ad253631f933490132024019494b8e46496a4a4cf4d22450dce0b1837286cf05a41b34939820224e216bc00305ae309c6868d21055e33524a3c095124d24a698a870912521e2c8cb4929820e026449490da928b07546fe447f89b211fc21f494387ee0fcc755494189122eba49fd24f1d66370a491c271124524f66948d250dcd22d602888b48f87086c50941db83b61f0a49cc0fb02063752485c70312150c160288107011904de0b18305026d) (ReplayFast.packedGroup 6 0x25e407f412b970a27dc5d183bd0f2627dc5d186e90255252e38d89dc92173a040d08dee8c7f18fc9b38b22916b1a2c19092dc8df3391c0cf8e768d3b1be437b8be68c8f222c3a781bc89cf4df45ca83a5169908366f181b91dc101567cc805482570a3c2734055917e04ac02a85650ac61dbc10f822f0cca3dbc4ce850f0a3a191c15388790d12083438f86b7022224dc34e808c841b1cf403d820c8d3b22d456b4647825608bc28e850f0ede158c2b2805510f2191c36e80cd1c4201e450946478d1219943b786470e3e1adc088893722ba2202323c6650ede1cf48ab90770d3a242a288c73d0b0e143c064923f02b20832193d3e1021a19c4875412b825601542b2856310f20c9c28889dd021a191c89f8aeb1d7a4bda323cb69239d14462c4864716710c9e34485630aca1c6c35a8a1315fe2bac59c92e1261225c44d68af70e820542095c12b00aa15942b1887912962cbc9b181dd170a1e4c1d58a0f1dc20c9ca058a24864f0c9c194851115d5252e954810d21d6191e5b48aea8257015435a871b0aca158c43c8aff15d60cbc954812b16724d8c3234845877208dc19e4315862a2712369d3731e16211202ac56500aa1b4c39e876f045e19942878b8510f22c0434480dd0d7244fc028820c8da722fc369855700aa2e1443c8b010d1203745718589143a2772369c8bf00aa1c6c3938b8510f22b8c2c481dd22ea1b4c0a889139a3e0fdc69e46d383ba162434489ad247e031c23f866909f2280497e420d83e20d3c0f64055917e158c2b280550ede087c117850f041a189c43c80dd227e1446440838925d50836332876f0e7a1ae43218b8080ab0154489832f0a22083436986468a23244c02a851092270154334891312d61ca479e894b05b925ae4988b849297026c2ab8f3d2742190c5c0838f2439244e02a86691fca244c28f8123066e0ec4016832503364fb4010809b12f5244e02a8913022a1b4c334855703ba252c38f8729170a21e42d7868912d5252e9d68f3d168621e2489c5890da73fcc43c40558aca252c38d8055065e04ac369851d16ea191e0ee92df0c8e3782369c20d12b6483496f8ff710f1083659c88788257104c1dc92eb0e820834880815115f1015638d872700aa04ac3698741067605440668e2104191b4e19289130246066c010809b0da5244e4ad81150136253c0cd852924ce49c4489412b8e4e029e28e833a80ab19a41d8805502460cdc0cd80a701360b6a02ac56512961c9c2b1832513fe0154095842516eb2b6443c412b822a00b43348529067a1b8c90e812b058600842f3c7c510f1015638d87270aca143c5eb858918821cec2f3823b00aa13f448945e79702310449d890d047613f2288c41307722dd428785130a2203fc5ee92ef251a38f42f3887897bb07745fc8b8496eb0e24975820d22b924164828b751dc12f5e16a8c4097ab39dc4e081a51c8e14747704bbf967e252c5df4acf83ba3afa323ca0f015e28920f0c64303c2138231fcb4d172e0f2c59245fd8c7e191c35b45f989b2117c50983250bfa4fb42fc84dd0c7e2b3a5b6cb3d172e0ef45b647398e7220225e8cbfd03062db25e7d03111561cb25e6c1c721c12f2e131826d1d292436001841112192f163cc8f6492cb25943734bc38dca20d25e0c2eb067d1a5636e87308c4709b434a46218c4618840464b1584463fea23fc47f162a4ad25dfc63f0c8e1aea23fc68909ba4ad430d847e977b41047a091f09773186c2e44bb389e61a24925918897031c0c37347218e421b9a4a3c119250a481a447c1c7128d08d64478b890b262e02113c235044d2eae56f857915a12e8e45d8b3c962b118426c45ad91062fb457085ad17a52bce58c8eb287430e841d683a515e50e8658a83a116d52e7632b935c96df2dbc6084b99846e0ce25c8c6f517d90e5e1cb8bb6971f043c5c792b892d325a49064b8fa09a442a5bec5bb1be52dee0db81bb1bf12dd648281b31ca52dce08790ea924f03d4493492382da248a5afcf9d22dd0b9603182e4949b16dc5264b558b2a49d25a9c36f20f61c0c9cd47738e064f32172c77305c92bc65e78c08940716dc5b946198cbe18624e6c34116cd270e4e683a7874e270a4e6ca03139a2bc41d68b52940728b450183a3149129362dd85bd1ddd28161d48a0489fb13f427d808c911f16642ca8b7a8ef30a4c019448187e63a7a172c2e516aa29343bc8481111e21e45078689144a21e40639321117d22e63b88ee0911f0a545ba44818ef21204197c32f172a2bec1d68a40890321e417282950e822d0c2408295072a3e4496081950e96048c292477996aa2d7c52682e50ef221e44478741117e0eb445c90c3052a19a40c792fb046e1f124a3c0f5128d2dd61c7889696ab0774526c2e5149a4b8443c4a4d8e820a54337d29710f10b9633782e50ef31de45f9858b14990b9633782e516be2d542a1811296e716ec77a4b5585ca2d541cf8b5e96ab0b945aa8b5f8b763b725aac3a514960e94573c58f147d27e630d934085cb15fc2b88a790ae21654172466f8f2627dc5aa8b5f1aae27e45c28ee10cde2ff454181831cea1b2459e868b26821c0c35290768cdf2dcc5ed86f9268219bc30d8ae696e70f0476888bf0b52060c2d086c916e62b225afc79316de2dd45af4b6f96de2ff25bac9f916aa2dd40ee889710f23fdc8a880e517ea))) (q (q (ReplayFast.packedGroup 6 0x1a2c1ee814b136e0f044548133062a15dc5064315851a2fdc7ba88af100a06941c141339aca04cc9a28de484ab18fc45d8681051e26dc3ad915311521fa49a38ba883fb027c332812b05121cf412a868b07ba036c4db83c1115204cc193874f062a07f2193d3891bcd04ce09980af0b422ea218acd450b424d140998dde84ab0aec39e863f11762e14340828f26f6454c3ad88b31162267c5d487e9268e22a40ac83b704aa2fd443b865908e211cc40a8bc70c0a2d0c5fb829705261cd433b4255a0b6148483941fd97162ea458683c1015e35149a28dde81bf0f7496693b51f6607f412a80df01ca1cd4203852281b7199434583dd06423ecc9db80db01ca1d3c96e939f1c29052e3868efb221e18040a78461107a10ea095c09f005a1dbc4d240c18cce3fdc9e28aba81571b745e1409f93ee1e4c04f83bb01820f7459e828f01560e94095889d1e362f441c1412b9fda301c8a88397210a2eda04fc0c10256302c5f683a502960a2404f868b064e301c3318315114a21c43b8832b01ca3ecc1dc9375164e4e246f1432b8cc62f4c44986031fa63c642109298864f1bec32b8fed0c0a2294451881510e250945e980e51f660ee204fc0c102960a243748b3d051e18fc04f431585122dbc846414b818226f40168b97228226949a0814b0c06187c358913f17a22ff45b78c070d92213459e822901b60ee483d4307a2a2301a095c0c1074a00b44fc828905762f445b783870255030618a80c107ba1a741dd830717450c56060802d07760f741938feb0c362732060c31506560a2415d83a10c5e18ac32f865d0cae2e148a980c087430e9414482bb070e1ba41d08679281e2e121d0cbe70b422fda1c3c6e926a2096496c93b511221df47f687470cbe20e2195c315005a450496289a52682014c0a5861f227e1ac406d83b910a10c1e1d2805d218a23ac147865d0cae1b2c1834315874a0cac34e838705121ba418a8b370cf20e8431f90448743197c32e865715de2ca47888b34862b1ba41d2805d11d60f2c18a4387874a00b48a092c5134a4d041b780530296187c89f8bb90d4a1ac44b9822120f60ee416d80bf12f622ea195c02d13f20c9c1e588ba864f0a2437483a5117601744758315851e197432b8307887203065868ba91e222fd2055c2890dd2027e21c8bfc80ab1dac3b2402d96a200b453488bd150500b602a830b005a027c05586650ea614443ab40ab813e00b402a8326813f01540168307062a027c43c830b136625dc1db832b0156139c28f8177066e04ec3e9903f0e71027e332873d133a030416785871ede027c35a8b5f106612b218ac315061625dc16783b925c60caa183c02d00aa0c1c3a084b70cca0ed41d088790d122c3c2b3817302ee0a9c32386bd03de0e1c26581ec8743199418589b3074112de1838055170a1dc41e988b8860f00b402a83070cca12dc43c8689161e159c0bb84e78c8e17aa25bc3070cca1cf418589b3096e0e860648f29209a161c0148027074204542f344b7860e1cf41858159058e19bc50e868910f10c1e4bb83150ee22c242b38177060e26d41a9c4a50b110c9e3b88bd512f2139a18ac7710bd614744ee43078ee20ee42f589b525ba0b5428d830716410aee3788b90805b01541858977062a00b415d838f064b0a6c9d442bb805a06440c7805513660c544bb8325064e19943ab851b0a3a25fc43c86891ebe2c3c2b3817302f20aec1c682dd170a28941888ba2857745b401982bb0e710c9e3b88b85161240b4498432580aa0c2c7c8928c805b0c541a986650ea621e419386b50d6200b40f48324805b0d4c02a8665062a1d5c28d8753064e1ac4185867121d6147401689770d8e18fc19092b7067d0c9e02a83530cca0c543ab851d10f21a24587856702f20cea18ac4b707660c52192c32509b217e438693ec862b0c9c25b8055062a0c2c4bb83dd076e0caa193c4b7062a1e0c33287510d421ad41938879064a00b4332873d00aa18dc509863f273a048c7fe4783864a00b425b8055062a14743a788790d121e0c31bc0e515464e5448d86368f070c9c56b4315896e199402a839902fa26b41dd81e9062a21e43448ff7161e159c0bc817713ee283c886833d144a08a41468f090f06268a18ac055061612dc28e85870e9e43ac584856702f20c545c249ad896e199439e8055061626b457b83a1022a21e4344936308f2027257bc4b70cca01544d6830b21d621e43448b0f0ace05cc0bb8ffd272a18fa4d6c4b70cca0154185851d0b0e1d3c8758b090ace05cc4d6939515af18fc72549ada78e3e6c9b7463f8c7e2db225bc05506a61dc41c48b8511724f8443c8b2f096e03fc0ee833315f922e6584902d064514a624b8b1286a7015418583530ee2139c294928d0772378c0dc88b88a531dc43348529120a18d428f8177135a496c4b5c5fd095914a6334877112ee26b44b58f11129e4f841d0852909422af659086bc935b1dc40be830b21d603fc31a851f1206416c5db8b7716ae2ed455e8bae874318d428f8177177e12b21a9c055061614741a989ad07424a341dc8378935b0d4c02a851d0ada05f41448589135a139c6ae8d5f06f21274966812a935b01542c483530a3625dc82d89ad26c221e24d6d3e1254a2c8496e435380aa1dc215dc2bb06a525ee5ce805c8a2314743a78511037925e6861832e92d7) (ReplayFast.packedGroup 6 0x147434646818c76190c33786470cf21aec00184110dba267428e89ea8cf3191c2ae80030822192c31d868123a245fc2588a190cf11a0632385cb0ba21a0404d86970cf11a063238a130d021b743218f3f0cf221e43938f850ed2272234bc7270676288c19e468d8b022a12340c6470aba1a043b688968d03191c321901f0ce719cc0664679974a19be3238003082218ec391866f0a3a1d442c089a08ce7284c441466f8c8e1c8c39486430c760cf432ecaed0d79196e16a89b08c6f172c2e886368c8f005c323865b020a0dbc34a82870006104436e864b0dca18ec8df84b1152e4aec2a2802d25ae2a7c5648ba703a24e9232dc647002e17243cb865b0e9e16244868333050d196e00b86dd06661cba323c0170dba190c32586e50dc2191c0828b5b149e01dc02b8a7f153e138405589930a0646fa323c0170dba191c39786950d5e1b7437291bf01c3196401685450a924aec2da80e1152d196636e86e50cb216d496b80990a8a2a5c95d4659a37e1b74321864b0dca17342e7854924ba135c54f90db128a2b22323c647002e0cd483d46478666005a31fc27f067118de0ac874f10c518c606b8d0a8c5f30d40db8d508c570b2c7d5460b8a2e42e2300c19721d23c322fcc5f125ce20e22fac0030822192c31d85eb896216222f3d121002d16ae321863b0b561ae223bc07700ea11da0d8cc8d033e06c466893e1187d17264df8ccb037230822e3c15d02d232622d5c71d0d7916865708aa707822aca0bfc18102fe2d2a2cfcd1b04da34e22c1c1a11ba10aee2c48675057515ce24b85888a6f2f2c3fc4511987e0684668420d96f60832014c0290042009c14b87c483f307e40c18ab0895b1be44e084ac8a07129480c41f5817a16220d7c1af03e913d633a84f5261e14849af443d9e7610f21c9d3610a424d8a0dfcbab0ae615fc56a41918726064401941af834606dc6e541ab820649ea0d4c1ab035206bc0df8e32835739dc72381ab1dc1139e952837993ae0de225bc1b11ca112b60d18e328353394c74381a91dc106d671f81b51d7d11ce3208d9c88e31a245f486bc886f06846f94429807a00ec74944218bee1722201c505106a148c9d9854687b7043c21b43b78916152a1dac5bb1db10e2e3a0838a875b12bc39b896c8743012c55a4397834237921c3c53b0a6d0e0e02587c90f9a1ecc545878887030e040da81a51c590e06726819f1cfd0cae0aa8198864f0554a164315950e2a72112c22104490c3e0ac830e8627170c472426584ca2432187c2950ce618e44ae8654860f245493042bb8a4212c215bc209005908ae4a9822a8567198c3f642b18afe15cc600428d851a06e40d28dc2851b39bc0d08dd684d7376c0dc81a51b89031e344920d1fee031a12ac031087d08ae41e844283eb378c0d08e76829f1c34300814e815b1b441e081f511323d5c05641fd9eb642320e0c6f126e5052e1ce932c82673cec220412b8e0626940a8908081bf0f6c77b402d96a200b2056c381263d00b601688be813f0f2c369402d813e02b41d98671005902b601680df17da027c608812b162e0eb45fe813325c62cf41458b970622052c14487710dd2167c5dd8bd3015a3af49b086030822108c588414b96de30441d6814b0c620c1a0a5cbfd18220eb432f80cd137a1d04452886d0fd60adc834859f015a08a45e99361008a4a5c9b18411180e0a8414f86ed264a1cd42908603067a1ab475e413381be027c016812b019a26f40c781910e8221e494b8ff7053e4834019841b26c104ae06f8c11005a03345f6809f21860fac0be8c0717fa2dbc5cb86570dda0eac3a6889d10aa08ac2cf847117a61a247b1402d81be2fb404f8bb7005a2e5c0958b1707660f5c59e93470fd22ff442a85031f2e4bfa095c09f25f200b606f8bb717da027c6088397005a2c5c1d68b9717fa140c09592e306262cf2095cc11162e0eb41cb8bb702fa4bfc3bf88a7210900b606f89bd013e00b42c483b105c9037e04f80df0d82037c016812b013e21e49ba8ff7170a052c82881e92185037e016812b013e04cc1d983d7136e4be44618a0f1746037c9a34133805a027c0ee8589026604ac19781fd25c64b7c0be879310f22de44618a0f1ebe039485080af061e22944538df31b6237e43f587c700921ad435882b30382226c6fb803b04d617d20fec9b702971e4c4618add174504ce1d882e5132616844cf412b8de21a744fc828881bf4e0c9bd40db9dbe14c4732409f93ee027c016812b17da2f445fe8503172e036c338858701be2c5c7878c070b8e196c099814b10f2209478285b882670a345cb839d0c7e2cf43468311100e1fac30582b728422f4a06fc3b70ce1036e1ce8bfd019a1cf45db92ff10ae216c3f5880b26464c9c58b8b3d01b6037a095c12b073a26da095c12b05120aec04f81330b0e19c40168f0f076e3dbc0fe84850cca1d0c39e83dd029609541e089b684ab0aec0fe825505622894346880b0b4222dc9a542b197b62c345fa8bf70b060a3432d86eb0cf2181442e887d0eb621bc4118867080610a420a932484ab1a2c6b28255030639e483b939d0246445a12acbdb161a2fd45fb828d0cb6181443e8ee70b5621bc23886af178e109c34b41fd8c7e2e1445d8681051e4dcc3ad9153115e1fa45868bf5100a0ac2099c09f0cca04ac14482bb0e7a00b40fe910d04aa)) (q (ReplayFast.packedGroup 6 0x218441f8c50814f04342e585d12162173435886e50dba152400184110c9a173c10a846f0886216454b835b068a48fa03dc0190b9617345228a4914862c1452340278c9a172c31d82db06c220e200ecd1d1a020b9c62d401986de24ec013836f003200742b1833b067205dc4ea406985be000c2e58d5d1b5e30fc1578cea804f02ac001841100f6160425a810f003a0064053833b02ee11a431d875723be0ce401381e11276023412e813b00d2157407c864d072a17342e793ed0ba202f40fa8b070e22004c4e180d683c3477c00184110b0212d4087846904fe233c04640a7803a190c31d87270e521ae203dc019003a01ec05340d7800600f47db8d2a80f70064326863b0156035c25282dd003a1c9c394807a81af0074321863b122204b2055c019003a009c055872723be15743b68921019902ae4d480ab0a3a0072055c0ab019f18ec32186b8816f0aa41568c228157006400e8729067501ee2a182068033000c20886dd00f6006405b80ab0b021acc35a89aa815701ec117801d00f600640558027200e267439186b503ba000c2e58d9519ca369c61c85d50916294a055c07b1351006600e855d004e00643b688be811f000c20885cb009e343c46e4019819e0074047846900f617342e7855d27da009c001803d08221b742e5863b0ea2035c396817900320cc48e181dd090a02ac0098d8d2446082c2f88a4281af00742ae8729016e078424285cd0b9e4fb419b80d71b1a000c01e8013244605a46a041e180f618ec3a881dd019f01ec2e685cf003a15749f68711000600f46c48d1d0026013c22380cf0e4e45d45698d3a819f01ec6d5408f8c76190c04786ba816f01ec08a408f80f6000c2088581003a18ec39189a680f7007428e86dd011e01ec05b86b30d6a1cb205bc0b7003a1db42ae8027117d02de04780b680f7023c1bd863b0c861aec00e808f08da1c8c10e80cf03c24f8436e856500f6083a10ec6430c761972067c027011e007439181e10b9a173c2ae93ed019e000c6cd8ceb191a33446a0826907f24b1a107c0031b36318461f844f091620fa0f0c08f003a1c8c05bce1d004e1c4436e86e5127a32344978d40811f007401386dd0b9617342e7872702f21ca419881e1011e11a400c855d08024fb458380b7254a1ca41988727040f193431d82db000610442e585f8816f01e402988e311be004c4e580b70786322a0f0c01d0e4e1ca4047855d08d217342e793ed160e081c1988179003210040138013191a334408c93c881571ca41988727004e000c20885cb0be229ea047c01d0e521c9c5d2401d8dc20dbc34a81e10c7e08740558017003a0dbc36e872f0ede023a0f0c6e101560dbc14386dd06de1cbc3a78017003a023e01380030822192c31d86310bd5007600e808f06de1a5431f821c811f0dbc34a86dd0e5e1ac404740cf83ea0f9c63c408f8c9a00741b786950b9618ec2e8808f05ba218a047c01d06de1a542e585d110c6023c1b7801d23be004c00b8c170d2a009c326863b05b209fc0f0842f16b204ec03485c7111e071c04a80cf0972083c17192bb0f924b9457a8cfb19f233f2217c26304c2342a0f0c01306de305c34a802703c2000c01e8b59244e191c2da816f013202e439285c703ea4e62047c01d06de477c0138a40803b0dbc14386dd06de1cbc34a86b106de005c19b8c17004e1c44001801301ae196409d808f23c200746708d331986345434783f70cd5023e01388d711b210bc04787328cb346fc1b780170d2a0cdc06b8013182e009c46b81e1000600f493781c30cb1191e65085c3194918c65ad91bf11b1172600185cb1856336444a8d588b8f315c2e18c588a87000c208863b0ba209f495b442f83c2009c3888003007a1e147e489671b22495461a436999d6183c68340d78c62035c1338cd683eb013c0248c5483c3000c22784511b2104b6321863b0d79009e323800308221b74321864b0dca1b8431d85cd0ba2173c3378469004e078409687970246041428e855d03ea1c9c39186b50672259495b8075010600cc45091f283eb191c01381e1025a147410641e18c8e009c0bb866f0c86192c2ae851d025a172409d810503ea055c0f0887883eb000c2e685cf0c8e15749f680270cde14740968369088e0cdc199803d002646842e381f50e461ad42a1820509c21e14410842e8a8730f40dc8da689c3000c2088fbd0baa06e461141f5804e191c09683330b8e17342e7855d27da468400980030cde14741b48447066e1c4436e89ab0d6638740fa890901ae06e46144369986206e46c441f5800600f43c387ff06d2342c15c8f52825b009c323855d0b9a173c9f68f990c86192c43c84e1027601a2013c66f004e47440968f3e804f04542e685cf0c8e15749f683990c86192c01382a702fa07d43a7901f019a225c01683b30b2a163c43c854317be4f0c37b809f165907d601382a70c8e157436e864303ea4554597887883eb41749f28896804f17342e786470aba4fb433785d110260934010802702b207d2337c6470aba19e432380030822192c31d8681096219bc28e875703ba35540db8c388cdf191c33c868100061044325863b096219bc36e89ab0a3a19cc01682450ede0352339c6470cf21a0428e85c90c8641749f286728d0319e43238003082218ec34686810a3a16043ab81dd13c51a3600184110246) (q (ReplayFast.packedGroup 6 0x4ae203dc00500c6003c35788c703b9018e00b800f000a000c03187a51b3212242e08a5080c701ec13f825d0b9600642e6846d24420014280808f00c6170409a40638c9a18ec16d8b1d0026000c01e897514a22c0c0dc82b9186605a4227856100c5023e1b980c9004f05640ee400f802e001400c8003007a1044009811502ee003c6d38453004e12142c084b508d218d40878b5b0a5a0234665825d011e329c025815d204611d2047c52d000a000c4ef85b51b12026441684c518b5009e0028017022a05dc0078da7011e11a405580a7004d02ae00286b51b55009e0028c390006005c08a8177001e369c2298013007a347401383351a7645d40b480ab04e634040268623066e3552055c005022a172c31d85d10b9e090409d83370f45029e0098005000610440878b73203248fc95c808d199612e462d82a504ba08ec0e38eb31f7a08cc6724027800a000c2088fbd004d023e0028017022a00140bb800f048a00146ca8da70006190c31d82e70d7600742458c390d1a26745a2401d80320a242e585cd175e18145d8400f800a004c00c8003007a10442e585cd0a020dcc236807b1a3a4884455825d04fe34ec8ba8d0102d201340078f53204e023c1b082e3003a20948e3400f800a000c223844f1b12365406989df154a316c0078ca6811f0014680804d1a3a000c01e8f53204e0a941b09091003901ee00c84f680d3176400c8a5680c712242774057822e07348bb401780c600160028009803211dc02b80530dba1b942e585cd14fe26cc54f8999132626544cb86051f990016034800900f60ab4004807b02b20bac0348339011e46fc004807b02b20bac0348017000a1b7432685d10b9e0a1c09d80331002029c78680ab03ae1684193802c8157000c2e58d69185a336c1578d44814f0a0436e86e50686429c2a48a9710f101ee03d80090d6a01ec0348017011e00240028019237e0a2405380ab065e0ad46ac40ab80f60024034808f000a029c32585cb0ba202ac85882ba815701a419c40a7a37e0064001841115d21b7432182810ee21d9c1ef8343014e0cbc98290a7021a02aa053c335014e0b7a03dc069002e023c00280190c761d4c5d2835303c201ea034c009000a0ccc00b808f00d21ad400c807ba33604b41444069803200141998017011e190c8df828923361d3c3b888f5003200240028333002e023c8df828923361d3c32582cf0575005e047800900321b74321864b0dca1ac4359867b0ebe118403d400980d200240ac80050dba172c04780b7049a033c3a78801019a005c19a8f4323be038406b8ae681c3477c5208955041d033e03480ce816f01a45b8408f8a3a0012034c0050a3a0014004863b00d21d4c35786dd10020dcc321864b0dca18dc46d807b8a8a135c43c40698012006432185cb0c761d3c35e89e50e8a16ac03486dd02b217444d88ac707661e74288406982b2190c31d824d04161d3c35e40178c9a18ec16e85cb05ae172405b83f510722bec0018fcd0b761e02004c0170c9a18ec03482dd0012033c002856d0032172c3b8851d011e08a419a8f4323be01ec06bc797020a4724107408f8c9a18ec16e85cb05ae172497489c280d300640028009019e1dc419b8643002e18ec32682db11e9002600b80090c7601a400c8643040d01a600b8009000a0cdc00c80170026190c31d85ab0d7a279428e8c1700064b9c6d1845106d1005e002851d06a6190c31d86bb237e00145ad86dd0dca0382004c6af0be9001600280d70552001404780d700121ad42fa400980122e9400b821515da01a206bc005200e0cf400280d7011e0024321863b01f21d3c10e86b681f3002400c86dd0c861b9407c83b908262a543b38771036227f206bc005200e0cf4002821d01ad04b62dd8da281af05642fa808f800a172c2e890b1067e001408685cb0ba242c400c86dd0c8618ec167824d00121adc3a7877107720cf41ec9304801300642808016800b000c01e864d0b9618ec1ad808f025a0b748e8801301ae0b5c2e480b707ea20e40048453040a17546118c69063e058c3f780052345002605b8ce9191630f4133800902c643b4470412d811e0d6c321863b025a035c0ac81f4825b023c1ad86430c9a18ec16c824d0d75023e1ad808f066208a4096874f0c76190c35d83530ada006436e85cb0b9a1dc49c282650772104c7c282a70b1201ec56c917d0b4e27d2132c08f04760992173c01921a50996096874f00321dc41ad808f066218ec32186bb0dba17342e88589002e25f427e408f825a1d3c31d864306b61aec1a9864d05b6172c00c86dd0b9a1dc41dc93851f0a0f641c48bf1054e16242428ad904ca2c1c04782e70b4e44ac4fa8c8a86b700642e585cd06b609fc314846d002d0d6e19f812d0e9e1abc1ad85f486e70064286435b86b6172c2e8865a86b70cf400184110b9a179a096c0cf025a00643e88f8e868b301492d42ad8c760ab2173cc211836004c1b942ad8d6a1d4a10ac11104290aa60ac8bc0850f19c497b421d8222005c10ac4690f5d03e600184110c9a262449b80f91249083e8ef8013000600f420887970c5e04144dd892323b23562105c63b0ea6056400c85cb0b9a18dc91080850b0e0322103c6bd0b5618fc7c741f586a61aea0f0c33500d103e614086dd0dca1b841a190a70ee9035e2a1833a8157000c2088d4d1856) (ReplayFast.packedGroup 6 0x19c0da81d51a5200b429682791c7e2e7c72f83478a7214fc0c842799a520cd48b4851f224217944c78a7a82c3019c0da8ebf03aa34a475d85bf04f2397c1a38531005a058471f83330eaa100c7f981dc868f3afc75d85bf036a0c0e0ea89f284f33afc75d85bf00ce06d40ea8d2904f214b41398eb7089627cc75f8ebb0b7e06d40ea81e51c2603d417a42e9820603d475c87e11c250a0e1a18347247a3ac474a8e1306060ba411c4279805a2342033c27f04f224c482e827f1d4a05a40da8ebf03aa07a40f38e131cbe03d403387c90ec61ecc3668147097214b44084279836a09e475f427f836a3afc19182798b6e29020dcc23f155906d675f81bb1d5a069473881b91bb206d41998ea504f2384c07a816903aa34a419b863304fe397c21e83230b6e1fc213fc1b51d7e069473881bb1d5a0ccc75283370c663a2c0dc8dd904f2384c07a827f0712258213fcea502d207541918eb106c6005c3fd82a50f9a4bbc49a821684f334a41198ae5241a07940f48e8b054a397c00b8eb083ab07540e88e5e83ab070c69481d50396075c7098e711d620c7c09383430142064c1c4833a849b34a418f82331389003e7e787ad001d08c6694816b02d205740b18ebb1d4a397c71f92d7069214e40c8422d8466384a10ccd29021e128416e420ba32e132415a90908053204c12685030cd200a2033c5b70bb50026242828300123ad4247821880130a0c242822d00ce082c28f80091d7508b60dc8219a47e3762004c5bf05060a14752816904fe3a2c01d82791d2a013412e923f1bb206e407d8009046224ac75b420b890a0a0c1428ea502d209fc745803b04f23a5410d804d04ba15b40da8e3f00ce4b2494487a9054a1f2c8488dd901f61e142db82110432070c105406784f20a0c74a804d050a3a9413f8e8b04ba021c04180750c421f643d687dd10a605a401d80591d6e4b2471f851f045a3aec03385bf0a5e1552105c28505060c8c6948083011608c42e98059244a109475b802b0892039c75c82fb041508c6141827f1d1609e474a821b04ba08c2116c51f1d7616fc0044203890a06940be8283050a3a940b4827f1d1600ec13c8e95009a097404180cb01ea080c11680c9095508b60d28283050a3a940b4827f1d1609e474a821b054a16dc12e82110f961f5411642039c2639c404a8e3f040615bc4a344ab9bb2123c75a851f1d7616fc25580090f923adc57a840500b224fc25c90e68013112c004926f00c2397c0e1852d25ad05360a6870f0abe1522249c90f092512d62dd8df4890f04343154477805645ba237c48d03190066048804901f600dc00c926e86a73fe41a94443a4c6221221ec1e7063d10be029900485bf141416f423d847a011211cc239143d10762828701032108e611c8a2b0b1e288211cc41d04721dac5144239943e288450a82390ae2285c1cf8749113a01f45a889e8883b28843b18837142d105639e82ea8823145c19d43e3a69e00b214bc2970ef105860b0909681d707b40f783e301d504164ec8a39020a2d8a200c68909b90fe60e88e6881a7075c06941cd8cd207321ccc3990ea50f9e27384ac87b70c9414343d99f6a0c0419341818302060c55440038006182a014c00300510f3600183da8717000c294438780060e2a1bdc003070d04ae001812a86e7000c5c0436980061dca1b0c003171d0d7e001896886b7000c550409d800602721a9c00324910d3e001891c864f000c43442cd80060b3218fc00311a90bfe00185d685d7000c24340e9800603a2173c00321dd0b7e001862c82a3000c0a842dd8006287216cc00310350b5e0019292857b000c98d42bb80061f1215cc0031f2902a600180a8856b000c96642af80061462156c00309950aa60019266854f000c269429d800642e2143c0030d4509ce001854084cb000c83a4245800644e2120c00322ad08ce00191368453000c17f421d80064452107c0030d89082e001869a840f000c84e4205800625620fac003221507860018b9a824b000c09241cf80063d3a0e6c0031e7106c600186548323000c373417f980a00b20acc00322b1050632086490d6d04d620e8240826706049898b60825b05fc0fc4129a2da064208ac6f306be183438b41058302231207cc0030e4103860ea81d11c09035e0e581d11ca9034e0e581d11cad033e0eb81cb03aa3832066c003069d02de001915c815b0e7c05640ab9fa22f3a053cef90265023e9b18bbc80f72ecc35f401782ba005a009c15d002501a605f84f480c706845e640278dbe04a200ec2bd1629006602484e4802f073c0a04013839e0a72007c1630799002622586d4800b111420a4003801200140018411003a160425a810f002e11a4007801900c6009c0bb863516b6023412e85b70a5a004c0018411000a12d424286dd0c961b9431d85cd0b9e0b9c4128b45034a10f4660854f105a15ec2da84c502d202641998c4e80c7003c2db80050006104400e84b5001e009c5ad8063000a1e946888cce80c7006400280030822007400b8581001e140435788c70e8a2caa013c00502290076002800f00c6045403480270b6e001400185cb003a0b9c2478577037630ac19b84e117e901a6031800f00f62c7400e80690b8206e4619407b8c06190c31d81dd02b24bdc35d4063801e018c03d80050f4a000c0138c3d091e16dc5284027804e))))) (q (q (q (ReplayFast.packedGroup 6 0x11a00cc0f502d205f412e808301163ae402c8019018612e475987a115ea1e243e48039007a0dc42018e3e80333764800801881873ae40b480950192030c015843b0a5a031472f853d1d7622241809216818b03d40b4811b02920e0c3dc913b220e3ab416a8e8a80f7406426682dc80b3113c22a8eb51d76016428d9037159d0136004805b1d7200d4043808300ea070c2de923f02fa40040b4805b1bb203f401b8eb9031a084446b848b0f9a0ebc75a8ec10c420162023ce3f02321a9a01fc04f04ba03147d140098386097401a8eb7009a39c403d8dd92002002402780c501f600dc0b4926f1f4616ec3d68ebb007e132a004c07b1bb203ec01b804d006a05a473880471d6e0974041808b03863afc0048e1303ea3ae427f84b900c63acc3d0923304063b02004c07b1bb201347388093200200d40b48eb70012076c72f400980f6376407d8037009a400401a81691ce23adc027835d04ba070c0f583230b6e3e940c6844d001101ee023807b01ed07d61b88b1924e503de75f808301924af40ee407b808e16240238083257a0322026c161009a011c75b808321d601ea062c44b088e3aec05ac51b1d6901ee03d8dd8814f27143f9407b81f600dc72f803504ba070c29a807b03d2384c262924f0f421edc26388cb069101ee01a8e5f02be0d7412e8eb10646221c14c404d808e3adc01a835d04ba020c0e181e503ce384c191816901ea131402690eb1bb200dc048924f124e1e844e284c70a3a3aea026c03506ba079c13f40479d6e00d41ae825d038612140268ebf008e05a40da807b1ce207940f38e13064603d426285b721c22dfc0538dd909b2128475a407b836a00d40b48ebf090a0d7412e807b0b6e070c0c682111bb21f3c42180a71d6a08649168eb8814f013c01e844724dd01ee75f80f51c2607ac2db856906462e2a023c04d1d7e121475b8035038634a472f815f036a0584738811b0b6e14d40ed818d07d200446ec8103008e3ae425c81f4809b01346ec84851d6e00d412e816901f601ec75c849f0af63ad203dc0fb006e3adc027844900f616f4978407b897a3ada026c4851d6e00d425284a91d723ad40b4810304ba15ea01ac25d010e020c04581c31d4a1cac13e82851d2a3a2c760821b006a01ec0538eb9016a3adc0628485009a12a475a898f07fa105c413881f0fce20ac124921105c612e48e384be809b03dc75c81031d1600ec74a804d1d7e06d449a926f02d6058c75d8e3f0a3e263c71e85e50bfe300a062ceb902060a1403d827d1d1600ec041808b010e1cac74a804d04ba031475f81b5126a49bc0b581631d7638fc28f8eb5131e17944a040c584ba020c8758e71018a05ac0b1834989963aea062c103007601343bd8af519f20d2205acea5014e3ae40818285006a01ec13e8e8b0076020c04580870e563a54026825d038602d47d187850f9e1f541b880c521d639c42028521131510167608e8b1d6a406c15280c8818b070c75280a71d7202d413e8e8b00760974142803500f6020c04580870e563a5402681031f461f3c1b88ec1018a12a4a0b43719d7e06d452a40c59d4a0a1401a807b04fa3a2c01d80830116021c3958e95009a029c75c810304ba02d43c287d523f102d60418075011605740b58e5f1d760dc448d40a79d4a0a1401a807b04fa3a2c01d80830116021c3958e95009a097410c8eb5131e031480c8503090a129c9e58ebf092a1a2c8e38e1301ea101488e80a707f614b420b80b510423aec3c2853d02ba397a202cec11d6e03dc1fe861310e6105a062cea5006a08640e184b904fa0a144c78eb500f63a2c01d80830116021c3958e95009a3b0412e8ff30d12461c062843d212239c47098eb30f4220bc43287892422185c0ae816b1d6e1c4472f891b1d7508662338689043101ee760845708a6113475c8eb51d6e119c202807a806b3a9401a83c39bb227140db813986663ab201acea51bb203ec13e8e8b0076020c04580870e563a5402682851d8209740e184e51d7600d42298eb50a3e38fc09c8e710232146c75f85b723dd04e628d8160806b070c12e8ea5050a3b04041808b010e1cac74a804d04fa3a2c01d8dd901f6139475d803502723e8c93787ad0b6e3afc2558e7103ce147472f83c31c7d12ae28e824ba24638fa09cc15d0686397a01acdd901f609f4745803b0106022c043872b1d2a086c02682851d8209740e18eb109a6384c01a8e5f03ca39c4800809309ca3aec125813902c638fc28f8eb509ba1e443df851d1d7e20a4255424b88ae114c2268eb91d6a3adc26784050a7a491209cc4d31c2603ec74a804d0ef604e4937878f090a16f41258eb900b603da272c16b08b216ec937403583860a1413e8e8b1bb203ec760815d006a3aec84787b909c314c40a3403582ba04fc6ec80fb050a3b04041808b010e1cac74a827d04ba00d44e289c6806b3a2c01d804d0a3e3ad422987850faa406c199803489bb376404980fb2456147475f44d381f63a5404892150f421f8c89e44cb8a3a38fa255ce71155615a40c4448f81ea2bcc2ed443d81f603d46ec90911c250c0618087a0884b1f4c75b44038a423ad217dc1e305f648b2180cb4f0aa90bee7098485247d00260048ec083eb07bc0f691c705f60c040fa4349a47e384a0d6c0fd035a024c24690dd016509e673881619d7e16dc0da830302c2) (ReplayFast.packedGroup 6 0x6d40028d291c7e261c4e28233254a384c0218eb8801306d40ea80051a52093418f8e131c7e261c4e281b3024e4a943f28ead1d720e240538eb0800b34a40e1803b1c26001472f804b02ba002475d80131bb200dc07d804d1d72018473880a102c216ec298806500b60c742518497093e1a2c75a81b108a20be417a85550786213c29b8fa280cb002475d80050b76151c01640618076384c0268eb900263764032896700123aec0028e5f0736121402d8eb70a6616ec0e9404d80123aec00280611cbd004e00980091d7600142988e5e802700ec709923f00261ef442980091d76001472f815d0386013473883131d7208642528eb51d7e11442df8554809b004c3de88530f72002475d80051cbe05740258161009a16ec036855480cb1ed4009c0091d76001472f815d03861382004c013001216f475c40098026001472f803b1c2600240e187e102ee05e471f8ea5022e0194191880d0f761ed43d987ff0f521f240a2831b1dfe3a2c7568ae51bb1019671f80051cbe00ec70981e91ce2261c2db8ebf00ca016c24284a51bb20e6c04a879480cb001472f81c31d6e012629a8b9e8027001472f803b1c2600240e180491d721f840bb81791c7e004c406405f8216016c26786670149004e71f8ea50f6a1ecc3d487c90026019402f91231ce1017e002803b1c26070c0f48323120d004e0028e5f022e00ec70980130e0a3ac40f48e708093001472f815d0076384c00481c30206012471f811700be07a475880131d4a05e403388850f721ecc42187c90422271408382fb0849017e0028e5f0092040c738898723fd01260248e710a3a0582024c177000a397c0ae81c3009237640c6848b0a3e3ad2024c0051cbe00ec7098009020e0c143e984651d6e3ad429a923909be11d2002c03b1c2600240248e3f02de017c17487e11d7216f428e8ebf00d6041c18287d3088a119475b8eb5097a0ff424484e91082208c002406b8076384c0f28e7103d6012471f805f02de00243f08eb90b7a147475f856905d23ac40e18dd9200211bc24681ad00d60e6c00a87950f221e6c4b3851f10461efc42388170f963ad40c584e90b0a084c20b837d098212ec1e4405f9d7616ec03140498076384c0978049020603ec75c8dd901320f44004817305d10126024803b1c260794738819f02c607ac00481c3125a084419185bb0b7a05c475d87e11d71012601d8e1303ca2524738403b810e14b401d8e7100be058428e8e3f0092070c0558b9f1cbd02ae0aa808780be012401d8e71005a021c72f81e705060c8c3b18a3d0b2a292a043c03b1ce2058402f851d1c7e0124304405f9d7605ac02485bb0bb61f345a7808708aa017a043c0491d7605ac2dd85db0f9a2d3c3e589670f922bd401d8e7102c215b407a81c31a4e348c75c92a51bb2024405980b101e6493c330828b0d061244228805f80ce1552024c03b1ce203d402481c3036a017c72f81e71d62021c75d816b0b7600b429680a71d724a946ec89c5078606dc75283231d5a148410b83371d6a1f3c31991ea814f16ec0b584c308aa15544248b4f0fbe1b3c2d94087807639c402f8e5f036a14744e292a51d7216f4031c1550059017e0da803b1ce203d40658d29027e017c75283c301364a9475c80631d76147471f81b31d5a0c240f185bd057a3adc29d802c80c700ec73881b500be3a941e192a500c23ae202fc15d036a00ec73880f50092070c02f851d1d76018475c92a51bb206dc75683370c66018c3fe87b906c6051c10480678a5a00b2031d1eb080501860ae81c30b861154016852d1199017e0e183071c7d00ee065817d03da00ec03380a700be4a8c75f405f9a52145c066403b814e03d402481b500be021c031851d0a423a2c752802d1d7605a475a803b04d214b42288060814f05f471f898702c60464259824a812b070c3db8046810f068c09c406782fa032c0f840638a3a187202fc17d130e068c19b8eac808f0574868403588c210842fb8254803314c4189400980123aec2dd8d2900170bac0164009801639c401a835d010e022c0e180670a3a38fc0048e5f0032159c01ec52d088500662ae800b1ce2002472f803506ba019c28e8e3f038600b42de8eb9254a029a004c00b1ce2002401a835d0106079c48d870301564b12005c0470032002c2528ebf0b6e011c00c800b09423ad401e84a5036a018c70980f500be00d40b4800904ba070c016926f0a5a11446848ebb0a7a397a005c0631c2603d402f803502d2011c00c817d04ba3ae404a8eb9090a097449a85c31d7e3aec2548eb5089e14740058e3e812b00b42968095036a261c254804d0a3a213c75d84eb0aa9025604a857480c700d40b48047003200241ae825d0106070c694920d0cea016475c80c300c6471c26a809d0b7a3ab4498880e8187040c24e849b1d7e06d475a85c1007a113c46b926e80c70394004803506ba022c694821d04521a4458d844080b3026424c82b50639013625284a91d7206ac75a4047803212140be803506ba070c6ec8093008e40040b4839b031a1e543c889670f6e1efc3e58f4b064607ac72f811b0292162c0c440479c26376400c848502fa0024045900100c612e433384950882227c532401982fa002401a80830116070c694804d00be384c0b4801909fe01ec25c8dd92002493c247879f0b6e16ec75f8ebb0a3a)) (q (ReplayFast.packedGroup 6 0x5ac09b8fa3001e49ba09bcec904c63a6c1a58ed30ab204da042c0851d2106b61a18ed28357357c18f419d9abe06420c5c16f0675062608d804b038a040c1704135a122357c16082d3055a0c848e340859d92357c131826d04e23a6c75680851dc5031e2f19188810b0b3409d833a80db18f403680850102031c0c581ab1e0a50545718566818f01b409a8083010a13cc39f873d090a031c3149418818f1d0439e87110772270c86a8d5280db01b4063839280db062427986e308f2459c06086e30a4a149c36d87b1080201b40308741033a1cf41dc81bc831313cc322863d031606ac22f81891e0a10fc35d847726c106ae0c584f30db618f429e80c725c201b49af418b89e61cf426d85b9241a2cba0c4cf0524ba42949b041358846031c9b04031806204d2020c46302220102033c103158901961a8815080c3019c03080651f0228ca032c06505be019e560801280cb0ddc0334013802600546028065047206ac0c5801280cb0194144801306560052032c1ab150628cc1e58a710026005403281890e221ba437881c10a0a23ac387814d02aa22c44578a0b0a9221ac3be85510ab61c5440180c30c06294416c864527b106ae5a88014832b005410480fc83271624295418d8b16297a0c5c9fd27d229920c4c0651501053e07e8c05117d045633b910f1df604740a7840b259503de29f87032469025e4ed80fc80cf01f4033801280fb05f4537807d1f3229aa03ec11514da28bc51e839f02fa29bc5348a670ae2423444e839f0ae201f404b80f6822b05f45378a3d145e062411c811514ba1e2c07e81ff14d106260be84e314dd00ee117876f007505f63ac88be822b1a1c3b5866511ce281c1cc81150ec203da08aca3d06220bb453340978f16299c2c68a5c80873fb444e8f1b264e228c43588a510da1bb41de865700860a3c33e8605022a0f2449992d5012e0ffc1964171883600820b1c32105224e420b0c2470fce10aa0a5c3b31f1105262c785a9002905160ff80fc8273101c241840d0a4504be1278226825338ac464412785521f9208fc36b04760ce208ec3dd02aa421a08cc6490c82042c0f040578aba015a07ec0f713f9032e065824081ef27c400a820f0b1614144f7402180420a5a079c0210251039e010821481a300841d640cb80422f1205ec0210179032601082e4818b008427e40c380422baa05ac021146902ce01088088163008421a4079804201e2056c021175902ae010913e814f008415d40a580421f02050c0210f55024e0108798811b00843c6408780421d2a03bc0210e6d01d6010873480670084019407380420232038c0210a4204ec47840538b7a3b92028c63505dd01361f389048047054419d40218046008402682090b1e2542011c071137a0134104896e80430144029802d00460084602819a80a72adc028c05100a607b40298051128a024c0264071972610bc028805300e207b44a28087002a162c47d407180e601c4011802100a2014c03a8077032a255c4404095805a0052049c8ff11e5021e0288053010d02468fc90e30bb9021e0f6894511ed01fe381836f06b1013602688ef11b2163c469404d96a2230455b805100a62512017c67f0c3100ae32f805d04710096012802b005e00c4151804c80db141428d854880d711e433a81b080cf168c5384065882a01865388a690b46004a02bc565069d013639e86650575010e3bb874680770da428789a4802b0054570870915a227cc01d828915660054570868710021d9c56f81bf0756423444e8f1b002a2b8434389f307be3e0c54d814b154d00ee00a8f9915c1007e39e801e802b005455387410eb2007e1758896802b27cc00a8adf06ee06fc0c28ad1015a2aca00ac73d05d64e345684013805a27ca004c2730a9900160098e71000a15b40b040059d7e002475d851d1c7e007c75c803b1bb203ec00a80050462075428d8eb5091616f40fd401f80123aec0098e710086147471f8015000a07540268e1301420f3c75b801f0092397a00fc005002639c40268e130142002475d810b01ce11a40938173003e094403f8192809b010c01d8dd9002639c40048ebb000a07540268e5f2106049c89a852d1d6e131492787a1105e02ec05a404d8076376404880091d76010c28e8e3f01f600540ea805721f22e7c3d38af50b260342021c01304f100fe0bb8f4902a100ee0098e7102c200540098e7103aa00149528eb90b7a27ca00ac0131ce2002475d800503aa34a40da851d138a4a941198eb91c26130c2de8471157d004e0028d29002a03ec07a8012802b00140ea8015036a27cc00a85b71d7d00560048ebb0a3a05f40048ebb000a08c40ea8d291c7e261c01c8119224645dc3d387ad0f7e16dc75f84b30b7a384c75c8051021611a407484cf1d6e00546ec80930312162c01f8b9f011a05cc72f4015894a082a009c22d1bb100260ea80050b76002429685311cbe4b5c71f8013130e27140d988d11d5a0f1c1918ab2802700142dd8302801316ec2a880050462075456480131d6e151c225800905ea155408180fb01ea212475c8dd91c2620ac10c90db1d6a12e405d40138b760754002842713e607542dd8005159215441188d271a4606d40048e5f0026066414485170a42152475a86ef0e0e1c2c2288ae115b615548d8884b002a047408f8821083217b437586d88027) (q (ReplayFast.packedGroup 6 0x25c41998e73066e39ac6e480fb199a0c7c72c815d009600dc736821b00323a0c0bb8151009212e40288e81099e278473f85352402051c74287bb014202d2028c051089e147c73e405184d203ec01b806f27e2183c4238209015e13a2024c21b1cb209a407d815d0096014474080490892113c73f8e7d0a764102028cccd034d006672c8e6d04d2372407d815d009600dc01280511d023ed417185dd0f1e1dec222801880a3086c1348455009305842e282e31e2a39ba012cdc901f639640ae804b006e12e42be8e7f099e3a044f0802509c1006666680e8801b222c4b8833300ce09ac028843711160034599805f12e2278400c890b009216ec04a40499666017c2a3845d099e012202fc1eb063d0126296843702da2ccc07481c303d60cdc02485470a16018c08d81430bd21eec3f3808504be017c2c1406780a210dc599800d0dbe033400c8067121601ec2a3870b099e17cc20491f080f71b7c0068b33019a014421b89e100ce0064485809514061d74279887880cf1b7c0068b33019a012408d826b00a210dc0b689e1003214c40a1890b0f7a016c42980bb0b760c3200cc04913c20062028c26b16660034445851302a2147c06680490236057c033807b011e02ec1fe844700a214b44f081430f6a1ee4410883124f210b424284b9168d0146445851f166605444a58050811f11a429d808f00b501ee4458513001a2ccc0a8817700f602ec29d845f0dfe031c220407b9116144c0068b33019a012413585351216147c033815f009625c408184750f7201ec93d40c793ba1d7438d877124b625dc34493e7221a429a05dc1a11bd902d6901828c810b0b8c17e87c30b0501e6268832702320ab2006c88b00f200345998065034201e44458b33063e070c4b8833304d62774006839716fa02d4042841d005902d60b483ed051a2c2c18c4085810a443443d407992e2222c199800d12e22ccc024839700f20a340ec826a80f30bcc43d82d100f20b5a03dc269066e018a012c4550f72040c7d1400d801a222c4b8833313ba01e402490a31eba222c0b7812112e20ccc19b914f06aa1b7c386887901ca1dc443c910d0766030403d8025246a1abc0638522810b05bc09086a10ee24e14383815680f700b443c8a4d016a246ca064079827e07ba006c88b12e20ccc135833700c609a4599831f039201241cb83ed0019019e0d08de880c706846e6404983423702008c46d1155003608d815f110e1842003c18115a900060068edf0b76003400380db002201240068edf000e39940008e4702b6155456188488093003476f800108aa013476d40118022003400380da801b000472380071cca00340e18306801b003476d80071cca07442de8014807307dc014c1ff00c100360068e7708d2357c01c80291bc600047238385090a458c2c44039801a3b8423481ab1cee00047238d5f010a06a2006c001009a06cc03092a51bc6001c73280011c8e045c0ad800d0022074476b858b0b2604c43d38af5249e385c2678a5e8023001c73281d100022e7c723400d800e39940e880010092391a000c137000e39940e88d5f0002005428f851d0a261d5476a8ee100c22f54016820d0246026c296837b1dae03540cd8485081e03cc41681e901dd000600380db1dbe39940e8815d002a00b42a380010a423b5422888cc80033b7c03080071cca07440ae804b1dc208340d28e77013640f4938845b1db6040c22a85551092213c57a87b301c600040068fa3242e097401c8e1702ea0c12003c0070022018c01692d680c700440038d5f00c612b40da936d0129018e0308011800e357c2de85b70b763b6c7708edf08d205cc48c850f0a3a013407b82e700f23b22003c19d1dbe05ac29685bb000e3b542288555109e210c0318011037e3b6a008c06700223b5c6af845d021e01ec033819d000e129481e4067833a3b7c2dd816b0a5a001c76a84510aaa212457a80111dae018c6f180fb076e3b6c03384cf0216298481081ae80cf018c70b936d249d001e0ce8edf0b7614b40318007090a003c76d84a1093e01061068060801f05ac081854a800f067476f816b0b7614b403180bb1db6040c22a854b0aaa212c5a780410f521f3491f8455020605ac2dd8de3091a3b842908e4706f24494033800703ae06b400740bb80223b5c02d8041833a3b7c2dd81b68023067476f816b0b7614b4031842708961554424884b1056259c05d842d1daa00440e08edb01ea01041e2828881eb1214250849f1bc608343eb404183823b6c296819d1dbe112c031816b0b761554424882b085a0fec05d8ed50866213c02091f5020203ec07a8ead1bc604d470b404184ba183401c80411dc6001490c82671d2107062968063033a3b7c225816b0b7615544278843037f040c27641b7a6da055400a41b583ca0c7c1198378833b14e429f819c83673b840d5c5b700c101e638881731abe01e406680051da6075c1b340ef898a385a031c0ef035600b40d580ef00c616f42c985991db601343b18a6e835703bc03184b9035616f42cd8edb009a03f20d5c0150b5a22349b640ef897205540d58edf0b7600549b681d7039616c47698e7705ee03bc1a1901d12622e5a0d5c1550972357c29e8ed7097a131476d8e17034f11a407440638356018c09bc5b70b763b8428e8ede810b00a40d340399d9209a4042400f8072) (ReplayFast.packedGroup 6 0x344025810112860fd413780db1d8611642dd85310741012e05d80d902b21ad4357801900660cec96b86a900a2016c03680d11d3a012c00a40d187ee0fcc72e8ea71d561c4c565405b811a3804070898113a21c4c4b1895f0202248a028c7410992042c15c8050809716ec2404033a5d2056401688bf0412039200cd2e902b202ec3a080c9003200cc28b813b053a18041c840339f12006497480bb02b203243a0812301da145c290838f071a034402d82e703e5006697480d90ee21aa435786b50d3e1d0419f827d0032012c019814b0152063c0188223071d03b697480bb02b2032406c87710e8203b41c54033a5d2056444b4031806200ca077c111016a0c92018c031256d03b6320915a81d73c341a1818a81c71db437e40d981c60dd406c40e9934a1abc5b340e38176038c313934081cb2d545c1858f1711038e3a0841d1f32031410f80bb00f5036e7308e5c817702ec840846901760cec0bc874105d6159a05dc74101760356175863481a3194c150829f0165031e09d851f016502ee381874102a102d614086d6815f09ec85340a186d60db4039409d8ee2270c000409587720002048c1950119002e04680910e7a002a048c08d0512011c0bf8b8b172a2e5c5a68091164a00b49f4831481231ba41e5828f08720182047c5051ffe0dfc2ab80f8811b0054558808d02922ae2046c73f011a2abc2828707032102362c58ab0807b00f4016408587a603f203dc589019101be55281bb1c0501b67008e0307e22742033c66708ca11b44b540658cce12c2017c02b25c229943438a3f00c24d6c0a2402b805e01842c38a77005629e4504806514ea15b4374906b114621ac39f82eb041e45ac533851707721bd42a9905506750196017802b14f21cfc2c3837306de145c208833d07720f54981820110be1854110866d010e0e1a031c2eb14dd00be0178a6500c2164402fcb5101f900be01580610b2203f43c5891f14de14140a9806d05d500ae01580610eb2163c518859d029d00ae03085870056163c53b402b805e00ac2c78060805701843ac8a0914be0e8c015859d01fa4fa445f402f8b4a28240178a3e80b31e2c07e4053853a0cea028c0ed0d120782007c5c3001d00fe0f3803e80971d04187404988f6452a023c2df005900de3288118806b0a4c09740258a0a053200cc2ff06c1005e56680148023158c2b28072801b1bc41e581fd26e5001e0038ccd18ba2ccc4f38a01038e1d0439e81f91f720ccc4894007801a004411980071ace33340ef920d002e0b3c68f874107de07e2008c00d241a005c167923f002200640128d1f07de055439f802d046a13cc3d84025801a48fc008920d002e44345728675004a00d40168929188221e43b8835b159900d60aa8010804b0554090920d247e00b40128a4d00ca147c96780d0804b2b94906923f0cea041c1ad8059163e02f200cc00d247e00449068017000e0b3c33a8d6702520ccc2d78155005a24a4029835b0469005e006920d0132041c91f89e7130a08cc08f801702de0554182841f125200b4104823509e228da00bc00d0022279c119401183de001e0068019000e48fc083920d221a430c02491c708f200d433a819f002202741ad8e3d004a00dc00b834d055d00de4e483411c7100960068049238e483491f8675006a00441ad8479020e027471e82c7054e0b3c5728019033e001c0f58243002e1fd47138381131a3894130844902ba062200bc33307c6147c52640118032068c00681070132001c90681eb004a012401a81c3054a261401b80470f761f6c0088e9921663a3c19a82cb1d8a005c7544011a41a047c8e3923f0cea041c1a683410022089419c825b024a0b140464049801a00641ee8006806f068c7314035801a041c04c8019000e48340f580250386279c5008ca9059e0ccc68f80171a79001e1dd920d054a08cc8cb883b0e821cfc17182fd020a001c681812d0756355c5728ce70bde2d0404840078266001a012c78b01d500660068ccd046607ac72c81c3241a026449480191ce60a741a092cf00e900661ae80171cde0b2c1678338802f0574080826d07ee0d8c3fb87fb0f661f340a38b55042d004691f823307ba471c23c868906bd0036445800d199a00444b883331ce6005c02f8019005a00941fb8e6f02124d3c16c82f10a260b4415f81870a8d00960088019001a222c4b883331ce605a419b8e6b04d2372407d81c30fe10066006888b199a005c02f8e59009625c41998e7302d20cdc73582691b9203ec01b82090b7616f47418e8113ba054428f808f0eba39f473f8a7d07fa14d42238f26802f0034445801112e20ccc7398169066e39ac1348dc901f6070c73c83ed06c61fec3e68217199a16ec2de81ef1d063a040b780f702a10046006888b199a0c7c72c8dc912e20cdc1998e6b1ce600640088025051a0aac00b8e7905fa3ed474083f704d203ec0ae804b006e33349f884551d0600d40a8402585e63c52008c019001a222c4b883331ce60cdc7358269199a0c7c72c8dc900223a040128e8302a200d4737810904ea0bcc38691fa806b09a407d815d009600dc1fb82ab27e2005c22484571cf239fc74282fd0a7600d2008c019001a222c4b883331ce60cdc7358269199a0c7c72c84cf1cfe14d408584b91b9203ec0ae8025115a3a0c226817700223a1200cc00d1116)))) (q (q (ReplayFast.packedGroup 6 0x20402a876d017601a4030908120f602f45a98f43258a0f7400a802f1aae0c7a034cfe700d6016c036806907823dd4457907b100a416405e8f43258a0f7404440bda1020dbc2f0851f016102be04780610eda02bc19580fd0b221674855408f8046023c00240bb80c202ec0098a2c817702ec5a88a388177163c5184089811203f2017c57f005e025205cc68b0cd20a4445a83cd02c5028e53c85e90146018205ac0b5016629ba05aca9100b61ba478883eb20ce296c04586031e02228c4358f2d00c102ce02d80831e220bac7ed85fa8163187c5b340af800a020a000c083000100be0308571005d02b6236817900e501c68b38018806700cc1d5839d00e1007e04080550769005600f8014813b007c04e40ab803e3ee2054c01f0561029e00f8844814b007c597409b803e27b204cc01f1391025e00f83a6812b007c0ee408d803e104a045c01f0225022600f9312810f007c5e44085803e27ea041c01f0ee1020600f83b880f7007c5ca4079803e2fea038c01f16b901be00f8a7680db007c508406b803e2922034c01f1519019e00f8a6280c7007c608405b803e2a4a027c01f16d500d600f8b3a803b2614093895a8033007c2c44011803e1dc400140058022022400c836f003a0cec16482d5058608dc4ff87030aca3f4407487310c36001449c8034800b007c1b78703000a1cc2008c01f00320dbc00e833b05920b54161823713fe1c0c00880e9134a1cc430d8625015603c401a800586e600142848077244a064a01ac01f06de1b8c28a8fcb0a4e16247828485009e32146398c6f18fa320422a826d098e210401a404f8e22016c6c98d351a2e360c0b3826d009e112c5b2405b8e22274c6c38d39186e167c027844902ca1b0c1b240358f6213ba008c0190476004401a87232006286c43c4035803208ec008836f003a0cec16482c3046e1c0c334872d0eda00d41b98509014e21e201ac6450d7613e45ec401d803208ec3818669066e04f400e81510ac6004432286510aae030c391938f021e1aea00ec019066e00741b780e30191007600f813d06de1c0c208851d0a4216240c880e90e62264405f80aa80330dbc381833d00321cc401a801f0c364464312813d003a02ac0348588806b0dbc38180190e62189c31289a50d6203a419e813d006a193c3289391060a289c5ec403586de1c0c00c8731067a04f4055813b134a1a6431386250d6203a433483730a0e145c010939103620c1405f80b908fe04e200cc36f067a05dc00c85630185006600f836f067a05dc38181510c8a194428e85570e460064327851f0e2219a49579391161e043c039813b04ba00d405980bd013207746bc8d1f1a7a36a421489b908a604041fb8fb68033117c06192af2722043c3e98253045610fc00c8ff721f9015600f89c2800f1c6400340538d421aac054403b8762000a011c01f004500ce00f8b49074a2e1a013c5bb096d007e1df8033003e009c20a82b68067007c0e180330e221cf400582eb01c900ce019803b077e009c1448209174100ce01d80330512163c5c6403385120824013c033004e1cf40318027082a458403e40338eb200ca028c8fd00c1009e29688bf004e0152025c07907b1009e013859500c101061ee8012804f010453c83e1004d01062c58060807f0f4c0094033882a22fa015c0871032014a014c69300d5009e0148a3e8013045433b8efb04b200240134013802600a601481948047270c04a401d907a10fa00dc31f0679006622e90f6802f164c0c6401383ee0652002c6990d4a06c2001c005002e004c0408089000611cc07580a102f5004e00280030d7e007400b801320fa00640028473072a1afc59f83eb0cd24b7494f863920961a1492f809b0c52006c23080b2803b022c04180230fa1005e00280030d7e2c2400e81770046020c28f84730a3a41f400b8305271e00aa00bc00500061afc00e81770e8211cc1ca8f0d007e14740098345002d008e03980ad0c7d005e00b806f012d00760018b09002600142398f0d0d7e1d0419d87d102f201cc914829c8027001400186bf0e82269438f87290045000e3a0812b0026000c28e8013000605dc83e8005003a0004566855b01860cba00ec01d0026000c0bb80050616159c03390eb159a0102015c20d095e00044818a59140a28ea00ec003002600143a083952266194c150814102ee496c1bd80c68007000c3a0915f05d60322001c005002641f400e92f500564c1408687410006148478682770b1100ae3a0800320a10076002907d00260ce400e8669046e0b2c0388588803b001483e801980022224197401580561622009d15f067e0cec009839121860e54057829b090e06f41a1899b0109004e19f907d000a004c8288f0d1e0e4c2c3248141003a121c15985df04ee029492d807a8027001400c833b06860c5c444801500320014444833f03860f5c009848706f1006600c8741000a0c5c54c8c05092500661e98896802b276c00a40058e8202ec0ac92e9003241f40028111016a0f6c2b980c8800b0064019800107ea0012019c03325d2056405d838f07a63e3440e80c901de006479e846b053e41f40ac87410b12024c27980b10cee1102019c01902b2023497a80330ad6276c01bc34325ae0cea019c10b206600dc1ca40198d521abc35a815901b202ec00c833b00664b5c028805b00da) (ReplayFast.packedGroup 5 0x1c3c17581550a0a00546578001007a323c01285490666156c0618d428027222428e8acc801300240be8029147e01842c780098012018448082df14960026009800901be002460288f880530564004401d80460234001400f832e003601d8007063e003c0258245001a007400c8053006e08cc0de808105be064498a850710fe00840144037803a0064025800f0076001c04880cf006e1414066403786860c7c0c880370102029c23e807480a7012c0038265112d0076006800f000e00ec025831f012200744458233019e0d0c04c400d801e001c175800c80971c3c3848896801f001c01d800f00960334065404b801e1c241038896801f1b7c06583d50a0a225a003c73f0926003c39f80910c0e13cc003400f8e7e193c322874100761ec40308185198a225c249852d0972135c29e8cc9001e1214003c019012a001a01dc06700b2024402e89450076014c39f82330d0e199c102804b00d2020402a80d680d301a403b8237129901a625881710361014e048894500ba0f9402982fd00fd019e04880672606225a01dc0190075019e282819900a61c1c12040538106273a01dc09513c100ae14a83b100564e3c9ff803b0676430c14a83b11e1a1d0443a829c807700ac1d88295271e4ffc47490c2805700ec1d890c30e821a8402981cd1f220a541d88f0d21861d04940802a80bf16ec6d2405d81a607bc0484043894a006201ac239013600d40218b30807b070c01e401b8e82006a02dc36f01d100a639f802880b314248664051850a02b2024c5070091010e2b8857900c10106282852d02aa0b646578dad08861474647403f8e0645044d2834706a500e602783c100c5009e01384b4805f075c1fc4015802a0eac030802f075228242c58a07180a004a017c03f20a1005e3a0838f01260dca00ac3ab0011003603e805100130024006806700c21634037400d801a016400481c301090036030800900b6163c037400980c201a40178017005e003411c804101760e7c017800d0472005401c80fd00120f0448f891700fa4234994811d0166228c1ae9348801300bc041800d047200546b68009037202e2017c1ff00bd003605d839f002a0a94006802f11da2a2402180a3151d00be1cf805d0b1e195c539400d816a3c4404a800c802f2a442c78a74802b01ac0178017002901ae04080bb073e01a4000402f810200bc034809c805f008c3ae806a802b02ec11c83bd01020e7c0308015005e3b4200bc06100264d643c5801700f901ae04b80690102000439f806100d603f42cb826500f901ae5a8800080d3023c3b680af010201a41b7907b017a3d0c96283e5269e22fa034c08f015e)) (q (ReplayFast.packedGroup 4 0x20c60283b10e82004c06a8a0300320046060887880170f4c1d887410e0602dc42f81510a2e016c5264005801e0204005832b0009002e007808116a2020c0058011066e007c00980d514061484175813b0a2e19dc00c8043092e4d8427d80150882012401040158cd20a1c16d401180162d44041800f0102004400a8b09002e026419e80ff1afe08ec0138073004a029443c402783860104185401781062c240e1836d0142159c06e80410afe021c054401580222d44041800f01020b240558329067a03fc02880e70a3617f403280188023003c0058b510106222450180110132009a008c36d06d6031400c400f801e42040088b510106000c005804d15e212b41bc894f00e10046007833b067e09f48408b510106000425683790006013402a84310cd208fc55e400f96a2003c00b8010801f2d4400a801f20f60dbc0078b51002a007c2ab907b06de1b6c391851d13ce1cec28f832b1e3200147a1401f8106002c02f851d135d005600a80010116002c2ca82eb00650056381836f20f60544007cb6700b602c4007836f000a2e649948bb9269d003e00f8f4307c5002e0058047001d002e144800b00c6013c378800f038600b4041807b0e1e0bac0aa850500720e7403c85491ada060c02083dd013e00d2005c00f038600b404180230016) (q (ReplayFast.packedGroup 3 0x392a008c0810e820dbc006808d228200fc42f80570161001e0058005000e020419b8333003600448b2838900190046005800706660204002833700360d5c0488083001a02340174007800a00340038123001e0014005819721d20074786400f800a020c3438982800f0014007831f0e32001a007c00b017a2d4a005c02b000a065c0068005801e00143a083d31f1a002c33b80750126095c968833126a5002e00283d31f1a003c1d887410016198c008870306de4b1411e80450c3e073c1108030802300145a8817f180a003c1d880830021002e5a8800f000a05fc0058083180a0ec4008c013002200647c580fe8027) (ReplayFast.packedGroup 1 0x48011000e4204002800d0022002c007800120fe008a000c00f0022002c000800300a90046003800500160244008800d001e02342b5920d03ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32980 : (runProg 6 (evenMask 217) (s32980,get4 s32980 0) p32980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h16 h47 h64 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s32980 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3587,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z770 16),(R Z4754 u78 78),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u1 Z1668 1),(R Z5837 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,Z6906,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z168 68),Z3808,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),(R (R Z4887 u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),Z6148,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2821 53),Z7384,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4118,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1175,(R Z5126 u96 96),Z1175,Z1175⟩,⟨Z2083,Z6434,Z2083,Z2083⟩,(R u121 Z3028 121)⟩,⟨⟨Z603,Z4520,Z603,Z603⟩,⟨Z1470,(R Z5607 u96 96),Z1470,Z1470⟩,⟨Z2368,Z6630,Z2368,Z2368⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R (R Z4777 u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1752 106),Z5966,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 Z2704 120),(R Z7033 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1069 117),(R Z4966 u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,Z6210,Z1963,Z1963⟩,⟨(R u120 Z2894 120),Z7639,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4202 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1212 120),Z5192,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2180 106),Z6486,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3087⟩,⟨⟨(R u16 Z654 16),(R Z4638 u109 109),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1508,(R Z5651 u96 96),Z1508,Z1508⟩,⟨(R u47 Z2413 47),Z6682,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3691,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z913,(R (R (R Z4831 u78 78) u96 96) u112 112),Z913,Z913⟩,⟨Z1816,(R Z6028 u64 64),Z1816,Z1816⟩,⟨(R u117 Z2741 117),(R Z7127 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3976 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1105,Z5007,Z1105,Z1105⟩,⟨(R u47 Z1985 47),Z6266,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u120 Z2911 120),(R Z7687 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4390 u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1372 91),Z5302,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2230,(R Z6530 u64 64),Z2230,Z2230⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z677,Z4676,Z677,Z677⟩,⟨Z1557,(R Z5718 u112 112),Z1557,Z1557⟩,⟨(R u16 Z2469 16),Z6760,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3750,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z976 4),(R (R Z4852 u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R Z6098 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2763 53),Z7238,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z322,(R Z4031 u78 78),Z322,Z322⟩,⟨Z1128,(R Z5041 u112 112),Z1128,Z1128⟩,⟨(R Z2029 u111 111),Z6378,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2939 121),(R Z7765 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4458 u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1413,(R Z5564 u109 109),Z1413,Z1413⟩,⟨Z2278,Z6570,Z2278,Z2278⟩,Z3259⟩,⟨⟨Z722,Z4727,Z722,Z722⟩,⟨(R u91 Z1598 91),(R Z5794 u109 109),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2607 u122 122),Z6844,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3595,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u16 Z774 16),(R (R Z4760 u78 78) u109 109),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u65 Z1698 65),(R Z5844 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,Z6915,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z172 68),Z3837,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1023,(R Z4893 u78 78),Z1023,Z1023⟩,⟨Z1935,Z6156,Z1935,Z1935⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7508,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4138 u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1179,(R Z5158 u112 112),Z1179,Z1179⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6448 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z621,(R Z4528 u112 112),Z621,Z621⟩,⟨Z1476,(R Z5624 u96 96),Z1476,Z1476⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6638,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z4782 u78 78),Z864,Z864⟩,⟨Z1773,Z5986,Z1773,Z1773⟩,⟨Z2716,Z7058,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z219 65),Z3879,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1087,Z4977,Z1087,Z1087⟩,⟨Z1968,Z6220,Z1968,Z1968⟩,⟨(R u120 Z2899 120),Z7648,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4220,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),(R Z5251 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6492 u64 64),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3098⟩,⟨⟨Z658,(R Z4648 u109 109),Z658,Z658⟩,⟨Z1515,(R (R Z5680 u109 109) u112 112),Z1515,Z1515⟩,⟨(R u47 Z2417 47),Z6696,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3725,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,(R (R Z4836 u78 78) u96 96),Z940,Z940⟩,⟨(R u4 Z1825 4),Z6046,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z7141,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3994 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1113,(R Z5022 u112 112),Z1113,Z1113⟩,⟨Z2004,Z6276,Z2004,Z2004⟩,⟨(R u57 Z2917 57),(R Z7696 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4416,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1377 91),(R Z5512 u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2238 u111 111),Z6542,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z708 16),Z4689,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1567,(R Z5730 u109 109),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6775,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3776,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z984 4),(R (R Z4869 u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z6114,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7264 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z329,(R Z4042 u78 78),Z329,Z329⟩,⟨Z1146,Z5050,Z1146,Z1146⟩,⟨Z2052,Z6394,Z2052,Z2052⟩,⟨(R u57 Z2947 57),(R Z7793 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4465 u96 96),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R Z1420 u26 26),(R Z5569 u112 112),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u47 Z2299 47),Z6594,(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3291⟩,⟨⟨Z745,(R Z4734 u78 78),Z745,Z745⟩,⟨(R u16 Z1609 16),(R Z5799 u112 112),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2613,Z6859,Z2613,Z2613⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3602,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u16 Z780 16),(R Z4766 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1712,(R Z5852 u112 112),Z1712,Z1712⟩,⟨Z2681,(R Z6970 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z176 1),Z3859,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1053 117),(R Z4902 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1945,Z6170,Z1945,Z1945⟩,⟨(R u117 Z2845 117),(R Z7530 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4154,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1184,(R Z5172 u112 112),Z1184,Z1184⟩,⟨(R u106 Z2164 106),Z6462,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3052⟩,⟨⟨Z639,(R Z4592 u109 109),Z639,Z639⟩,⟨(R Z1496 u89 89),(R (R Z5632 u96 96) u112 112),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u47 Z2405 47),Z6654,(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z888 u26 26),(R (R Z4818 u78 78) u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1789,Z6002,Z1789,Z1789⟩,⟨(R u53 Z2728 53),Z7064,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z249,Z3883,Z249,Z249⟩,⟨Z1095,(R (R Z4983 u96 96) u109 109),Z1095,Z1095⟩,⟨Z1973,Z6238,Z1973,Z1973⟩,⟨(R u120 Z2903 120),(R Z7659 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z462 u42 42),Z4236,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u90 Z1325 90),(R (R Z5285 u109 109) u112 112),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u47 Z2196 47),Z6506,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R Z3102 u122 122)⟩,⟨⟨(R u16 Z663 16),(R Z4662 u112 112),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u90 Z1531 90),(R Z5688 u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u47 Z2421 47),Z6727,(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3730,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z948 91),(R (R Z4842 u78 78) u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1833 4),Z6062,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),(R Z7166 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z303,(R Z4016 u78 78),Z303,Z303⟩,⟨Z1117,(R (R Z5029 u109 109) u112 112),Z1117,Z1117⟩,⟨Z2013,(R Z6290 u64 64),Z2013,Z2013⟩,⟨(R u57 Z2921 57),Z7737,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z532,(R (R Z4440 u96 96) u109 109),Z532,Z532⟩,⟨(R u91 Z1387 91),(R Z5516 u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2242,Z6550,Z2242,Z2242⟩,(R Z3205 u122 122)⟩,⟨⟨(R u47 (R u16 Z712 16) 47),Z4698,(R u47 (R u16 Z712 16) 47),(R u47 (R u16 Z712 16) 47)⟩,⟨(R u91 Z1590 91),(R Z5736 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6814,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z6126,Z1871,Z1871⟩,⟨(R u117 Z2787 117),(R Z7342 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,Z4054,Z334,Z334⟩,⟨Z1160,(R Z5102 u96 96),Z1160,Z1160⟩,⟨Z2057,Z6406,Z2057,Z2057⟩,⟨(R u57 Z3000 57),(R Z7836 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4482 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1429 91),Z5576,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2351,Z6606,Z2351,Z2351⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z4743 u78 78) u109 109),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1617,Z5815,Z1617,Z1617⟩,⟨Z2637,(R Z6873 u64 64),Z2637,Z2637⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z784 16),(R Z4772 u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1736 u42 42),Z5954,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2693 120),(R Z7008 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3866,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),Z4928,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,Z6190,Z1954,Z1954⟩,⟨(R u120 Z2890 120),Z7593,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4170,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u56 56),Z5181,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2171 106),Z6474,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4612,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1500,(R Z5638 u96 96),Z1500,Z1500⟩,⟨(R u47 Z2409 47),Z6666,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3675,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u90 Z899 90),(R Z4825 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1808,Z6014,Z1808,Z1808⟩,⟨(R u117 Z2737 117),Z7103,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z257,Z3907,Z257,Z257⟩,⟨Z1101,(R Z4990 u96 96),Z1101,Z1101⟩,⟨Z1977,Z6254,Z1977,Z1977⟩,⟨(R u120 Z2907 120),(R Z7677 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4370 u96 96),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R Z5295 u112 112),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z2219,Z6516,Z2219,Z2219⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u16 Z667 16),(R Z4670 u112 112),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5701,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u47 Z2459 47),Z6738,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3739,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u91 Z961 91),(R Z4847 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1838 4),Z6082,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2759 53),Z7184,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z310,(R (R Z4024 u78 78) u112 112),Z310,Z310⟩,⟨Z1124,(R Z5036 u112 112),Z1124,Z1124⟩,⟨(R Z2025 u111 111),Z6362,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2929 57),Z7754,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z546,(R Z4448 u96 96),Z546,Z546⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5551 u109 109),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R Z2268 u42 42),Z6562,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3211⟩,⟨⟨Z717,Z4707,Z717,Z717⟩,⟨Z1594,Z5752,Z1594,Z1594⟩,⟨Z2582,(R Z6828 u64 64),Z2582,Z2582⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3800,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),(R (R Z4882 u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1900 117),Z6138,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2817 53),Z7366,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4090 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1167,Z5114,Z1167,Z1167⟩,⟨(R u120 Z2066 120),Z6418,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z592 68),Z4494,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1450,(R Z5597 u96 96),Z1450,Z1450⟩,⟨Z2358,Z6616,Z2358,Z2358⟩,Z3323⟩,⟨⟨(R u16 Z762 16),(R Z4748 u78 78),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R Z1628 u64 64),(R (R Z5820 u109 109) u112 112),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2658,(R Z6880 u64 64),Z2658,Z2658⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 Z771 16),(R (R Z4755 u78 78) u96 96),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u1 Z1672 1),(R Z5838 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,Z6907,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z169 68),Z3809,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),(R (R Z4888 u78 78) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1919 u109 109),Z6150,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2822 53),Z7388,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4120,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1176,(R Z5131 u112 112),Z1176,Z1176⟩,⟨(R u57 Z2095 57),Z6436,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z609,(R Z4522 u109 109),Z609,Z609⟩,⟨Z1471,(R (R Z5617 u96 96) u109 109),Z1471,Z1471⟩,⟨(R Z2369 u42 42),Z6632,(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z4778 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1755 106),Z5974,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u120 Z2705 120),(R Z7036 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1070,Z4968,Z1070,Z1070⟩,⟨Z1964,Z6212,Z1964,Z1964⟩,⟨(R u120 Z2895 120),Z7641,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4206,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1215 120),(R Z5228 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6489 u64 64),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3095⟩,⟨⟨(R u16 Z655 16),(R Z4639 u109 109),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1509,(R Z5652 u96 96),Z1509,Z1509⟩,⟨(R u47 Z2414 47),(R Z6686 u64 64),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3692,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,(R (R Z4832 u78 78) u96 96),Z917,Z917⟩,⟨Z1817,Z6030,Z1817,Z1817⟩,⟨(R u117 Z2742 117),Z7128,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3978 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1107,Z5010,Z1107,Z1107⟩,⟨(R u47 Z1986 47),Z6270,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2914 57),Z7692,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z515,Z4398,Z515,Z515⟩,⟨(R u91 Z1373 91),Z5306,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2235,(R Z6532 u64 64),Z2235,Z2235⟩,Z3158⟩,⟨⟨Z705,Z4682,Z705,Z705⟩,⟨Z1561,Z5723,Z1561,Z1561⟩,⟨(R u16 Z2472 16),Z6767,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z978 4),(R Z4857 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z6100 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7253,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z323,(R Z4032 u78 78),Z323,Z323⟩,⟨Z1129,Z5042,Z1129,Z1129⟩,⟨Z2030,Z6382,Z2030,Z2030⟩,⟨(R u121 Z2940 121),(R Z7768 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4459 u96 96),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R (R Z1415 u26 26) u27 27),(R Z5565 u109 109),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨(R u106 Z2282 106),Z6582,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u47 Z723 47),Z4728,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1599,(R Z5795 u109 109),Z1599,Z1599⟩,⟨(R Z2608 u122 122),(R Z6847 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 Z777 16),(R (R Z4761 u78 78) u112 112),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u65 Z1700 65),(R Z5846 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,(R Z6916 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z173 68),Z3839,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),(R Z4895 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1937,Z6162,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7511 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4140 u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1180,Z5164,Z1180,Z1180⟩,⟨(R u121 Z2123 121),Z6450,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3039 121)⟩,⟨⟨Z622,Z4542,Z622,Z622⟩,⟨Z1481,(R (R (R Z5625 u96 96) u109 109) u112 112),Z1481,Z1481⟩,⟨(R u47 Z2402 47),Z6646,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z871,(R Z4783 u78 78),Z871,Z871⟩,⟨Z1782,Z5990,Z1782,Z1782⟩,⟨(R u53 Z2721 53),Z7059,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z225,Z3880,Z225,Z225⟩,⟨Z1088,Z4978,Z1088,Z1088⟩,⟨Z1970,Z6226,Z1970,Z1970⟩,⟨(R u120 Z2900 120),Z7650,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4222 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u96 96),Z5259,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6494,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R Z3099 u122 122)⟩,⟨⟨Z659,(R Z4649 u112 112),Z659,Z659⟩,⟨Z1516,(R Z5685 u109 109),Z1516,Z1516⟩,⟨(R u47 Z2418 47),(R Z6698 u64 64),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3726,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z941 u27 27),(R (R Z4837 u78 78) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1827 4),Z6050,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z7144 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,(R (R Z3998 u78 78) u96 96),Z281,Z281⟩,⟨Z1114,Z5026,Z1114,Z1114⟩,⟨Z2007,Z6278,Z2007,Z2007⟩,⟨(R u57 Z2918 57),Z7701,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4422 u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1384 91),(R (R Z5513 u96 96) u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2239,Z6544,Z2239,Z2239⟩,(R Z3182 u64 64)⟩,⟨⟨(R u47 (R u16 Z709 16) 47),Z4690,(R u47 (R u16 Z709 16) 47),(R u47 (R u16 Z709 16) 47)⟩,⟨Z1568,(R Z5731 u109 109),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6778 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3778,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z986 4),(R Z4873 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z6118,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),Z7316,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z330,(R Z4046 u78 78),Z330,Z330⟩,⟨Z1151,Z5055,Z1151,Z1151⟩,⟨(R Z2054 u56 56),(R Z6398 u64 64),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2948 57),(R Z7807 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4466 u96 96),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R Z5570 u112 112),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨Z2320,(R Z6598 u64 64),Z2320,Z2320⟩,(R u120 Z3292 120)⟩,⟨⟨Z748,(R Z4737 u78 78),Z748,Z748⟩,⟨Z1611,(R Z5800 u112 112),Z1611,Z1611⟩,⟨Z2623,(R Z6862 u64 64),Z2623,Z2623⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u16 Z781 16),(R Z4767 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1724,Z5856,Z1724,Z1724⟩,⟨(R Z2689 u56 56),(R Z6981 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u1 Z180 1),Z3860,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1056 117),(R Z4903 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1948,Z6178,Z1948,Z1948⟩,⟨(R u117 Z2846 117),Z7542,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4158 u109 109),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1193,(R Z5175 u112 112),Z1193,Z1193⟩,⟨(R u106 Z2166 106),Z6466,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3072⟩,⟨⟨(R Z646 u78 78),(R Z4596 u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1497,(R (R Z5635 u96 96) u112 112),Z1497,Z1497⟩,⟨(R u47 Z2406 47),Z6656,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z890 u26 26),(R (R Z4819 u78 78) u112 112),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1790,Z6006,Z1790,Z1790⟩,⟨(R u53 Z2729 53),(R Z7067 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z250,Z3884,Z250,Z250⟩,⟨Z1097,(R (R Z4984 u96 96) u112 112),Z1097,Z1097⟩,⟨Z1974,Z6242,Z1974,Z1974⟩,⟨(R u120 Z2904 120),Z7662,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4242,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u90 Z1326 90),(R Z5290 u109 109),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2198,Z6510,Z2198,Z2198⟩,Z3105⟩,⟨⟨(R u16 Z664 16),(R Z4664 u112 112),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R u90 Z1533 90),(R Z5690 u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u47 Z2426 47),Z6732,(R u47 Z2426 47),(R u47 Z2426 47)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3732,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z952 91),(R Z4843 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1834 4),Z6070,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R Z7169 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z304,(R (R Z4020 u78 78) u109 109),Z304,Z304⟩,⟨Z1118,(R Z5030 u109 109),Z1118,Z1118⟩,⟨Z2016,Z6350,Z2016,Z2016⟩,⟨(R u57 Z2922 57),(R Z7740 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4442 u96 96) u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5519 u96 96),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2248,Z6552,Z2248,Z2248⟩,(R Z3206 u122 122)⟩,⟨⟨(R u16 Z713 16),Z4704,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u91 Z1591 91),(R Z5737 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,Z6819,Z2560,Z2560⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3794,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z999 68),(R (R Z4877 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),Z6128,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2788 117),Z7349,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4072 u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1161,(R Z5108 u112 112),Z1161,Z1161⟩,⟨(R u120 Z2059 120),Z6410,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3001 57),(R Z7839 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4486 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1430 91),Z5585,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2352,Z6608,Z2352,Z2352⟩,Z3317⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z4744 u78 78) u112 112),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u16 Z1618 16),Z5816,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2646,Z6874,Z2646,Z2646⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4773 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1743 106),Z5958,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u120 Z2697 120),Z7018,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3868,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1064 117),(R Z4930 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,Z6194,Z1957,Z1957⟩,⟨(R u120 Z2891 120),(R Z7596 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4184,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u56 56),Z5182,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u106 Z2173 106),Z6476,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3084⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4620,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1502,(R Z5641 u96 96),Z1502,Z1502⟩,⟨(R u47 Z2410 47),(R Z6670 u64 64),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3677,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u90 Z901 90),(R (R Z4826 u78 78) u96 96),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1813,Z6016,Z1813,Z1813⟩,⟨(R u117 Z2738 117),Z7108,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z258,Z3950,Z258,Z258⟩,⟨Z1102,Z5003,Z1102,Z1102⟩,⟨(R u47 Z1979 47),Z6256,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u120 Z2908 120),(R Z7681 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4372 u96 96),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R Z5296 u112 112),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨Z2223,Z6518,Z2223,Z2223⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u16 Z668 16),(R Z4671 u112 112),(R u16 Z668 16),(R u16 Z668 16)⟩,⟨Z1553,Z5706,Z1553,Z1553⟩,⟨(R u47 (R u16 Z2461 16) 47),Z6739,(R u47 (R u16 Z2461 16) 47),(R u47 (R u16 Z2461 16) 47)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3741,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z966,(R Z4848 u78 78),Z966,Z966⟩,⟨(R u68 Z1848 68),Z6086,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2760 53),(R Z7187 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z315,(R Z4026 u78 78),Z315,Z315⟩,⟨Z1125,(R Z5037 u112 112),Z1125,Z1125⟩,⟨Z2026,Z6366,Z2026,Z2026⟩,⟨(R u121 Z2935 121),(R Z7758 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4450 u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5552 u112 112),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u106 Z2270 106),Z6564,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u47 Z718 47),Z4708,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1595,(R (R Z5789 u109 109) u112 112),Z1595,Z1595⟩,⟨Z2584,Z6835,Z2584,Z2584⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3801,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),(R (R Z4883 u78 78) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),Z6142,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2818 53),(R Z7369 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4092 u109 109),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1169,(R (R Z5120 u96 96) u112 112),Z1169,Z1169⟩,⟨(R u120 Z2068 120),Z6422,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z595 u80 80),Z4502,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1453,(R Z5599 u96 96),Z1453,Z1453⟩,⟨Z2362,Z6622,Z2362,Z2362⟩,Z3327⟩,⟨⟨(R u16 Z765 16),(R Z4749 u78 78),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1659,(R (R Z5821 u109 109) u112 112),Z1659,Z1659⟩,⟨Z2660,(R Z6900 u64 64),Z2660,Z2660⟩,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z772 16),(R Z4756 u78 78),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R u65 Z1689 65),(R Z5840 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z6912,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z170 68),Z3823,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),(R Z4889 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,Z6152,Z1924,Z1924⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7393,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z353 4),Z4122,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1177,Z5137,Z1177,Z1177⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6442,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z3036 121)⟩,⟨⟨Z615,(R Z4524 u109 109),Z615,Z615⟩,⟨Z1473,(R (R Z5618 u96 96) u112 112),Z1473,Z1473⟩,⟨Z2372,Z6634,Z2372,Z2372⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4779 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z5978,Z1761,Z1761⟩,⟨(R u120 Z2709 120),Z7049,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1076,Z4970,Z1076,Z1076⟩,⟨Z1965,Z6214,Z1965,Z1965⟩,⟨(R u120 Z2896 120),(R Z7642 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4210,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1218 120),(R (R Z5240 u96 96) u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6490 u64 64),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3096⟩,⟨⟨(R u16 Z656 16),(R Z4644 u109 109),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1510,(R Z5656 u112 112),Z1510,Z1510⟩,⟨(R u47 Z2415 47),(R Z6688 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3390⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3694,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z924,(R (R Z4833 u78 78) u96 96),Z924,Z924⟩,⟨Z1818,Z6034,Z1818,Z1818⟩,⟨(R u117 Z2743 117),Z7133,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z277,(R Z3982 u78 78),Z277,Z277⟩,⟨Z1108,Z5011,Z1108,Z1108⟩,⟨(R u47 Z1995 47),Z6272,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2915 57),Z7693,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4400,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1374 91),Z5311,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2236 u111 111),Z6534,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z706 16),Z4686,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1562,Z5724,Z1562,Z1562⟩,⟨Z2507,Z6768,Z2507,Z2507⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3763,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z980 4),(R Z4858 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z6102,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7256 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z327,(R Z4038 u78 78),Z327,Z327⟩,⟨Z1134,Z5046,Z1134,Z1134⟩,⟨Z2032,Z6386,Z2032,Z2032⟩,⟨(R u121 Z2942 121),Z7783,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4462 u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5566 u112 112),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u106 Z2284 106),Z6586,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3261 u111 111)⟩,⟨⟨Z742,Z4730,Z742,Z742⟩,⟨(R Z1603 u96 96),(R Z5796 u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2610 u122 122),Z6852,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3599,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z778 16),(R Z4762 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u65 Z1703 65),(R Z5850 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2675,Z6923,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z174 68),Z3854,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),(R Z4896 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1939,(R Z6166 u64 64),Z1939,Z1939⟩,⟨(R u117 Z2843 117),Z7518,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4142,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1181,(R (R Z5165 u109 109) u112 112),Z1181,Z1181⟩,⟨(R u121 Z2125 121),Z6454,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z623,Z4550,Z623,Z623⟩,⟨Z1487,(R (R Z5629 u96 96) u109 109),Z1487,Z1487⟩,⟨(R u47 Z2403 47),(R Z6650 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u26 26),(R (R Z4813 u78 78) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1787,Z5994,Z1787,Z1787⟩,⟨(R u53 Z2724 53),Z7061,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z228,Z3881,Z228,Z228⟩,⟨Z1090,(R Z4980 u96 96),Z1090,Z1090⟩,⟨Z1971,(R Z6230 u64 64),Z1971,Z1971⟩,⟨(R u120 Z2901 120),(R Z7651 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4226 u112 112),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u57 Z1253 57),(R Z5277 u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2189,Z6498,Z2189,Z2189⟩,(R Z3100 u122 122)⟩,⟨⟨Z661,(R Z4650 u112 112),Z661,Z661⟩,⟨Z1520,(R Z5686 u109 109),Z1520,Z1520⟩,⟨(R u47 Z2419 47),(R Z6700 u64 64),(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3727,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z942 u27 27),(R Z4838 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1828 4),Z6054,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),Z7154,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z301,(R (R Z3999 u78 78) u96 96),Z301,Z301⟩,⟨Z1115,Z5027,Z1115,Z1115⟩,⟨Z2009,Z6280,Z2009,Z2009⟩,⟨(R u57 Z2919 57),(R Z7704 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4434 u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1385 91),(R (R Z5514 u96 96) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2240 u111 111),Z6546,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3183⟩,⟨⟨(R u16 Z710 16),Z4691,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1573,(R Z5732 u112 112),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6802,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3780,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),(R Z4874 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z6122,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),Z7328,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z332,(R Z4047 u78 78),Z332,Z332⟩,⟨Z1153,Z5056,Z1153,Z1153⟩,⟨(R Z2055 u56 56),(R Z6400 u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2951 57),(R Z7814 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4467 u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z5571 u112 112),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨Z2348,(R Z6600 u64 64),Z2348,Z2348⟩,(R u120 Z3295 120)⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4740 u78 78),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u16 Z1612 16),(R Z5801 u112 112),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2634,Z6865,Z2634,Z2634⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u16 Z782 16),(R Z4770 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1734 u42 42),Z5861,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2691 u56 56),(R Z6991 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u1 Z186 1),Z3861,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1058 117),Z4920,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1949,Z6182,Z1949,Z1949⟩,⟨(R u117 Z2847 117),(R Z7577 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z387,(R Z4162 u112 112),Z387,Z387⟩,⟨Z1196,(R Z5176 u112 112),Z1196,Z1196⟩,⟨(R u106 Z2167 106),Z6470,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4600,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1498 u89 89),(R (R Z5636 u96 96) u112 112),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u47 Z2407 47),Z6658,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z891,(R Z4821 u78 78),Z891,Z891⟩,⟨Z1796,Z6010,Z1796,Z1796⟩,⟨(R u53 Z2735 53),Z7087,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z251,Z3885,Z251,Z251⟩,⟨Z1098,(R Z4986 u96 96),Z1098,Z1098⟩,⟨Z1975,Z6246,Z1975,Z1975⟩,⟨(R u120 Z2905 120),(R Z7666 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R (R Z465 u26 26) u42 42),Z4243,(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨(R u90 Z1328 90),(R Z5292 u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u47 Z2207 47),Z6512,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u16 Z665 16),(R Z4666 u112 112),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1535,(R Z5691 u112 112),Z1535,Z1535⟩,⟨(R u47 Z2456 47),Z6734,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3733,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z954 91),(R Z4844 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1836 4),Z6074,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),Z7178,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z306,(R (R Z4022 u78 78) u112 112),Z306,Z306⟩,⟨Z1119,(R Z5034 u109 109),Z1119,Z1119⟩,⟨Z2022,Z6354,Z2022,Z2022⟩,⟨(R u57 Z2927 57),(R Z7747 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4443 u96 96) u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5520 u96 96),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2264 u42 42),Z6554,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3207 u122 122)⟩,⟨⟨(R u47 (R u16 Z714 16) 47),Z4705,(R u47 (R u16 Z714 16) 47),(R u47 (R u16 Z714 16) 47)⟩,⟨(R u91 Z1592 91),Z5742,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2576,Z6823,Z2576,Z2576⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3795,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),(R (R Z4880 u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),Z6130,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2789 117),Z7358,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4080,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1162,Z5109,Z1162,Z1162⟩,⟨Z2060,Z6412,Z2060,Z2060⟩,⟨(R u57 Z3002 57),(R Z7845 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4487 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u90 Z1436 90),Z5586,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2356,Z6610,Z2356,Z2356⟩,Z3319⟩,⟨⟨(R Z757 u111 111),(R Z4745 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u16 Z1620 16),(R (R Z5817 u109 109) u112 112),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2647,(R Z6877 u64 64),Z2647,Z2647⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4775 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1746 106),Z5960,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 Z2699 120),(R Z7021 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3873,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1065 117),Z4932,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1959,Z6202,Z1959,Z1959⟩,⟨(R u120 Z2892 120),Z7633,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u1 Z401 1),Z4186,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1207 u56 56),Z5186,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u106 Z2175 106),Z6478,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3085⟩,⟨⟨(R Z651 u109 109),(R (R Z4622 u109 109) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1503,(R Z5642 u96 96),Z1503,Z1503⟩,⟨(R u47 Z2411 47),(R Z6672 u64 64),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3686,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u90 Z905 90),(R (R Z4829 u78 78) u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1814,Z6022,Z1814,Z1814⟩,⟨(R u117 Z2739 117),Z7114,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z264,Z3954,Z264,Z264⟩,⟨Z1103,(R Z5004 u109 109),Z1103,Z1103⟩,⟨(R u47 Z1982 47),Z6258,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u120 Z2909 120),Z7683,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4374,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5297 u112 112),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2224,Z6520,Z2224,Z2224⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z669,(R Z4672 u112 112),Z669,Z669⟩,⟨Z1555,Z5707,Z1555,Z1555⟩,⟨(R u47 (R u16 Z2463 16) 47),Z6744,(R u47 (R u16 Z2463 16) 47),(R u47 (R u16 Z2463 16) 47)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3745,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z970,(R Z4850 u78 78),Z970,Z970⟩,⟨(R u68 Z1851 68),Z6088,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2761 53),Z7228,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z316,(R Z4027 u78 78),Z316,Z316⟩,⟨Z1126,(R Z5039 u112 112),Z1126,Z1126⟩,⟨(R Z2027 u111 111),Z6370,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2936 121),Z7759,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4452 u96 96),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1394,Z5557,Z1394,Z1394⟩,⟨(R u106 Z2271 106),(R Z6566 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3244⟩,⟨⟨(R u47 Z720 47),Z4722,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u91 Z1596 91),(R Z5790 u109 109),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,(R Z6838 u64 64),Z2585,Z2585⟩,Z3496⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3803,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),(R (R Z4884 u78 78) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),Z6144,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),Z7373,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4094 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1172,(R Z5121 u96 96),Z1172,Z1172⟩,⟨(R u120 Z2072 120),Z6426,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z3026 121)⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨Z1461,(R (R Z5600 u96 96) u109 109),Z1461,Z1461⟩,⟨Z2363,(R Z6626 u64 64),Z2363,Z2363⟩,Z3331⟩,⟨⟨(R u16 Z766 16),(R Z4750 u78 78),(R u16 Z766 16),(R u16 Z766 16)⟩,⟨(R u1 Z1663 1),(R (R Z5822 u109 109) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z6901,Z2661,Z2661⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z773 16),(R Z4759 u78 78),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u65 Z1692 65),(R Z5842 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z6913,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z171 68),Z3830,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1018,(R Z4891 u78 78),Z1018,Z1018⟩,⟨Z1931,Z6154,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7394 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),Z4136,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1178,(R Z5157 u109 109),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6446 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z3037 121)⟩,⟨⟨Z619,(R Z4526 u112 112),Z619,Z619⟩,⟨Z1475,(R Z5623 u96 96),Z1475,Z1475⟩,⟨(R u106 Z2391 106),Z6636,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z859 u89 89),(R Z4781 u78 78),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1765,Z5982,Z1765,Z1765⟩,⟨(R u120 Z2710 120),Z7056,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3878,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1082,(R Z4972 u112 112),Z1082,Z1082⟩,⟨Z1966,Z6218,Z1966,Z1966⟩,⟨(R u120 Z2897 120),Z7647,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4218,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1221 120),(R Z5246 u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6491 u64 64),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3097⟩,⟨⟨Z657,(R Z4646 u109 109),Z657,Z657⟩,⟨Z1514,(R Z5673 u112 112),Z1514,Z1514⟩,⟨(R u47 Z2416 47),Z6694,(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3412⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,⟨(R Z938 u27 27),(R (R Z4835 u78 78) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1822 4),Z6038,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R Z7136 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3984 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1110,(R Z5021 u109 109),Z1110,Z1110⟩,⟨Z2000,Z6274,Z2000,Z2000⟩,⟨(R u57 Z2916 57),Z7695,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z518 u27 27),Z4410,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1375 91),Z5312,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2237 u111 111),Z6538,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z707 16),Z4688,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1563,(R (R Z5725 u109 109) u112 112),Z1563,Z1563⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6769,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3775,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z982 4),(R (R Z4868 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z6106,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7261,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z328,(R Z4039 u78 78),Z328,Z328⟩,⟨Z1135,Z5049,Z1135,Z1135⟩,⟨(R Z2051 u56 56),Z6388,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u122 122),Z7792,(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4464 u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1419 u27 27),(R Z5567 u112 112),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R Z2293 u112 112),Z6588,(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R Z3263 u111 111)⟩,⟨⟨Z743,Z4732,Z743,Z743⟩,⟨Z1608,(R Z5797 u112 112),Z1608,Z1608⟩,⟨(R Z2611 u122 122),(R Z6855 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3601,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u16 Z779 16),(R Z4763 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1706,(R Z5851 u112 112),Z1706,Z1706⟩,⟨Z2680,(R Z6931 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z175,Z3858,Z175,Z175⟩,⟨(R u53 Z1038 53),(R Z4897 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,(R Z6168 u64 64),Z1942,Z1942⟩,⟨(R u117 Z2844 117),Z7527,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4146,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1182,(R Z5171 u109 109),Z1182,Z1182⟩,⟨(R u106 Z2163 106),Z6458,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z637,Z4552,Z637,Z637⟩,⟨(R Z1495 u89 89),(R (R Z5631 u96 96) u109 109),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u47 Z2404 47),(R Z6652 u64 64),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,(R Z4817 u78 78),Z887,Z887⟩,⟨Z1788,Z5998,Z1788,Z1788⟩,⟨(R u53 Z2725 53),Z7062,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z248,Z3882,Z248,Z248⟩,⟨Z1093,(R Z4982 u96 96),Z1093,Z1093⟩,⟨Z1972,(R Z6232 u64 64),Z1972,Z1972⟩,⟨(R u120 Z2902 120),Z7656,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z440,Z4230,Z440,Z440⟩,⟨(R u57 Z1254 57),(R Z5278 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u47 Z2194 47),Z6502,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R Z3101 u122 122)⟩,⟨⟨Z662,(R Z4652 u112 112),Z662,Z662⟩,⟨(R Z1526 u26 26),(R Z5687 u112 112),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u47 Z2420 47),(R Z6710 u64 64),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3729,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z945 91),(R (R Z4841 u78 78) u109 109),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1831 4),Z6058,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),Z7159,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z302,(R (R Z4000 u78 78) u96 96),Z302,Z302⟩,⟨Z1116,Z5028,Z1116,Z1116⟩,⟨Z2010,Z6286,Z2010,Z2010⟩,⟨(R u57 Z2920 57),(R Z7729 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4438 u96 96) u109 109),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1386 91),(R Z5515 u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2241 u111 111),Z6548,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3200⟩,⟨⟨(R u16 Z711 16),Z4692,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R Z1574 u27 27),(R Z5735 u112 112),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6805 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z989 4),(R Z4875 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1865,Z6124,Z1865,Z1865⟩,⟨(R u117 Z2786 117),Z7339,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z333,(R Z4048 u78 78),Z333,Z333⟩,⟨Z1158,(R Z5066 u112 112),Z1158,Z1158⟩,⟨(R Z2056 u56 56),Z6402,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2999,Z7833,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),(R Z4468 u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5575,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2350,Z6602,Z2350,Z2350⟩,(R u120 Z3301 120)⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4742 u78 78),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u16 Z1614 16),Z5806,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2635,Z6870,Z2635,Z2635⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z783 16),(R (R Z4771 u78 78) u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1735,Z5867,Z1735,Z1735⟩,⟨(R Z2692 u56 56),(R Z7000 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u1 Z193 1),Z3862,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u117 Z1059 117),Z4926,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1952,Z6186,Z1952,Z1952⟩,⟨(R u117 Z2848 117),(R Z7587 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4166,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R Z5177 u112 112),Z1203,Z1203⟩,⟨(R u106 Z2169 106),Z6472,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4604,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1499 u89 89),(R (R Z5637 u96 96) u112 112),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u47 Z2408 47),Z6660,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3671,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u90 Z895 90),(R Z4824 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1803,Z6012,Z1803,Z1803⟩,⟨(R u53 Z2736 53),Z7091,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z254,Z3886,Z254,Z254⟩,⟨Z1100,(R Z4989 u96 96),Z1100,Z1100⟩,⟨Z1976,Z6250,Z1976,Z1976⟩,⟨(R u120 Z2906 120),(R Z7672 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4250,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u90 Z1331 90),(R Z5293 u112 112),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2217,Z6514,Z2217,Z2217⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u16 Z666 16),(R Z4668 u112 112),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R u90 Z1544 90),(R Z5692 u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u47 (R u16 Z2458 16) 47),Z6736,(R u47 (R u16 Z2458 16) 47),(R u47 (R u16 Z2458 16) 47)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3738,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z958 91),(R Z4846 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1837 4),Z6078,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2758 53),Z7179,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z309,(R (R Z4023 u78 78) u112 112),Z309,Z309⟩,⟨Z1123,(R Z5035 u109 109),Z1123,Z1123⟩,⟨(R Z2024 u111 111),Z6358,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2928 57),(R Z7753 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z541,(R Z4446 u96 96),Z541,Z541⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5525 u112 112),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2267,Z6556,Z2267,Z2267⟩,(R Z3209 u122 122)⟩,⟨⟨(R u47 (R u16 Z715 16) 47),Z4706,(R u47 (R u16 Z715 16) 47),(R u47 (R u16 Z715 16) 47)⟩,⟨Z1593,Z5751,Z1593,Z1593⟩,⟨Z2581,Z6825,Z2581,Z2581⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3799,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),(R (R Z4881 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),Z6134,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,(R Z7361 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),Z4088,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1163,Z5113,Z1163,Z1163⟩,⟨(R u120 Z2062 120),Z6414,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z587 68),Z4490,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,(R (R Z5591 u96 96) u112 112),Z1447,Z1447⟩,⟨Z2357,Z6614,Z2357,Z2357⟩,Z3321⟩,⟨⟨(R u16 Z761 16),(R Z4746 u78 78),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R u16 Z1623 16),(R (R Z5818 u109 109) u112 112),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2649,Z6879,Z2649,Z2649⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R (R Z4776 u78 78) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1749 106),Z5962,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u120 Z2703 120),(R Z7030 u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),Z4936,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1961,Z6206,Z1961,Z1961⟩,⟨(R u120 Z2893 120),Z7638,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4198,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1208 u56 56),Z5191,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u106 Z2177 106),Z6480,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3086⟩,⟨⟨(R u16 Z653 16),(R (R Z4624 u109 109) u112 112),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1504,(R Z5646 u96 96),Z1504,Z1504⟩,⟨(R u47 Z2412 47),Z6674,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3689,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u90 Z908 90),(R (R (R Z4830 u78 78) u96 96) u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1815,(R Z6026 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R Z7117 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z270,(R Z3974 u78 78),Z270,Z270⟩,⟨Z1104,(R Z5005 u112 112),Z1104,Z1104⟩,⟨Z1984,Z6262,Z1984,Z1984⟩,⟨(R u120 Z2910 120),(R Z7684 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z493,Z4378,Z493,Z493⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z5298,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z2225,Z6526,Z2225,Z2225⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z671,Z4674,Z671,Z671⟩,⟨Z1556,(R Z5717 u109 109),Z1556,Z1556⟩,⟨(R u16 Z2467 16),(R Z6747 u64 64),(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3749,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z973 4),(R (R Z4851 u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z6094,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2762 53),(R Z7237 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z321,(R Z4028 u78 78),Z321,Z321⟩,⟨Z1127,(R Z5040 u112 112),Z1127,Z1127⟩,⟨(R Z2028 u111 111),Z6374,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2937 121),(R Z7762 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4457 u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1412,(R (R Z5559 u109 109) u112 112),Z1412,Z1412⟩,⟨(R u106 Z2272 106),(R Z6568 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u47 Z721 47),Z4726,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u91 Z1597 91),(R Z5791 u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2602,Z6839,Z2602,Z2602⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3806,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),(R (R Z4886 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),Z6146,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),Z7379,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4096 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1174,(R Z5125 u96 96),Z1174,Z1174⟩,⟨(R Z2078 u112 112),Z6430,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z3027 121)⟩,⟨⟨Z602,Z4510,Z602,Z602⟩,⟨Z1469,(R (R Z5601 u96 96) u112 112),Z1469,Z1469⟩,⟨Z2364,(R Z6628 u64 64),Z2364,Z2364⟩,Z3337⟩,⟨⟨(R u16 Z768 16),(R Z4751 u78 78),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u1 Z1666 1),(R Z5823 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2662,Z6905,Z2662,Z2662⟩,Z3586⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32980 ok32980)
