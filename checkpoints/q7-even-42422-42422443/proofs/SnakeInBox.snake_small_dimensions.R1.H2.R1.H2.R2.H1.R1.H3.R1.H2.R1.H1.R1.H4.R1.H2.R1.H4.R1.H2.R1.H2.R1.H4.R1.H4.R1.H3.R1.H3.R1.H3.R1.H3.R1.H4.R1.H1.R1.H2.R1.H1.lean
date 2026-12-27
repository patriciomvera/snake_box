import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s39164 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 1130525563401519142) (lf 90117)) (node (lf 100617059377319) (lf 918836583665713157) (lf 990882088041611286) (lf 100617059377319)) (node (lf 121510062301387) (lf 1117015860944044060) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407143297191) (lf 1117004865827668044) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646761) (lf 3178841) (lf 1022439175700070488) (lf 1646761)) (node (lf 792729753094504590) (lf 1035941172919189582) (lf 990900780007997466) (lf 792729753094504590)) (node (lf 14027448465) (lf 1035951066443415596) (lf 14027448465) (lf 14027448465)) (node (lf 16980484325) (lf 1135026961187029076) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 3277185) (lf 990888684440387596) (lf 10134659219)) (node (lf 1405189058262794264) (lf 1144034161180262490) (lf 990895283926171696) (lf 1405189058262794264)) (node (lf 123709622509769) (lf 9150593962542034059310) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131093) (lf 9372081021903331885156) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537051025429) (lf 126452763508780) (lf 990900779202691086) (lf 33537051025429)) (node (lf 98531217821732469624815622) (lf 981880382318559260) (lf 990910678565584966) (lf 98531217821732469624815622)) (node (lf 14967070935) (lf 9371972910223507357750) (lf 14967070935) (lf 14967070935)) (node (lf 1139548160517701820) (lf 1130500273559961622) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597575) (lf 3178801) (lf 138001997414456) (lf 1597575)) (node (lf 7046766631) (lf 1026922976333217797) (lf 846759197478977558) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 1008901980485435436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712016103) (lf 9150611993433217990732) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 3375461) (lf 666609714423037964) (lf 7453250302387237781643)) (node (lf 1450129) (lf 123154362794068) (lf 846764695037116448) (lf 1450129)) (node (lf 14430134467) (lf 819750795330633774) (lf 14430134467) (lf 14430134467)) (node (lf 16040911023) (lf 8265123247394833252438) (lf 16040911023) (lf 16040911023))) (node (node (lf 83572884127876) (lf 102263641554972) (lf 999876089398935564) (lf 83572884127876)) (node (lf 1126002723126591642) (lf 1117018059967332357) (lf 122052099424312) (lf 1126002723126591642)) (node (lf 12765696389844702937114) (lf 8043618185729653817398) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8523800663) (lf 124803965501452) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111055) (lf 927837185984806917) (lf 990876590349172756) (lf 10403111055)) (node (lf 5973286983) (lf 918836583665713180) (lf 5973286983) (lf 5973286983)) (node (lf 6510288977) (lf 8265069188806141919290) (lf 6510288977) (lf 6510288977)) (node (lf 211114689265760) (lf 1022413882771505178) (lf 211114689265760) (lf 211114689265760)))) (node (node (node (lf 122887) (lf 3522875) (lf 124807723647038) (lf 122887)) (node (lf 11745452195) (lf 112155823800325) (lf 8560289131788860375062) (lf 11745452195)) (node (lf 122609573945547) (lf 1035930175722176556) (lf 122609573945547) (lf 122609573945547)) (node (lf 909411) (lf 8043744299713359953998) (lf 909411) (lf 909411))) (node (node (lf 13892722831) (lf 3457387) (lf 5903651734897633214476) (lf 13892722831)) (node (lf 12685041813) (lf 981902372551442437) (lf 7305658340891777351716) (lf 12685041813)) (node (lf 65426915254295) (lf 9150422825756193669166) (lf 65426915254295) (lf 65426915254295)) (node (lf 129757943038128) (lf 9371981935014948159574) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 3825410071) (lf 136347495137287) (lf 990873291411587086) (lf 3825410071)) (node (lf 12685025441) (lf 1144040758250029158) (lf 120958896029756) (lf 12685025441)) (node (lf 139103322218715) (lf 927841584434233398) (lf 139103322218715) (lf 139103322218715)) (node (lf 2039929) (lf 1022408384407977998) (lf 2039929) (lf 2039929))) (node (node (lf 10625756950164750401552) (lf 1144009971319816197) (lf 792714902438805524) (lf 10625756950164750401552)) (node (lf 15638077641) (lf 1117004865827602460) (lf 15638077641) (lf 15638077641)) (node (lf 1013431976714764448) (lf 9150548933142830039098) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293449) (lf 124805307678752) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598057) (lf 3490125) (lf 1022439174357893188) (lf 598057)) (node (lf 34637904994343) (lf 1135019265344110668) (lf 7969786158045244817434) (lf 34637904994343)) (node (lf 8781650092566125265038) (lf 123151745450028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859787) (lf 9150611994532729618510) (lf 1859787) (lf 1859787))) (node (node (lf 9731956877) (lf 3219847) (lf 7674566187574735667212) (lf 9731956877)) (node (lf 34638307581975) (lf 1135024762768031830) (lf 936839987327336486) (lf 34638307581975)) (node (lf 135804653068439) (lf 1008901980485746734) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007251) (lf 9372081016405773746266) (lf 2007251) (lf 2007251))) (node (node (lf 32437539397643) (lf 112155286667269) (lf 6936723447322287325198) (lf 32437539397643)) (node (lf 55531042054213) (lf 112155286667292) (lf 999913472794427454) (lf 55531042054213)) (node (lf 52232909938767) (lf 9150548930943806783542) (lf 52232909938767) (lf 52232909938767)) (node (lf 136905574121688) (lf 1022401787740766228) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 55528357404707) (lf 981884783251111990) (lf 8191246162823429537812) (lf 55528357404707)) (node (lf 14698537163) (lf 136347495596060) (lf 14698537163) (lf 14698537163)) (node (lf 107598678076773038304280612) (lf 9371972912422530613306) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 124805576065060) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 1022424879364341808) (lf 155659)) (node (lf 127005338427555) (lf 927843786745823290) (lf 7674593214670058078230) (lf 127005338427555)) (node (lf 121510062301381) (lf 1135032458745249820) (lf 121510062301381) (lf 121510062301381)) (node (lf 8781695141208057757862) (lf 8265105227498765598796) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812045835) (lf 3359067) (lf 127558584336488) (lf 1812045835)) (node (lf 1071953480082833550) (lf 1135020364117164037) (lf 990910675612794906) (lf 1071953480082833550)) (node (lf 14027432081) (lf 1035953265466703916) (lf 14027432081) (lf 14027432081)) (node (lf 8523735143) (lf 1117015860944044116) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403111059) (lf 119855827861509) (lf 972854491232010252) (lf 10403111059)) (node (lf 33539064487963) (lf 1035951068658057312) (lf 999895880608235568) (lf 33539064487963)) (node (lf 136903762043033) (lf 9150611976940543574062) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980582645) (lf 9372081032898448162936) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477261) (lf 138546786959365) (lf 5903633724897170210836) (lf 33537319477261)) (node (lf 118211393151171) (lf 1116988373152940060) (lf 990910679236673616) (lf 118211393151171)) (node (lf 140202699579599) (lf 9298276005921082507318) (lf 140202699579599) (lf 140202699579599)) (node (lf 8523604031) (lf 137998776123414) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1335443) (lf 3408183) (lf 15235514424) (lf 1335443)) (node (lf 3825606697) (lf 1035930177937129530) (lf 120956345892886) (lf 3825606697)) (node (lf 44535523139599) (lf 1144009971319816236) (lf 44535523139599) (lf 44535523139599)) (node (lf 16712016101) (lf 9371981929517390020684) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217707533) (lf 3539301) (lf 7674512144379207122956) (lf 42334217707533)) (node (lf 3959840803) (lf 126452763508820) (lf 120957016981536) (lf 3959840803)) (node (lf 46734814781461) (lf 8412535048407959912494) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040927441) (lf 9371927891819419615318) (lf 16040927441) (lf 16040927441))) (node (node (lf 10256777027746147745798) (lf 113258757996572) (lf 7969876222341210996748) (lf 10256777027746147745798)) (node (lf 68723570860061) (lf 1135032459349426276) (lf 972886377069330488) (lf 68723570860061)) (node (lf 122610379350219) (lf 9150422830154240180278) (lf 122610379350219) (lf 122610379350219)) (node (lf 7986667575) (lf 1022435872064864268) (lf 7986667575) (lf 7986667575))) (node (node (lf 87971266216078) (lf 981880382318559237) (lf 720657307998093332) (lf 87971266216078)) (node (lf 7047028805) (lf 981886979388424220) (lf 7047028805) (lf 7047028805)) (node (lf 12986944728738332016672) (lf 9371873833230728282170) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293443) (lf 1022431474957811738) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1171591) (lf 3547567) (lf 124809065988158) (lf 1171591)) (node (lf 12550758539) (lf 981896874993221637) (lf 720660606935629850) (lf 12550758539)) (node (lf 122609573945487) (lf 963882476215304236) (lf 122609573945487) (lf 122609573945487)) (node (lf 811051) (lf 9150548944137946316878) (lf 811051) (lf 811051))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 693631312589963276) (lf 7600842263877932630150)) (node (lf 134153036513428) (lf 1008923973201428566) (lf 8191201135623248773156) (lf 134153036513428)) (node (lf 103367511432038939215151126) (lf 7896125293534955274286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958515) (lf 8412724223781565628506) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 138547525812252) (lf 990874390923231246) (lf 5972893717)) (node (lf 1441952) (lf 1135043454599921784) (lf 990906279847919676) (lf 1441952)) (node (lf 123160135155916) (lf 8412643139197063512118) (lf 123160135155916) (lf 123160135155916)) (node (lf 8121032793) (lf 137998239203342) (lf 8121032793) (lf 8121032793))) (node (node (lf 15100813457) (lf 837769595309211702) (lf 81368021663764) (lf 15100813457)) (node (lf 5302231115) (lf 963883575726948380) (lf 5302231115) (lf 5302231115)) (node (lf 1859683) (lf 8486484160886587736122) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 1022425977802244128) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253511) (lf 3244369) (lf 1022435875957178438) (lf 1253511)) (node (lf 34637770711055) (lf 113255335444485) (lf 84666556547098) (lf 34637770711055)) (node (lf 44535523155985) (lf 139646433132588) (lf 44535523155985) (lf 44535523155985)) (node (lf 1663147) (lf 9298194954321929224270) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 3441021) (lf 8560009903114404757516) (lf 10805715085)) (node (lf 135801968320663) (lf 1008926172224684122) (lf 990895283255083046) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1135002771931168814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 9371972933313251541088) (lf 2023635) (lf 2023635))) (node (node (lf 10404368996933625331722) (lf 8926167084) (lf 990888684574605326) (lf 10404368996933625331722)) (node (lf 112713432342723) (lf 119852807585820) (lf 122060555403326) (lf 112713432342723)) (node (lf 12913153249393756520526) (lf 8412697182392592056374) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 1007707) (lf 1022420479438716948) (lf 1007707) (lf 1007707))) (node (node (lf 11342749859) (lf 1026920777309929477) (lf 999920073488187412) (lf 11342749859)) (node (lf 8043708269824413548682) (lf 1008923970718318620) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108474179749) (lf 9298276008120105762874) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440925) (lf 1044959919126413348) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 1022435874480783408) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 963872580610506757) (lf 8191147084731138834454) (lf 8486285992611741450374)) (node (lf 130306155323533) (lf 1144040757645852700) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500755045) (lf 9371909871923351961676) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3490139) (lf 6493893502061884063756) (lf 10403029131)) (node (lf 26941189365777) (lf 1144027563976278094) (lf 8560289133987883630618) (lf 26941189365777)) (node (lf 1728595) (lf 1117019159478976556) (lf 1728595) (lf 1728595)) (node (lf 8523735087) (lf 1135032458745249876) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161240211) (lf 138547525812229) (lf 7231970430594467725324) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 1135030260326170720) (lf 8191327243009885143088) (lf 94905178124558541550600218)) (node (lf 1008925627905540248) (lf 9298194936729743179822) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072821) (lf 1022399588180606988) (lf 2072821) (lf 2072821))) (node (node (lf 10478020865789331144716) (lf 139646903238700) (lf 990874391325884436) (lf 10478020865789331144716)) (node (lf 7896134315035445444742) (lf 927841584031383580) (lf 1044957174105440350) (lf 7896134315035445444742)) (node (lf 9371954918371161194702) (lf 7896125300132025040954) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140204511772910) (lf 1022431474689376278) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 106501) (lf 3227961) (lf 124807186726972) (lf 106501)) (node (lf 15637749927) (lf 1135009369000722437) (lf 7969885235038023893014) (lf 15637749927)) (node (lf 61028331806735) (lf 1026920777309929516) (lf 61028331806735) (lf 61028331806735)) (node (lf 16712016073) (lf 963883575726997582) (lf 16712016073) (lf 16712016073))) (node (node (lf 79174300680324) (lf 3457383) (lf 5903633720499123699724) (lf 79174300680324)) (node (lf 1466531) (lf 136348502523988) (lf 7969930276531855818784) (lf 1466531)) (node (lf 12544308436063486623764) (lf 9371765740242601426990) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 15906709681) (lf 9298167937122211463254) (lf 15906709681) (lf 15906709681))) (node (node (lf 14429659287) (lf 119855827861532) (lf 990910674673270796) (lf 14429659287)) (node (lf 16980091067) (lf 1144039658738401380) (lf 999917870841004088) (lf 16980091067)) (node (lf 122610245066907) (lf 918834385179476022) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130743) (lf 1022439170599796748) (lf 16712130743) (lf 16712130743))) (node (node (lf 122056529330318) (lf 1026916381478387758) (lf 7674566191972782178324) (lf 122056529330318)) (node (lf 13490512069) (lf 1116994970222805020) (lf 13490512069) (lf 13490512069)) (node (lf 123710025179345) (lf 1026922976333430842) (lf 123710025179345) (lf 123710025179345)) (node (lf 3482023) (lf 1130525562596212762) (lf 3482023) (lf 3482023)))) (node (node (node (lf 139271) (lf 3162439) (lf 124809468690494) (lf 139271)) (node (lf 33538393350181) (lf 1008918475777507404) (lf 8191075029336124031002) (lf 33538393350181)) (node (lf 122609439694991) (lf 1135019264605519916) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941731) (lf 9150566958536455831630) (lf 1941731) (lf 1941731))) (node (node (lf 3288473615) (lf 3473779) (lf 8191048000041778364428) (lf 3288473615)) (node (lf 1499191) (lf 1026938371845161046) (lf 7969876235535350530084) (lf 1499191)) (node (lf 119311441748119) (lf 927837186387722286) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007699) (lf 9371954915616207143002) (lf 1007699) (lf 1007699))) (node (node (lf 10268893333) (lf 139647037456412) (lf 6493947546356924235790) (lf 10268893333)) (node (lf 13624713411) (lf 1144050653854679160) (lf 891820483057057854) (lf 13624713411)) (node (lf 138553499295948) (lf 963870381587464246) (lf 138553499295948) (lf 138553499295948)) (node (lf 113643491687329514818043960) (lf 1130512367651176462) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1335331) (lf 927841587722567734) (lf 846758097967349780) (lf 1335331)) (node (lf 5302214723) (lf 1117005965339246620) (lf 5302214723) (lf 5302214723)) (node (lf 811043) (lf 8412724206189379584058) (lf 811043) (lf 811043)) (node (lf 3195157) (lf 124809335013408) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253509) (lf 3424597) (lf 1130525565549002822) (lf 1253509)) (node (lf 91277957943850287122137102) (lf 963883579015348302) (lf 120956614279194) (lf 91277957943850287122137102)) (node (lf 12396644407632368042000) (lf 1135024762163740716) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7315693645) (lf 9372081009808703979598) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 3359103) (lf 990882087370522636) (lf 14027071633)) (node (lf 1107986125593821334) (lf 1026940570868416602) (lf 120957419634726) (lf 1107986125593821334)) (node (lf 53332287348821) (lf 9150548926545760272430) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056371) (lf 9298276029010826690656) (lf 2056371) (lf 2056371))) (node (node (lf 12550627467) (lf 123151745122309) (lf 990895281644470286) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 138546786959388) (lf 990900782826569796) (lf 8412634141899923931268)) (node (lf 15101321435) (lf 8412724203990356328502) (lf 15101321435) (lf 15101321435)) (node (lf 2056411) (lf 124809334915092) (lf 2056411) (lf 2056411))) (node (node (lf 1368103) (lf 1035927978913873974) (lf 693636810148102166) (lf 1368103)) (node (lf 44535388872717) (lf 1135024762163740700) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003056068993060733092) (lf 8265069198701746569292) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178785) (lf 1022424878693253158) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 1130525564072607792) (lf 1597573)) (node (lf 1384489) (lf 981886982408585274) (lf 936831191234314262) (lf 1384489)) (node (lf 8707854109071898132676) (lf 819750793317302316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282196222757367775272) (lf 9371927886321861476428) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11476787339) (lf 3408225) (lf 990869992742436876) (lf 11476787339)) (node (lf 11879702697) (lf 119852807913477) (lf 990883188224344096) (lf 11879702697)) (node (lf 5704933395) (lf 1144050653250650156) (lf 5704933395) (lf 5704933395)) (node (lf 1958095) (lf 1144040757645852756) (lf 1958095) (lf 1958095))) (node (node (lf 46731190542357) (lf 95666571690012) (lf 882782497342472204) (lf 46731190542357)) (node (lf 1126003273486450858) (lf 1144037459110920199) (lf 107756703432760) (lf 1126003273486450858)) (node (lf 1117015867454455960) (lf 9372080992216517935150) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121147495) (lf 1022408384273760268) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966595739) (lf 819750798753185838) (lf 6936669407425293664276) (lf 14966595739)) (node (lf 8486466157489704943750) (lf 1035927976698888220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332690018337) (lf 9298077849736501100602) (lf 53332690018337) (lf 53332690018337)) (node (lf 8523849849) (lf 1022439171270885398) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1155205) (lf 3391803) (lf 120958896332860) (lf 1155205)) (node (lf 1400875) (lf 1144016568860000314) (lf 8191291199919214952470) (lf 1400875)) (node (lf 52232104501263) (lf 927843783054671916) (lf 52232104501263) (lf 52232104501263)) (node (lf 893027) (lf 1035941170838667342) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3342697) (lf 7674521151578461880332) (lf 1171471)) (node (lf 12282388627) (lf 138547525812308) (lf 8191327234213792120864) (lf 12282388627)) (node (lf 1761367) (lf 8043618181331607306286) (lf 1761367) (lf 1761367)) (node (lf 130857723297968) (lf 9298185951520720978006) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 7896026202252887867526) (lf 126450682527749) (lf 6124985643284297842702) (lf 7896026202252887867526)) (node (lf 69823216705583) (lf 1135033558861054054) (lf 882808885621538876) (lf 69823216705583)) (node (lf 9224371956933029609626) (lf 8486421108292781178934) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 1022399588314824718) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297054836503805968) (lf 1116988374025961518) (lf 8560009907512451268628) (lf 1297054836503805968)) (node (lf 14027399365) (lf 963882476215304220) (lf 14027399365) (lf 14027399365)) (node (lf 123709890961569) (lf 1144016568389894202) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 124805307629600) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598021) (lf 3342663) (lf 1022431477776384068) (lf 598021)) (node (lf 90673421184014633310388236) (lf 1117004866700378188) (lf 747682204297248794) (lf 90673421184014633310388236)) (node (lf 8781650092566125297862) (lf 1026933971449659436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958115) (lf 9150593980134220103758) (lf 1958115) (lf 1958115))) (node (node (lf 5435957261) (lf 3424633) (lf 720652909951582220) (lf 5435957261)) (node (lf 34638441930775) (lf 1117010363385823237) (lf 6936768496512700645414) (lf 34638441930775)) (node (lf 119311441649815) (lf 9298086850338686091310) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 9298194960918998990938) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877013) (lf 100064484048940) (lf 6493974567954688507918) (lf 14563877013)) (node (lf 8338874188302428700867) (lf 1144052852877934716) (lf 120959567183934) (lf 8338874188302428700867)) (node (lf 69825498701915) (lf 1144014369366638646) (lf 69825498701915) (lf 69825498701915)) (node (lf 136905708437736) (lf 138003474399246) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11476967587) (lf 963870381587218437) (lf 999880487445446676) (lf 11476967587)) (node (lf 13758980291) (lf 119852807913500) (lf 13758980291) (lf 13758980291)) (node (lf 1859747) (lf 9371954898024021098554) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 1130525562998865952) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3408215) (lf 1022439175163199568) (lf 1384593)) (node (lf 97318524477583) (lf 1008919575289135182) (lf 972862187813453850) (lf 97318524477583)) (node (lf 123709085573321) (lf 1117012562409111596) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315497005) (lf 1135024762163740756) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 3473791) (lf 7969741114352389636108) (lf 1812111379)) (node (lf 66524279136281) (lf 1135026961187028997) (lf 990906278371524646) (lf 66524279136281)) (node (lf 53332287348761) (lf 9150566940944269787182) (lf 53332287348761) (lf 53332287348761)) (node (lf 9224480056518695862450) (lf 9298194966416557129828) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236565) (lf 125353251864620) (lf 7305793436785970806798) (lf 18143888236565)) (node (lf 1630279) (lf 918829986595848220) (lf 8191327254005001420868) (lf 1630279)) (node (lf 15101321423) (lf 9371954895824997842998) (lf 15101321423) (lf 15101321423)) (node (lf 14020088513050675347516) (lf 1022407285433204758) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811120682653817520134) (lf 1135007170581987382) (lf 6125039690877872898070) (lf 88859811120682653817520134)) (node (lf 12249124497688531386380) (lf 1135026961187029020) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 108203214782563847118798918) (lf 963882476215369804) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326241) (lf 1130517866820010022) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 1044959919260631078) (lf 155653)) (node (lf 127005338443943) (lf 918836587491065914) (lf 8191093041535610290198) (lf 127005338443943)) (node (lf 114912724082829) (lf 1135030259721961500) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805189808295) (lf 1135019264605585484) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7379454317793767374980) (lf 3227993) (lf 1044959922616074328) (lf 7379454317793767374980)) (node (lf 1071953480082866342) (lf 1117005965339246597) (lf 8191246166121964421146) (lf 1071953480082866342)) (node (lf 123709085556937) (lf 1117015860944044076) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906676941) (lf 1144034160575987796) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 3342721) (lf 846753699786588172) (lf 10403094675)) (node (lf 1531963) (lf 1026943869269082208) (lf 8191201142220318539824) (lf 1531963)) (node (lf 136904298930391) (lf 9298167915131978907694) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389566565) (lf 9298276032309361573990) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025421) (lf 136347495268357) (lf 990906276760911886) (lf 33537051025421)) (node (lf 118211393167559) (lf 1008901980485435420) (lf 8191327255104513048646) (lf 118211393167559)) (node (lf 140202699612367) (lf 9150620988537844842550) (lf 140202699612367) (lf 140202699612367)) (node (lf 2089087) (lf 124804636540950) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3244337) (lf 124808529051704) (lf 1204363)) (node (lf 3288670245) (lf 1026922978548154426) (lf 990895282181341206) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 1026916379263352876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638257865) (lf 9298185946023162839116) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 3424613) (lf 6936642381429482881036) (lf 1155085)) (node (lf 1466419) (lf 125351037140997) (lf 990895282852429856) (lf 1466419)) (node (lf 14430134419) (lf 7896026214343152943150) (lf 14430134419) (lf 14430134419)) (node (lf 17114718415) (lf 8412697199984778100822) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237015) (lf 112155286536197) (lf 1044912086343729164) (lf 1237015)) (node (lf 1548349) (lf 1117018060839911524) (lf 936856480001851448) (lf 1548349)) (node (lf 12765696388194831515674) (lf 8264979114614571089974) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523800631) (lf 1022424876948422668) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966546583) (lf 927837189810274350) (lf 8191048004439824875540) (lf 14966546583)) (node (lf 7047028807) (lf 927843783054671900) (lf 7047028807) (lf 7047028807)) (node (lf 53332287299617) (lf 8486430117691059191866) (lf 53332287299617) (lf 53332287299617)) (node (lf 211114555015264) (lf 1022420479841370138) (lf 211114555015264) (lf 211114555015264)))) (node (node (node (lf 188423) (lf 3162431) (lf 124808529051710) (lf 188423)) (node (lf 12550791339) (lf 112159112200268) (lf 6125039693076896153626) (lf 12550791339)) (node (lf 114912858300559) (lf 1116994970222805036) (lf 114912858300559) (lf 114912858300559)) (node (lf 909387) (lf 8265105228598277226574) (lf 909387) (lf 909387))) (node (node (lf 11745222795) (lf 3506539) (lf 6125012663782550487052) (lf 11745222795)) (node (lf 12684927125) (lf 981902375437156438) (lf 990888686051000356) (lf 12684927125)) (node (lf 52232641470535) (lf 9297996778346138517550) (lf 52232641470535) (lf 52232641470535)) (node (lf 974965) (lf 9298276023513268551766) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 136348502523932) (lf 8191020979543525720078) (lf 5972893719)) (node (lf 1540272) (lf 1135043453861691397) (lf 999902477678002236) (lf 1540272)) (node (lf 139103053766861) (lf 7896134305132256542774) (lf 139103053766861) (lf 139103053766861)) (node (lf 8121147497) (lf 1130494775464869902) (lf 8121147497) (lf 8121147497))) (node (node (lf 1319065) (lf 1144009971790233646) (lf 7969786154746709934100) (lf 1319065)) (node (lf 15638143177) (lf 1135019264605519900) (lf 15638143177) (lf 15638143177)) (node (lf 1013431976714698912) (lf 9298122885732774887482) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326217) (lf 137999447212064) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014184452) (lf 3440975) (lf 1130525565414785092) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 1144026463994478597) (lf 990888685379911706) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 125351037141036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859755) (lf 9298185947122674466894) (lf 1859755) (lf 1859755))) (node (node (lf 10805715087) (lf 3375485) (lf 7969714092754625363980) (lf 10805715087)) (node (lf 93696104730989123407855654) (lf 1135024762902249558) (lf 972868784883171366) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 1026916379263664174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007219) (lf 8486529217773582450784) (lf 2007219) (lf 2007219))) (node (node (lf 50031738724379) (lf 112155286667271) (lf 990883187016384526) (lf 50031738724379)) (node (lf 55531042086981) (lf 113254932512796) (lf 120960775290942) (lf 55531042086981)) (node (lf 69825364451415) (lf 9298122883533751631926) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056315) (lf 1022405086275698708) (lf 2056315) (lf 2056315))) (node (node (lf 55528357437477) (lf 981884783385329718) (lf 990906277163565076) (lf 55528357437477)) (node (lf 13893197963) (lf 138546787287068) (lf 13893197963) (lf 13893197963)) (node (lf 107598382910851810972958756) (lf 9150620990736868098106) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244315) (lf 1022424878559035428) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286731) (lf 3375405) (lf 1022425978875985968) (lf 286731)) (node (lf 127005875298467) (lf 927843786880041018) (lf 990883187553255446) (lf 127005875298467)) (node (lf 130306155323589) (lf 1144039658134208540) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076843046387410583718) (lf 8486466156383682871372) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812062219) (lf 3391835) (lf 1044959923018727518) (lf 1812062219)) (node (lf 1071952929991475342) (lf 1135020364721520718) (lf 8191327230915257237530) (lf 1071952929991475342)) (node (lf 15101206729) (lf 1117018059967332396) (lf 15101206729) (lf 15101206729)) (node (lf 7449927759) (lf 1135030259721961556) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 125353386082309) (lf 120955674755084) (lf 12013723795)) (node (lf 34638576115755) (lf 1117015861816655968) (lf 7969876242132420296752) (lf 34638576115755)) (node (lf 136904298930377) (lf 9298185929530488422446) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114405) (lf 124807724097604) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537050976269) (lf 138547391594540) (lf 6124994653782087483412) (lf 33537050976269)) (node (lf 127007486173379) (lf 1135002771930857500) (lf 8191327260602071187536) (lf 127007486173379)) (node (lf 14967038159) (lf 9372062982216054931510) (lf 14967038159) (lf 14967038159)) (node (lf 115457101795695841518534718) (lf 1022424877619511318) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3424567) (lf 16846127160) (lf 1597587)) (node (lf 7046897705) (lf 1116994970222804997) (lf 999881586957074454) (lf 7046897705)) (node (lf 52232238784583) (lf 837769590141796396) (lf 52232238784583) (lf 52232238784583)) (node (lf 15638241481) (lf 9298276018015710412876) (lf 15638241481) (lf 15638241481))) (node (node (lf 42334217805837) (lf 3359079) (lf 990873291277369356) (lf 42334217805837)) (node (lf 3959840787) (lf 136347495596037) (lf 999887084515213344) (lf 3959840787)) (node (lf 48933972254741) (lf 8486322024702932336686) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040927409) (lf 8412724221582542372950) (lf 16040927409) (lf 16040927409))) (node (node (lf 84023517546404981246148614) (lf 5637373957) (lf 990899679556829196) (lf 84023517546404981246148614)) (node (lf 68723570745373) (lf 1135032459483644004) (lf 999907975236206648) (lf 68723570745373)) (node (lf 122610379350171) (lf 9297996782744185028662) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114800375) (lf 120955675107340) (lf 17114800375) (lf 17114800375))) (node (node (lf 999887088542466190) (lf 981880385338818606) (lf 6936696429023057936404) (lf 999887088542466190)) (node (lf 5973352521) (lf 1008908577555300380) (lf 5973352521) (lf 5973352521)) (node (lf 123710025212121) (lf 963872580610719802) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326211) (lf 1022435873004388378) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1237127) (lf 3227973) (lf 14764761150) (lf 1237127)) (node (lf 837765199679471754) (lf 981896877879017548) (lf 7674566195271317061658) (lf 837765199679471754)) (node (lf 131405666967695) (lf 1008918473160097836) (lf 131405666967695) (lf 131405666967695)) (node (lf 614443) (lf 9298122896727891165262) (lf 614443) (lf 614443))) (node (node (lf 1187857) (lf 3359091) (lf 7674539165976971395084) (lf 1187857)) (node (lf 134152365310100) (lf 1008923973335646294) (lf 972867685371592740) (lf 134152365310100)) (node (lf 103367511405016791359471638) (lf 9150503890549486485550) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974947) (lf 8486511200076538052698) (lf 974947) (lf 974947))) (node (node (lf 3825475609) (lf 139646432673797) (lf 8191029986742780477454) (lf 3825475609)) (node (lf 12617908384) (lf 1144050653250650117) (lf 990910677894496316) (lf 12617908384)) (node (lf 138553499295962) (lf 9150512902146787754038) (lf 138553499295962) (lf 138553499295962)) (node (lf 8121032761) (lf 137998239252494) (lf 8121032761) (lf 8121032761))) (node (node (lf 1843361) (lf 918834388467810358) (lf 882786895388934164) (lf 1843361)) (node (lf 5167996995) (lf 981897974504865820) (lf 5167996995) (lf 5167996995)) (node (lf 827491) (lf 9150566947541339553850) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 1022431475360464928) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384583) (lf 3260753) (lf 124809335324742) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 113258623828046) (lf 882790193923817498) (lf 91277957943850287122169894)) (node (lf 53331750412361) (lf 1008923970718318636) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224444023323630321834) (lf 9371981930616901648462) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 3473789) (lf 7231862344203410636812) (lf 11879456909)) (node (lf 100617260679318) (lf 1008926172358901850) (lf 891803990382592038) (lf 100617260679318)) (node (lf 9076798002144061472918) (lf 1144009971320127534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023603) (lf 9150621011627589025888) (lf 2023603) (lf 2023603))) (node (node (lf 10404369013426299748362) (lf 117653515894789) (lf 8191147080333092323342) (lf 10404369013426299748362)) (node (lf 125907840311491) (lf 123151745122332) (lf 127558113624126) (lf 125907840311491)) (node (lf 123710025195735) (lf 9150566945342316298294) (lf 123710025195735) (lf 123710025195735)) (node (lf 1007675) (lf 124804502372372) (lf 1007675) (lf 1007675))) (node (node (lf 15369281699) (lf 1026920779524898870) (lf 5903651740395191353366) (lf 15369281699)) (node (lf 1679437) (lf 1026938369496236060) (lf 1679437) (lf 1679437)) (node (lf 9003074085041039229124) (lf 9372062984415078187066) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473693) (lf 124805710282790) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 124809335144496) (lf 1138821)) (node (lf 8486322021408760414342) (lf 963872583764852794) (lf 846759197344727062) (lf 8486322021408760414342)) (node (lf 121509793800333) (lf 1135043453861691420) (lf 121509793800333) (lf 121509793800333)) (node (lf 57731273498665) (lf 8265123241897275113548) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476770955) (lf 3539291) (lf 639588117061419020) (lf 11476770955)) (node (lf 1369121227842846736) (lf 1144027564110495822) (lf 990882088712699936) (lf 1369121227842846736)) (node (lf 5839167571) (lf 1135033558256893996) (lf 5839167571) (lf 5839167571)) (node (lf 7449731119) (lf 1144039658134208596) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 139647037456389) (lf 7674692288364302270476) (lf 7748434236364146507923)) (node (lf 94905178115550791936065562) (lf 1135030260460388448) (lf 999920075367235632) (lf 94905178115550791936065562)) (node (lf 1117015867454570648) (lf 9371981913024715604014) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2007269) (lf 1022401787203895308) (lf 2007269) (lf 2007269))) (node (node (lf 10478020867438799912972) (lf 139647037456428) (lf 5903651739295679725588) (lf 10478020867438799912972)) (node (lf 8486430125394151096454) (lf 963870381587218460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1843297) (lf 8265060181606887161914) (lf 1843297) (lf 1843297)) (node (lf 140204511772894) (lf 1022435872735952918) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 172037) (lf 3277113) (lf 1022424880169648188) (lf 172037)) (node (lf 11879653541) (lf 1135009369605242938) (lf 990900779739562006) (lf 11879653541)) (node (lf 52232104534087) (lf 1116992771199516716) (lf 52232104534087) (lf 52232104534087)) (node (lf 16712016041) (lf 981897974504915022) (lf 16712016041) (lf 16712016041))) (node (node (lf 918813498284261508) (lf 3506535) (lf 6051207673089068548108) (lf 918813498284261508)) (node (lf 1466515) (lf 138546787287045) (lf 990906277968871456) (lf 1466515)) (node (lf 102762974708232082422267924) (lf 7527109347266800336942) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 15906513073) (lf 9371954913417183887446) (lf 15906513073) (lf 15906513073))) (node (node (lf 12282159251) (lf 123154362794012) (lf 8191327223218675843084) (lf 12282159251)) (node (lf 2072765) (lf 1117019159478976517) (lf 122060555403320) (lf 2072765)) (node (lf 122610245001371) (lf 7896125297933001785398) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783975) (lf 1130525561656688652) (lf 17114783975) (lf 17114783975))) (node (node (lf 122056126677134) (lf 1026916381612605486) (lf 7969714097152671875092) (lf 122056126677134)) (node (lf 14027399367) (lf 1135009369000722460) (lf 14027399367) (lf 14027399367)) (node (lf 123710025179297) (lf 1035930175722389562) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 1022407286104293408) (lf 3514795) (lf 3514795)))) (node (node (node (lf 139269) (lf 3211591) (lf 138003608223806) (lf 139269)) (node (lf 26941055082509) (lf 1026932871938015239) (lf 8560009910810986151962) (lf 26941055082509)) (node (lf 122609439662223) (lf 1144026463994478636) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056429) (lf 9298140911126400680014) (lf 2056429) (lf 2056429))) (node (node (lf 5435957263) (lf 3506547) (lf 8559982881516640485388) (lf 5435957263)) (node (lf 34638441930803) (lf 1035945568885194757) (lf 990899681167441956) (lf 34638441930803)) (node (lf 122610110881991) (lf 7896134300734210031662) (lf 122610110881991) (lf 122610110881991)) (node (lf 811091) (lf 9150612001129799385178) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 95660598984709) (lf 693632412101591054) (lf 10805780631)) (node (lf 14161584323) (lf 1144052852273938437) (lf 120959432949822) (lf 14161584323)) (node (lf 1826911) (lf 1008906378532257846) (lf 1826911) (lf 1826911)) (node (lf 136905775456473) (lf 1022431474152505358) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2617548835) (lf 927841587856785462) (lf 990895282047123476) (lf 2617548835)) (node (lf 6107553867) (lf 1135020364117164060) (lf 6107553867) (lf 6107553867)) (node (lf 1876195) (lf 8486511182484352008250) (lf 1876195) (lf 1876195)) (node (lf 3227925) (lf 138003474546720) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384581) (lf 3473749) (lf 1044959921408114758) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 981897974504865797) (lf 999883785980280858) (lf 91277957943849737030778894)) (node (lf 123709085573325) (lf 1144031961552699436) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315693613) (lf 981902372551442516) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027202705) (lf 3383707) (lf 6936723446222775697420) (lf 14027202705)) (node (lf 135252212498582) (lf 1035947767908483077) (lf 999890383050096678) (lf 135252212498582)) (node (lf 66526426882133) (lf 9298122879135705120814) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 9372063005305799114848) (lf 1859795) (lf 1859795))) (node (node (lf 14698111115) (lf 123154228576300) (lf 972855590743687182) (lf 14698111115)) (node (lf 1026930679425286276) (lf 139646432804892) (lf 8191246189211708604484) (lf 1026930679425286276)) (node (lf 123710025162959) (lf 8486511180285328752694) (lf 123710025162959) (lf 123710025162959)) (node (lf 2056379) (lf 1022439171136667668) (lf 2056379) (lf 2056379))) (node (node (lf 30239724216359) (lf 1116992772072472630) (lf 7969687076654419230742) (lf 30239724216359)) (node (lf 12249124497688531386436) (lf 1144031961552699420) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9003074083391570215076) (lf 9150512914241415659596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 1022425978204897318) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 15234220088) (lf 1138823)) (node (lf 2751782949) (lf 1008908577555300357) (lf 972859988790149142) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 837765192095219756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282196222757233557544) (lf 9150593979034708475980) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 13624270987) (lf 3440993) (lf 5682263784414951669772) (lf 13624270987)) (node (lf 11879702673) (lf 119855693643860) (lf 990888685782564896) (lf 11879702673)) (node (lf 6107619411) (lf 1144052852273938476) (lf 6107619411) (lf 6107619411)) (node (lf 1958063) (lf 1135043453861691476) (lf 1958063) (lf 1958063))) (node (node (lf 10182728842672787832836) (lf 100064484048924) (lf 891789696731430924) (lf 10182728842672787832836)) (node (lf 1126003273486450842) (lf 1144037459715145824) (lf 114354578505784) (lf 1126003273486450842)) (node (lf 1794139) (lf 7527109351664846848054) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 1022413881831981068) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805764239) (lf 837765192095219717) (lf 693635710636474388) (lf 10805764239)) (node (lf 1646665) (lf 1116992771199516700) (lf 1646665) (lf 1646665)) (node (lf 6510338129) (lf 9371864826031473524794) (lf 6510338129) (lf 6510338129)) (node (lf 8523849825) (lf 1130525562327777302) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1220741) (lf 3440955) (lf 124809335242812) (lf 1220741)) (node (lf 3154485291) (lf 1144016568994218042) (lf 990910675344359446) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 981886979388424236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1007725) (lf 1117005965339295822) (lf 1007725) (lf 1007725))) (node (node (lf 9961448974183116652550) (lf 3359083) (lf 7969669056758351577100) (lf 9961448974183116652550)) (node (lf 12550824099) (lf 139646433132549) (lf 8560262115688654241824) (lf 12550824099)) (node (lf 52232775721031) (lf 8264979110216524578862) (lf 52232775721031) (lf 52232775721031)) (node (lf 1071986469257216176) (lf 9371972927815693402198) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1253401) (lf 126452897726492) (lf 666610814337318926) (lf 1253401)) (node (lf 69823216672815) (lf 1135033558995271782) (lf 891816085010497596) (lf 69823216672815)) (node (lf 9224362949183415074970) (lf 9150503894947532996662) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577781943) (lf 1130485979371716622) (lf 16577781943) (lf 16577781943))) (node (node (lf 1297089471455658008) (lf 1135002771930857477) (lf 747678905762365460) (lf 1297089471455658008)) (node (lf 14564270277) (lf 1008918473160097820) (lf 14564270277) (lf 14564270277)) (node (lf 123709890896033) (lf 8043744288718243676218) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 137999447162912) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204817) (lf 3375437) (lf 1022435875822960708) (lf 204817)) (node (lf 90673421238059478307651596) (lf 1117004866834595916) (lf 747682204699901978) (lf 90673421238059478307651596)) (node (lf 8191291231262545068174) (lf 1117005965339246636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056431) (lf 9298167932724164952142) (lf 2056431) (lf 2056431))) (node (node (lf 3288604689) (lf 3449251) (lf 6936696424625011425292) (lf 3288604689)) (node (lf 31339772698647) (lf 1117010364258517078) (lf 990888686185218086) (lf 31339772698647)) (node (lf 135804250415255) (lf 9371873826633658515502) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023669) (lf 9371981937213971415130) (lf 2023669) (lf 2023669))) (node (node (lf 14563942553) (lf 100064618266668) (lf 7674566188674247294990) (lf 14563942553)) (node (lf 1613893) (lf 95660598984732) (lf 999907975236206654) (lf 1613893)) (node (lf 53332690001999) (lf 8043744286519220420662) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905708437720) (lf 1022439170734014478) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 11476983971) (lf 963870384741597238) (lf 1044916484390240276) (lf 11476983971)) (node (lf 14698520779) (lf 123151745450012) (lf 14698520779) (lf 14698520779)) (node (lf 1876069) (lf 8486529196882861523002) (lf 1876069) (lf 1876069)) (node (lf 3227927) (lf 1044959918857977888) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646737) (lf 3424599) (lf 1044959922079203408) (lf 1646737)) (node (lf 131403519221927) (lf 1026933971449659397) (lf 120956614328346) (lf 131403519221927)) (node (lf 14027448521) (lf 1135026961187029036) (lf 14027448521) (lf 14027448521)) (node (lf 1941733) (lf 1144031961552699476) (lf 1941733) (lf 1941733))) (node (node (lf 3422724115) (lf 3506559) (lf 990883186882166796) (lf 3422724115)) (node (lf 1405154423445192728) (lf 1135026961791287386) (lf 999920074696146982) (lf 1405154423445192728)) (node (lf 66526963769429) (lf 9298140893534214635566) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007157) (lf 9371981942711529554020) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236557) (lf 125351036813319) (lf 7674728318260832927758) (lf 18143888236557)) (node (lf 56630687948871) (lf 927837185984806940) (lf 8560262135479863541828) (lf 56630687948871)) (node (lf 17114603743) (lf 8486529194683838267446) (lf 17114603743) (lf 17114603743)) (node (lf 1139548161054703836) (lf 1022408384944848918) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 96218610196643) (lf 1135007170716205110) (lf 720658407509721110) (lf 96218610196643)) (node (lf 12249124496039062568972) (lf 1144034160575987740) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 108203214782563847118798886) (lf 1008918473160163404) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178789) (lf 1022435873809694758) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 124806381371440) (lf 548869)) (node (lf 127005875314855) (lf 918836587625283642) (lf 6936723451720333836310) (lf 127005875314855)) (node (lf 112713566560397) (lf 1144037459110920220) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266394310) (lf 1144026463994544204) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 3277145) (lf 124809469722718) (lf 1138699)) (node (lf 8781442908838841073806) (lf 1117005966212005966) (lf 7969930273233320935450) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 1135030259721961516) (lf 14027432137) (lf 14027432137)) (node (lf 16980484301) (lf 1026943867054456916) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 113258757996549) (lf 76969975152652) (lf 12013707411)) (node (lf 34638710399027) (lf 1026943869403299936) (lf 972874282441359408) (lf 34638710399027)) (node (lf 123709622509721) (lf 9371954891426951331886) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566549) (lf 9372063008604333998182) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888187405) (lf 136348368306220) (lf 990910674807488526) (lf 18143888187405)) (node (lf 127007486189767) (lf 1026916379263352860) (lf 999920076843630662) (lf 127007486189767)) (node (lf 14967070927) (lf 9298194941127789690934) (lf 14967070927) (lf 14967070927)) (node (lf 8523800687) (lf 137998776074262) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1335435) (lf 3260721) (lf 138002668585016) (lf 1335435)) (node (lf 3825541157) (lf 1026922978682372154) (lf 936831191234363414) (lf 3825541157)) (node (lf 1695823) (lf 1116988373152940076) (lf 1695823) (lf 1695823)) (node (lf 15638257833) (lf 9371972922318135263308) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957921293) (lf 3457381) (lf 666609714825691148) (lf 24740957921293)) (node (lf 3959873587) (lf 125353251864660) (lf 936836688792502304) (lf 3959873587)) (node (lf 14698569923) (lf 8043600166933097791534) (lf 14698569923) (lf 14698569923)) (node (lf 17114718383) (lf 9150566962934502342742) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832446984211) (lf 112159246352412) (lf 7305793435686459179020) (lf 47832446984211)) (node (lf 33539064438813) (lf 1117018060974129252) (lf 972885277557686328) (lf 33539064438813)) (node (lf 104576584825607806998102042) (lf 8412553067204515938358) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798679) (lf 1022425976460066828) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966546575) (lf 95663149137925) (lf 8559982885914686996500) (lf 14966546575)) (node (lf 5436416069) (lf 102260219002908) (lf 5436416069) (lf 5436416069)) (node (lf 6510288929) (lf 9150512904345811009594) (lf 6510288929) (lf 6510288929)) (node (lf 3162371) (lf 137999044558874) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3309887) (lf 138002668585022) (lf 319495)) (node (lf 11745452171) (lf 963882476215304197) (lf 720660606532976666) (lf 11745452171)) (node (lf 122609573945543) (lf 1135009369000722476) (lf 122609573945543) (lf 122609573945543)) (node (lf 909355) (lf 8412679181188222074958) (lf 909355) (lf 909355))) (node (node (lf 13892706443) (lf 3539307) (lf 693631312187310092) (lf 13892706443)) (node (lf 103366039732372) (lf 981902375571374166) (lf 120957285367844) (lf 103366039732372)) (node (lf 52232641372183) (lf 9371783754641110941742) (lf 52232641372183) (lf 52232641372183)) (node (lf 958563) (lf 9372062999808240975958) (lf 958563) (lf 958563))) (node (node (lf 2214797333) (lf 138546786828293) (lf 6936651389728249266190) (lf 2214797333)) (node (lf 1540256) (lf 1135043454465704056) (lf 1044938474622795836) (lf 1540256)) (node (lf 139103322218701) (lf 8043708257722201391158) (lf 139103322218701) (lf 139103322218701)) (node (lf 8121131113) (lf 1022413881966198798) (lf 8121131113) (lf 8121131113))) (node (node (lf 15100813465) (lf 1144009971924451374) (lf 990888684977258516) (lf 15100813465)) (node (lf 8560262142083443769540) (lf 1144026463994478620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1013431976446263456) (lf 9371909862027747311674) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195149) (lf 1022424878290599968) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1106053) (lf 3457359) (lf 1044959921273897028) (lf 1106053)) (node (lf 34637904994319) (lf 1144026464464650316) (lf 8191147086930162090010) (lf 34637904994319)) (node (lf 1712209) (lf 136347495596076) (lf 1712209) (lf 1712209)) (node (lf 2056395) (lf 9371972923417646891086) (lf 2056395) (lf 2056395))) (node (node (lf 11879456911) (lf 3391869) (lf 990879888347234316) (lf 11879456911)) (node (lf 93696104730988573316399126) (lf 1144031962022789206) (lf 120957419585574) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 1035923578652622894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 9150612004428334268512) (lf 2056439) (lf 2056439))) (node (node (lf 50031738707987) (lf 113254932512773) (lf 8191102044336818536462) (lf 50031738707987)) (node (lf 97926090784102505085681668) (lf 5637505052) (lf 999917870841004094) (lf 97926090784102505085681668)) (node (lf 69825364451407) (lf 9371909859828724056118) (lf 69825364451407) (lf 69825364451407)) (node (lf 1024123) (lf 1022413882368851988) (lf 1024123) (lf 1024123))) (node (node (lf 10773096719422698307588) (lf 1008906381015384118) (lf 8191291198819703324692) (lf 10773096719422698307588)) (node (lf 14698504387) (lf 139646433132572) (lf 14698504387) (lf 14698504387)) (node (lf 107598678058756990325784612) (lf 9298194943326812946490) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277083) (lf 1022435873675477028) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548875) (lf 3440941) (lf 1130512369932877872) (lf 548875)) (node (lf 127005875364007) (lf 102263507550266) (lf 8191102048734865047574) (lf 127005875364007)) (node (lf 114912724033677) (lf 1117019159478976540) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870067985174806694) (lf 9150548943038434689100) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5033385995) (lf 3440987) (lf 5903597691702104670220) (lf 5033385995)) (node (lf 1450033) (lf 1135020364855738446) (lf 999920073890840602) (lf 1450033)) (node (lf 15101206673) (lf 1135032458745249836) (lf 15101206673) (lf 15101206673)) (node (lf 7449927727) (lf 1144037459110920276) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 126452897726469) (lf 999876089398886412) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 1117015861950873696) (lf 990906279042613296) (lf 94905178124558541550665770)) (node (lf 136904298930329) (lf 9371972905825460846638) (lf 136904298930329) (lf 136904298930329)) (node (lf 2040053) (lf 1022395190134030348) (lf 2040053) (lf 2040053))) (node (node (lf 10478020867438799962132) (lf 138547525812268) (lf 675621311724306452) (lf 10478020867438799962132)) (node (lf 127008023044291) (lf 1144009971319816220) (lf 999920078051590232) (lf 127008023044291)) (node (lf 17114587351) (lf 9372080996614564446262) (lf 17114587351) (lf 17114587351)) (node (lf 140204310388959) (lf 1022425977131155478) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1597603) (lf 3473719) (lf 138003608223800) (lf 1597603)) (node (lf 11342766245) (lf 1116994971095728186) (lf 990899680227917846) (lf 11342766245)) (node (lf 44535523106831) (lf 927841584031383596) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638241449) (lf 9372062994310682837068) (lf 15638241449) (lf 15638241449))) (node (node (lf 80999653353768227677749252) (lf 3408231) (lf 8191020978444014092300) (lf 80999653353768227677749252)) (node (lf 1499315) (lf 136348368306260) (lf 7969876233336327274528) (lf 1499315)) (node (lf 12544308436063486623812) (lf 9150404811357684154414) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16040730801) (lf 8486511197877514797142) (lf 16040730801) (lf 16040730801))) (node (node (lf 10256777044238889312262) (lf 9060384796) (lf 8191237151226128269324) (lf 10256777044238889312262)) (node (lf 1548475) (lf 1144039658134208517) (lf 120960238354488) (lf 1548475)) (node (lf 121510733439131) (lf 9371783759039157452854) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130791) (lf 124809334849548) (lf 16712130791) (lf 16712130791))) (node (node (lf 122056529363094) (lf 1008901982968873006) (lf 720657308400746516) (lf 122056529363094)) (node (lf 7047094345) (lf 1026922976333217820) (lf 7047094345) (lf 7047094345)) (node (lf 123710025212113) (lf 981886979388637242) (lf 123710025212113) (lf 123710025212113)) (node (lf 3416479) (lf 124809334964250) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 3260741) (lf 15235514430) (lf 1368199)) (node (lf 33538124898341) (lf 1008918473160097797) (lf 7969714100451206758426) (lf 33538124898341)) (node (lf 122609439695047) (lf 1026932871938015276) (lf 122609439695047) (lf 122609439695047)) (node (lf 109412288176133264657432618) (lf 9371909873022863589454) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1140973581) (lf 3391859) (lf 7969687071156861091852) (lf 1140973581)) (node (lf 1098981675118133396) (lf 1026938369496236037) (lf 120957285416996) (lf 1098981675118133396)) (node (lf 103367511432038389123694614) (lf 9298077843139431333934) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974931) (lf 9150593986731289870426) (lf 974931) (lf 974931))) (node (node (lf 5972959257) (lf 139646903238684) (lf 5903651735997144842254) (lf 5972959257)) (node (lf 4765294659) (lf 1144050653720461432) (lf 999920076172542012) (lf 4765294659)) (node (lf 1135030266232520908) (lf 9298086854736732602422) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8120901689) (lf 1022424877082640398) (lf 8120901689) (lf 8120901689))) (node (node (lf 15100813465) (lf 918834388602028086) (lf 120956211626004) (lf 15100813465)) (node (lf 6107537483) (lf 1008919572671741980) (lf 6107537483) (lf 6107537483)) (node (lf 843875) (lf 9298140900131284402234) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 1022435873407041568) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646727) (lf 3375445) (lf 138003474858054) (lf 1646727)) (node (lf 91277957880799342247591950) (lf 963883575726948357) (lf 936833390257569818) (lf 91277957880799342247591950)) (node (lf 12396576851988690042896) (lf 1026938369496236076) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941613) (lf 9298276019115222040654) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 3506557) (lf 7305649320498383061004) (lf 14026940557)) (node (lf 135252212596902) (lf 1026940568519524357) (lf 936839987327385638) (lf 135252212596902)) (node (lf 9076798001593970114710) (lf 8043744282121173909550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 9298194964217533874272) (lf 2056419) (lf 2056419))) (node (node (lf 12550627475) (lf 117656670355500) (lf 120955808972814) (lf 12550627475)) (node (lf 125907840344261) (lf 125351036813340) (lf 1044957166320730174) (lf 125907840344261)) (node (lf 123710025195727) (lf 9298140897932261146678) (lf 123710025195727) (lf 123710025195727)) (node (lf 2072827) (lf 1022424877485293588) (lf 2072827) (lf 2072827))) (node (node (lf 15369314469) (lf 1035927976698888197) (lf 6125012669280108625942) (lf 15369314469)) (node (lf 44535388921925) (lf 1035945568885194780) (lf 44535388921925) (lf 44535388921925)) (node (lf 9003074085041039229092) (lf 9372080998813587701818) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490077) (lf 124805710331942) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 138003474677808) (lf 1204357)) (node (lf 8486322024707362447494) (lf 963872583899070522) (lf 882787994900561942) (lf 8486322024707362447494)) (node (lf 130305886822541) (lf 1144050653250650140) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500738633) (lf 9150566957436944203852) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624254603) (lf 3277151) (lf 7674485122781442850828) (lf 13624254603)) (node (lf 1369121227708629008) (lf 117653516222469) (lf 747685503234785312) (lf 1369121227708629008)) (node (lf 6107603027) (lf 1144040757645852716) (lf 6107603027) (lf 6107603027)) (node (lf 1958119) (lf 1117019159478976596) (lf 1958119) (lf 1958119))) (node (node (lf 1220629) (lf 8925839388) (lf 990895281510252556) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 1144037459110920197) (lf 103358254252088) (lf 94905178124557991190806554)) (node (lf 1117012018962432152) (lf 9298276001523035996206) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2023543) (lf 1022405085738827788) (lf 2023543) (lf 2023543))) (node (node (lf 10805797015) (lf 819750793317302277) (lf 6125012668180596998164) (lf 10805797015)) (node (lf 8486466154191170060422) (lf 981884780365135900) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332690018385) (lf 8486421110491804434490) (lf 53332690018385) (lf 53332690018385)) (node (lf 140204511707358) (lf 124809334931478) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 303109) (lf 3309881) (lf 882808889312575548) (lf 303109)) (node (lf 15637749925) (lf 1135009369739460666) (lf 8191246163922941165590) (lf 15637749925)) (node (lf 43435743043599) (lf 1135007169977434156) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150634525732254580904) (lf 1008919572671791182) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112159649513604) (lf 3539303) (lf 6124994649384040972300) (lf 112159649513604)) (node (lf 12550856883) (lf 138547391594580) (lf 8191291205416773091360) (lf 12550856883)) (node (lf 12544308434414017740820) (lf 7600896323561772761134) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 15638077617) (lf 8486529212276024311894) (lf 15638077617) (lf 15638077617))) (node (node (lf 14429642899) (lf 125351036682245) (lf 999920072951316492) (lf 14429642899)) (node (lf 34638576148527) (lf 1117019160351539302) (lf 127558113624120) (lf 34638576148527)) (node (lf 9224371956933029675210) (lf 8043699250522946633782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783959) (lf 1044959917515800588) (lf 17114783959) (lf 17114783959))) (node (node (lf 1318945) (lf 1035923578652311557) (lf 990879888884105236) (lf 1318945)) (node (lf 14564270279) (lf 1144016568389681180) (lf 14564270279) (lf 14564270279)) (node (lf 123710025113761) (lf 1116994970223018042) (lf 123710025113761) (lf 123710025113761)) (node (lf 3547567) (lf 1022408385615937568) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204805) (lf 3260743) (lf 127558583386174) (lf 204805)) (node (lf 33538124849165) (lf 1035940071326973957) (lf 990882088310046746) (lf 33538124849165)) (node (lf 131405532684431) (lf 113255335444524) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941707) (lf 9371927887421373104206) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 3252619) (lf 6125039685380314759180) (lf 2214731789)) (node (lf 31339772796951) (lf 1035945570965700694) (lf 999920074561929252) (lf 31339772796951)) (node (lf 135804653084887) (lf 8265069182209072152622) (lf 135804653084887) (lf 135804653084887)) (node (lf 811059) (lf 9298185953719744233562) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 95666437472300) (lf 7969687072256372719630) (lf 14563877015)) (node (lf 13624729795) (lf 1144052852743716988) (lf 999906875724562494) (lf 13624729795)) (node (lf 53332690034775) (lf 1116992771199762486) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905641238745) (lf 1022435872199081998) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3422855203) (lf 100061195714565) (lf 972858889278570516) (lf 3422855203)) (node (lf 5302214667) (lf 1144027563506122780) (lf 5302214667) (lf 5302214667)) (node (lf 1892579) (lf 9150593969139103825978) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 999887084851019808) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646725) (lf 3490133) (lf 1022435876628267088) (lf 1646725)) (node (lf 97318524510375) (lf 981897977390645326) (lf 7969840201240773361690) (lf 97318524510375)) (node (lf 14027448525) (lf 1008926169741606956) (lf 14027448525) (lf 14027448525)) (node (lf 8389501005) (lf 1008923970718318676) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 3408255) (lf 747674508118507532) (lf 1204243)) (node (lf 1107986125593821334) (lf 1117012562409111557) (lf 7969885243834116915238) (lf 1107986125593821334)) (node (lf 53332287348809) (lf 9371909855430677545006) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859763) (lf 9372081019704308629600) (lf 1859763) (lf 1859763))) (node (node (lf 14698373275) (lf 123154362794028) (lf 120955809021966) (lf 14698373275)) (node (lf 1026932878448541828) (lf 819750793317302300) (lf 7969930296323065118788) (lf 1026932878448541828)) (node (lf 140202833862871) (lf 9150593966940080570422) (lf 140202833862871) (lf 140202833862871)) (node (lf 2072701) (lf 1022405086409916438) (lf 2072701) (lf 2072701))) (node (node (lf 56628540203047) (lf 1116992772206690358) (lf 990876590483390486) (lf 56628540203047)) (node (lf 12248998395249496195084) (lf 1008926169741606940) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1892455) (lf 9298086866831360507980) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 1130512369261789222) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 16844832824) (lf 1204359)) (node (lf 3288670247) (lf 1008908580038639674) (lf 120956345843734) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 95663149137964) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257893) (lf 9298167931624653324364) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476885643) (lf 3490145) (lf 5903624713299868942348) (lf 11476885643)) (node (lf 1450159) (lf 123151745449989) (lf 882793492458700832) (lf 1450159)) (node (lf 5839151123) (lf 7527091332868290822190) (lf 5839151123) (lf 5839151123)) (node (lf 17114718439) (lf 1144050653250650196) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981044251920580612) (lf 100064618266652) (lf 972854491232059404) (lf 10182981044251920580612)) (node (lf 1126003273486385306) (lf 1035953265466703877) (lf 118753161887800) (lf 1126003273486385306)) (node (lf 12765696389844703002698) (lf 7600896327959819272246) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8121147447) (lf 846753702403866636) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966595735) (lf 837765197128482862) (lf 7231817312605183361044) (lf 14966595735)) (node (lf 4899528773) (lf 1135007169977434140) (lf 4899528773) (lf 4899528773)) (node (lf 53332689952801) (lf 7896134307331279798330) (lf 53332689952801) (lf 53332689952801)) (node (lf 8523817057) (lf 1044959918186889238) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1351813) (lf 3473723) (lf 138003474776124) (lf 1351813)) (node (lf 3959791659) (lf 927853678659469317) (lf 999920073622405142) (lf 3959791659)) (node (lf 100949364644899552838074382) (lf 1008908577555300396) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 893003) (lf 1135020364117213262) (lf 893003) (lf 893003))) (node (node (lf 9961593089371192508422) (lf 3391851) (lf 990874390789013516) (lf 9961593089371192508422)) (node (lf 12550824083) (lf 139646903238740) (lf 999920074293493792) (lf 12550824083)) (node (lf 52232775720983) (lf 8412553062806469427246) (lf 52232775720983) (lf 52232775720983)) (node (lf 130857723101360) (lf 9150621006130030886998) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1677910037) (lf 136347495137285) (lf 7231790287708884205582) (lf 1677910037)) (node (lf 1432213954964701238) (lf 1144040757645852677) (lf 936852081955291196) (lf 1432213954964701238)) (node (lf 9224371956382669815962) (lf 9298077847537477845046) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577650871) (lf 1022405085873045518) (lf 16577650871) (lf 16577650871))) (node (node (lf 1297089471455658000) (lf 1135002772535476270) (lf 747678906165018644) (lf 1297089471455658000)) (node (lf 15638012101) (lf 1026932871938015260) (lf 15638012101) (lf 15638012101)) (node (lf 123709622460577) (lf 8265105217603160948794) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227913) (lf 846764697520144416) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335889) (lf 3440973) (lf 124809335308356) (lf 335889)) (node (lf 90673421238057828838834188) (lf 1135019264605519877) (lf 990883187821690906) (lf 90673421238057828838834188)) (node (lf 8781587041621250719886) (lf 1135020364117164076) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958091) (lf 9371954909019137376334) (lf 1958091) (lf 1958091))) (node (node (lf 5436088337) (lf 3473785) (lf 720652910354235404) (lf 5436088337)) (node (lf 34638307680279) (lf 1117010364392734806) (lf 8191147093527231856678) (lf 34638307680279)) (node (lf 122609976631495) (lf 963865983540953134) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 9298276025712291807322) (lf 2056437) (lf 2056437))) (node (node (lf 972865490711134356) (lf 102263507337260) (lf 990879888481452046) (lf 972865490711134356)) (node (lf 55531042021443) (lf 100059182366748) (lf 972891874627551294) (lf 55531042021443)) (node (lf 69825498701911) (lf 8265105215404137693238) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933528) (lf 1130525561790906382) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8338730055520019054755) (lf 963870384875814966) (lf 8191237155624174780436) (lf 8338730055520019054755)) (node (lf 13758980235) (lf 125351037141020) (lf 13758980235) (lf 13758980235)) (node (lf 57731139018789) (lf 9150611983537613340730) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 1022408385884373028) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384601) (lf 3473751) (lf 120960775381080) (lf 1384601)) (node (lf 96218744414351) (lf 1026933973664432206) (lf 999883785980330010) (lf 96218744414351)) (node (lf 15101206735) (lf 1144034160575987756) (lf 15101206735) (lf 15101206735)) (node (lf 2072813) (lf 1008926169741606996) (lf 2072813) (lf 2072813))) (node (node (lf 5570207763) (lf 3539327) (lf 792710504392294412) (lf 5570207763)) (node (lf 1405189058262908952) (lf 1135026961925505114) (lf 120958090674224) (lf 1405189058262908952)) (node (lf 103971162662587912732344344) (lf 9371927869829187059758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389599349) (lf 9298276031209849946212) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477275) (lf 125353386082348) (lf 7969876223440722624526) (lf 33537319477275)) (node (lf 98530627489893313900199942) (lf 95663149137948) (lf 999920076709412932) (lf 98530627489893313900199942)) (node (lf 122610245099727) (lf 9150611981338590085174) (lf 122610245099727) (lf 122610245099727)) (node (lf 1139548161054703804) (lf 1130494776001740822) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 100616656707747) (lf 1144014369836744758) (lf 720658407912374294) (lf 100616656707747)) (node (lf 12249124497688531337228) (lf 1026943867054456860) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 108203214782563297027211302) (lf 1026932871938080844) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 124809335062566) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3260711) (lf 138000520953904) (lf 155655)) (node (lf 100617059360931) (lf 927843783054671877) (lf 7305658333195195957270) (lf 100617059360931)) (node (lf 121509793849485) (lf 1117018059967332380) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870068535266394278) (lf 8043744298613848326220) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 3342681) (lf 138003609256030) (lf 1006739467)) (node (lf 1071953480082866318) (lf 1117005966346223694) (lf 990906277566218266) (lf 1071953480082866318)) (node (lf 15101206733) (lf 1144037459110920236) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 1035951066443415636) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 9060384773) (lf 882782497342423052) (lf 14161191059)) (node (lf 34638710399003) (lf 1035951066443415557) (lf 120958090723376) (lf 34638710399003)) (node (lf 136903762043081) (lf 8486529190285791756334) (lf 136903762043081) (lf 136903762043081)) (node (lf 7852564565) (lf 9372081023002843512934) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537319477269) (lf 136348502523948) (lf 8191327224318187470862) (lf 33537319477269)) (node (lf 127008023060679) (lf 1035923578652311580) (lf 8560289158177139441734) (lf 127008023060679)) (node (lf 17114587355) (lf 9371981917422762115126) (lf 17114587355) (lf 17114587355)) (node (lf 8523735135) (lf 124804636590102) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1597579) (lf 3309873) (lf 124809065988152) (lf 1597579)) (node (lf 7046766629) (lf 1035930177802911802) (lf 972859988790198294) (lf 7046766629)) (node (lf 52232238784587) (lf 1135002771930857516) (lf 52232238784587) (lf 52232238784587)) (node (lf 136904835915945) (lf 9298194953222417596492) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42333143965709) (lf 3506533) (lf 7231790286609372577804) (lf 42333143965709)) (node (lf 3691405347) (lf 126450682986501) (lf 972865486348337184) (lf 3691405347)) (node (lf 14698569875) (lf 8264961095818015064110) (lf 14698569875) (lf 14698569875)) (node (lf 16040714415) (lf 9298140915524447191126) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256632912558071889926) (lf 113254932381701) (lf 7674728317161321299980) (lf 10256632912558071889926)) (node (lf 68723570860077) (lf 1135032458745249797) (lf 120959432949816) (lf 68723570860077)) (node (lf 122610379350227) (lf 8486340043499488362550) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986798647) (lf 1022431474018287628) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966513807) (lf 963865983540641797) (lf 6125039689778361270292) (lf 14966513807)) (node (lf 5973286981) (lf 963872580610506780) (lf 5973286981) (lf 5973286981)) (node (lf 6510223393) (lf 9298086856935755857978) (lf 6510223393) (lf 6510223393)) (node (lf 3260675) (lf 1022424877887946778) (lf 3260675) (lf 3260675)))) (node (node (node (lf 581639) (lf 3350935) (lf 118753900298302) (lf 581639)) (node (lf 12550758563) (lf 963882479369502796) (lf 6936696432321592819738) (lf 12550758563)) (node (lf 114912858267791) (lf 1144016568389681196) (lf 114912858267791) (lf 114912858267791)) (node (lf 811083) (lf 8486466157483194499150) (lf 811083) (lf 811083))) (node (node (lf 13892968591) (lf 3285391) (lf 6936669403027247153164) (lf 13892968591)) (node (lf 134153036513444) (lf 1008923970718318597) (lf 999889283538419748) (lf 134153036513444)) (node (lf 103367511432038939215151174) (lf 918829987132964910) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958547) (lf 9372081014206750490710) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 138547391594524) (lf 7305586271203111387150) (lf 3825410069)) (node (lf 12617908384) (lf 1135043453861691399) (lf 990899682778054716) (lf 12617908384)) (node (lf 1135030266232520908) (lf 8265069186607118663734) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8121131097) (lf 124804099670030) (lf 8121131097) (lf 8121131097))) (node (node (lf 1319057) (lf 837769595174993974) (lf 846758097833099284) (lf 1319057)) (node (lf 1663051) (lf 113255335444508) (lf 1663051) (lf 1663051)) (node (lf 1013430876934635680) (lf 8265123232001670463546) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244301) (lf 891800693793931296) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187975) (lf 3211601) (lf 1022431477910601798) (lf 1187975)) (node (lf 34637770743847) (lf 1144026464598868044) (lf 846761396367982618) (lf 34637770743847)) (node (lf 53331750412365) (lf 138546787287084) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056363) (lf 9150621001731984375886) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 3416479) (lf 8191075021639542636556) (lf 14026940559)) (node (lf 100617327796375) (lf 1144031962157006934) (lf 846767993571999782) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1116988373153251374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023651) (lf 9298185957018279116896) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707979) (lf 5637505029) (lf 6936768483318561112078) (lf 50031738707979)) (node (lf 97926681115941660810297348) (lf 117653515894812) (lf 1044953867785797694) (lf 97926681115941660810297348)) (node (lf 69825364418639) (lf 8265123229802647207990) (lf 69825364418639) (lf 69825364418639)) (node (lf 1040507) (lf 846758100450377748) (lf 1040507) (lf 1040507))) (node (node (lf 10773348921001831055364) (lf 1008906381149601846) (lf 8191327227616722354196) (lf 10773348921001831055364)) (node (lf 14698504331) (lf 981902372551442460) (lf 14698504331) (lf 14698504331)) (node (lf 107598678076771388835266596) (lf 9371981919621785370682) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375389) (lf 124809335046180) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3457325) (lf 1022431476434206768) (lf 286739)) (node (lf 6715398561535624495238) (lf 102263641767994) (lf 990888685111476246) (lf 6715398561535624495238)) (node (lf 121510062301325) (lf 1135033558256893980) (lf 121510062301325) (lf 121510062301325)) (node (lf 1908841) (lf 9298122895628379537484) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3473755) (lf 6124958620587021942796) (lf 9597722763)) (node (lf 26941189365801) (lf 1144027563506122757) (lf 1044956070164627482) (lf 26941189365801)) (node (lf 8265082710607389065360) (lf 1144039658134208556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523735119) (lf 1117018059967332436) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013756563) (lf 136348502523909) (lf 846753699920838668) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 1135030259721961477) (lf 990910677089189936) (lf 94905178124558541550665754)) (node (lf 1117015867454570696) (lf 9150620984139798331438) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980549861) (lf 1022398488668962828) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478020867438799962124) (lf 139646432804869) (lf 675621312126959636) (lf 10478020867438799962124)) (node (lf 127008023109831) (lf 837769590141796380) (lf 8560289168072744091736) (lf 127008023109831)) (node (lf 17114587343) (lf 7600977394952135344186) (lf 17114587343) (lf 17114587343)) (node (lf 1148555360443678942) (lf 1130512368188047382) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 127558583386168) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 1116994971229945914) (lf 8191237156723686408214) (lf 11879653543)) (node (lf 52232238784527) (lf 1008906378532012076) (lf 52232238784527) (lf 52232238784527)) (node (lf 136904835899561) (lf 9372081008709192351820) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81000833945388945089052676) (lf 3424615) (lf 8559955859918876213260) (lf 81000833945388945089052676)) (node (lf 1532083) (lf 136347495596039) (lf 8191246169420499304480) (lf 1532083)) (node (lf 12544182333624451366932) (lf 9297978763947629002798) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 15906709713) (lf 9150593984532266614870) (lf 15906709713) (lf 15906709713))) (node (node (lf 12282175639) (lf 117656804573212) (lf 990906276626694156) (lf 12282175639)) (node (lf 16980091067) (lf 1144039658604183652) (lf 120960775290936) (lf 16980091067)) (node (lf 121510733373595) (lf 7600977392753112088630) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130775) (lf 138003474382860) (lf 16712130775) (lf 16712130775))) (node (node (lf 122056529363086) (lf 1008901983103090734) (lf 7231844334202947633172) (lf 122056529363086)) (node (lf 7047159881) (lf 1035930175722176540) (lf 7047159881) (lf 7047159881)) (node (lf 123710025212065) (lf 1008908577555513402) (lf 123710025212065) (lf 123710025212065)) (node (lf 3449251) (lf 138003474497562) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 3342661) (lf 16846127166) (lf 1630343)) (node (lf 24741897609229) (lf 1008918475643289676) (lf 990879889286758426) (lf 24741897609229)) (node (lf 113813078204559) (lf 1117004865827602476) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958125) (lf 8265123242996786741326) (lf 1958125) (lf 1958125))) (node (node (lf 2214731791) (lf 3424627) (lf 990876589812301836) (lf 2214731791)) (node (lf 134153036398740) (lf 1026938371710943318) (lf 999889283538468900) (lf 134153036398740)) (node (lf 122610110882003) (lf 9371864819434403758126) (lf 122610110882003) (lf 122610110882003)) (node (lf 974899) (lf 9298167939321234718810) (lf 974899) (lf 974899))) (node (node (lf 5973155865) (lf 139646432673799) (lf 6125012664882062114830) (lf 5973155865)) (node (lf 13356277955) (lf 1144050653250650119) (lf 1044956072446328892) (lf 13356277955)) (node (lf 138553297944780) (lf 9371873831031705026614) (lf 138553297944780) (lf 138553297944780)) (node (lf 66527500640313) (lf 1022425976594284558) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15100813457) (lf 927841584031383557) (lf 999880487445397524) (lf 15100813457)) (node (lf 5167996939) (lf 1026933971449659420) (lf 5167996939) (lf 5167996939)) (node (lf 811075) (lf 9371927876426256826426) (lf 811075) (lf 811075)) (node (lf 3293455) (lf 120957017284640) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1187973) (lf 3391829) (lf 1022439174492110918) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 963883578881130574) (lf 972862187813404698) (lf 91277957943850287122169870)) (node (lf 12396644407632502259728) (lf 1117010363385823276) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389501029) (lf 9372062995410194464846) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 3539325) (lf 7969732107153134878732) (lf 11879587985)) (node (lf 135252212596886) (lf 1026940570734198874) (lf 972868784883220518) (lf 135252212596886)) (node (lf 1777753) (lf 8265105211006091182126) (lf 1777753) (lf 1777753)) (node (lf 2056403) (lf 9371981940512506298464) (lf 2056403) (lf 2056403))) (node (node (lf 14698111123) (lf 119855693643820) (lf 846754799432466446) (lf 14698111123)) (node (lf 918844288368394372) (lf 136347495268380) (lf 7674737355146901635140) (lf 918844288368394372)) (node (lf 140202833862875) (lf 9371927874227233570870) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089211) (lf 1022435872601735188) (lf 2089211) (lf 2089211))) (node (node (lf 1026913085091496068) (lf 1035927978779656246) (lf 693636809745448982) (lf 1026913085091496068)) (node (lf 42336231399437) (lf 1117010363385823260) (lf 42336231399437) (lf 42336231399437)) (node (lf 8707908163813707907236) (lf 7896134317226884448332) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522845) (lf 137999849865254) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 1022439173015715888) (lf 1335429)) (node (lf 8486322024707295297670) (lf 981886982274367546) (lf 891795194289520662) (lf 8486322024707295297670)) (node (lf 130306960629901) (lf 1144052852273938460) (lf 130306960629901) (lf 130306960629901)) (node (lf 66527500738601) (lf 9298140910026889052236) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403045515) (lf 3318163) (lf 7969633027961332547596) (lf 10403045515)) (node (lf 11879702697) (lf 117656670355540) (lf 7305658338692754096160) (lf 11879702697)) (node (lf 5704933443) (lf 1135043453861691436) (lf 5704933443) (lf 5704933443)) (node (lf 2089199) (lf 1135033558256894036) (lf 2089199) (lf 2089199))) (node (node (lf 46731190509587) (lf 95666437472284) (lf 8191201122429109239820) (lf 46731190509587)) (node (lf 103916399583387) (lf 1144037459580928096) (lf 120958896013368) (lf 103916399583387)) (node (lf 9150593986187843141784) (lf 9372062977818008420398) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523817079) (lf 1022407284762116108) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805797007) (lf 819750798618968110) (lf 693635710233821204) (lf 10805797007)) (node (lf 8486466157489772093574) (lf 1008906378532012060) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510338137) (lf 9150503897146556252218) (lf 6510338137) (lf 6510338137)) (node (lf 1148555360443678942) (lf 138003474464790) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 565253) (lf 3359035) (lf 972880880249536572) (lf 565253)) (node (lf 15637815465) (lf 1144016568389681157) (lf 990906277297782806) (lf 15637815465)) (node (lf 52232104534031) (lf 1144014369366392876) (lf 52232104534031) (lf 52232104534031)) (node (lf 909421) (lf 1026933971449708622) (lf 909421) (lf 909421))) (node (node (lf 112159850864772) (lf 3309929) (lf 675616914080448524) (lf 112159850864772)) (node (lf 12282388643) (lf 138546787287047) (lf 990910676015448096) (lf 12282388643)) (node (lf 12544308436063486509076) (lf 7896044228741662457902) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 130857723298000) (lf 9150611998930776129622) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14429905047) (lf 125353386082332) (lf 5903624714399380570126) (lf 14429905047)) (node (lf 69823216705591) (lf 1135033558256893957) (lf 1044957166320730168) (lf 69823216705591)) (node (lf 9224371956933029675162) (lf 8265060179407863906358) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783927) (lf 1022398488803180558) (lf 17114783927) (lf 17114783927))) (node (node (lf 53328528777233) (lf 1116988373152940037) (lf 8191075026037589147668) (lf 53328528777233)) (node (lf 15638012103) (lf 112155823800348) (lf 15638012103) (lf 15638012103)) (node (lf 123709890961617) (lf 1135009369000935482) (lf 123709890961617) (lf 123709890961617)) (node (lf 3383707) (lf 1022413883174158368) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335877) (lf 3293511) (lf 1022425980218163268) (lf 335877)) (node (lf 90673421238059478307651620) (lf 1117004865827602437) (lf 6494001596149522546714) (lf 90673421238059478307651620)) (node (lf 131406606491791) (lf 1008919572671741996) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941675) (lf 8412724217184495861838) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 3375481) (lf 6493974566855176880140) (lf 3288473613)) (node (lf 34638441930791) (lf 1035945571099918422) (lf 1044956070835716132) (lf 34638441930791)) (node (lf 122610110881943) (lf 9150512897748741242926) (lf 122610110881943) (lf 122610110881943)) (node (lf 679987) (lf 9371972930014716657754) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 100059182366725) (lf 990876589946519566) (lf 10805780629)) (node (lf 14161600707) (lf 1144052852273938439) (lf 972886377069330494) (lf 14161600707)) (node (lf 53332690034767) (lf 1135007169977679926) (lf 53332690034767) (lf 53332690034767)) (node (lf 1121531563521933528) (lf 124809334865934) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11208532131) (lf 100064484294710) (lf 120956211675156) (lf 11208532131)) (node (lf 13893214411) (lf 117653516222492) (lf 13893214411) (lf 13893214411)) (node (lf 1859779) (lf 9298167921729048674362) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 1022439171941974048) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3359063) (lf 124809335406672) (lf 1253521)) (node (lf 97318524510351) (lf 1008919575154917454) (lf 990895282449776666) (lf 97318524510351)) (node (lf 114912858316945) (lf 1026940568519524396) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389500973) (lf 1117010363385823316) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 3441023) (lf 7231871351402665394188) (lf 1543675923)) (node (lf 66524279136297) (lf 1117012562409111559) (lf 8560181054193896308774) (lf 66524279136297)) (node (lf 66526963769431) (lf 8265123225404600696878) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 9150621013826612281444) (lf 1728691) (lf 1728691))) (node (node (lf 981886983751221386) (lf 125351036813317) (lf 999877188910563342) (lf 981886983751221386)) (node (lf 1026932878649892996) (lf 837765192095219740) (lf 8191291225207982391364) (lf 1026932878649892996)) (node (lf 15101321431) (lf 9298167919530025418806) (lf 15101321431) (lf 15101321431)) (node (lf 8389566573) (lf 1130491477466808342) (lf 8389566573) (lf 8389566573))) (node (node (lf 88858040197222780681601030) (lf 1135007169977434117) (lf 8191048005539336503318) (lf 88858040197222780681601030)) (node (lf 100344827885064449117683724) (lf 1117012562409111580) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 57731273252903) (lf 9371873843126332932172) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 1022431475763118118) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 124807723647032) (lf 1335431)) (node (lf 3825541159) (lf 1008908580172857402) (lf 999881586957025302) (lf 3825541159)) (node (lf 8707854109071898132620) (lf 963865983540641836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835916005) (lf 9371954907919625748556) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624369291) (lf 3514795) (lf 6124985642184786214924) (lf 13624369291)) (node (lf 1450153) (lf 123154228576340) (lf 120957016932384) (lf 1450153)) (node (lf 14698602707) (lf 7600878309163263246382) (lf 14698602707) (lf 14698602707)) (node (lf 16040911055) (lf 1144052852273938516) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981046451145187332) (lf 102263507337244) (lf 120955674804236) (lf 10182981046451145187332)) (node (lf 9224218816401005428890) (lf 1035953267547095140) (lf 14764458040) (lf 9224218816401005428890)) (node (lf 12765696389844703002650) (lf 7896044233139708969014) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8523800679) (lf 1022420478901846028) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966595727) (lf 837765197262700590) (lf 7674539170375017906196) (lf 14966595727)) (node (lf 5436416071) (lf 1144014369366392860) (lf 5436416071) (lf 5436416071)) (node (lf 6510338081) (lf 8043708259921224646714) (lf 6510338081) (lf 6510338081)) (node (lf 8389599329) (lf 1022405086678351898) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1613957) (lf 3506491) (lf 1130525564877914172) (lf 1613957)) (node (lf 3959808043) (lf 927853682350473292) (lf 1044956069896192022) (lf 3959808043)) (node (lf 114912858300615) (lf 1026922976333217836) (lf 114912858300615) (lf 114912858300615)) (node (lf 892971) (lf 1144027563506171982) (lf 892971) (lf 892971))) (node (node (lf 11745239183) (lf 3441003) (lf 8191029985643268849676) (lf 11745239183)) (node (lf 12685041829) (lf 139647037456468) (lf 1044956070567280672) (lf 12685041829)) (node (lf 48934106488855) (lf 8486340039101441851438) (lf 48934106488855) (lf 48934106488855)) (node (lf 130857454665904) (lf 9298194958719975735382) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 2214797335) (lf 136348368306204) (lf 7969660050658608447502) (lf 2214797335)) (node (lf 1432213954964668462) (lf 1144040758115811430) (lf 972880879511126076) (lf 1432213954964668462)) (node (lf 123709890977997) (lf 9371864823832450269238) (lf 123709890977997) (lf 123709890977997)) (node (lf 9372063017957162926262) (lf 1022407284896333838) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1297089471455625232) (lf 1135002772669693998) (lf 990883187419037716) (lf 1297089471455625232)) (node (lf 14564335817) (lf 1035940071326973980) (lf 14564335817) (lf 14564335817)) (node (lf 1013431976714764496) (lf 8486466146488078221370) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260681) (lf 1022420480244023328) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598033) (lf 3457357) (lf 138003474841668) (lf 598033)) (node (lf 1433647) (lf 1135019265209892940) (lf 792718200973688858) (lf 1433647)) (node (lf 8781650092566125297806) (lf 1144027563506122796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958059) (lf 8486529207877977800782) (lf 1958059) (lf 1958059))) (node (node (lf 5436219409) (lf 3187075) (lf 7231844329804901122060) (lf 5436219409)) (node (lf 30239992635415) (lf 1135024762163740677) (lf 846767993437749286) (lf 30239992635415)) (node (lf 135804653068487) (lf 981880382318870574) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007267) (lf 9372063002007264231514) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 102263641554988) (lf 6125057700878335901710) (lf 1269787)) (node (lf 55530505183301) (lf 102258474057756) (lf 120960238354494) (lf 55530505183301)) (node (lf 69825498701903) (lf 8486466144289054965814) (lf 69825498701903) (lf 69825498701903)) (node (lf 136905708339416) (lf 1044959917650018318) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1351717) (lf 981884780365135877) (lf 7969885233938512265236) (lf 1351717)) (node (lf 13893198019) (lf 126450682986524) (lf 13893198019) (lf 13893198019)) (node (lf 107598678076773038304280644) (lf 9298185936127558189114) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 1022413883442593828) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646745) (lf 3490135) (lf 124809335472216) (lf 1646745)) (node (lf 131403384938639) (lf 1035941170838618117) (lf 990899680496353306) (lf 131403384938639)) (node (lf 123709085573265) (lf 1026943867054456876) (lf 123709085573265) (lf 123709085573265)) (node (lf 1941709) (lf 1117012562409111636) (lf 1941709) (lf 1941709))) (node (node (lf 1812127763) (lf 3178881) (lf 7969786150348663422988) (lf 1812127763)) (node (lf 11511308765289750265880) (lf 1144034161046044762) (lf 999895880608186416) (lf 11511308765289750265880)) (node (lf 103972048137830297584074776) (lf 8412724199592309817390) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131109) (lf 9372063007504822370404) (lf 8121131109) (lf 8121131109))) (node (node (lf 15944730714125) (lf 126450682658821) (lf 8191237152325639897102) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 963865983540641820) (lf 990906280519008326) (lf 98531217785703672605851654)) (node (lf 140202699612375) (lf 9298185933928534933558) (lf 140202699612375) (lf 140202699612375)) (node (lf 1139548161054572732) (lf 1022413882503069718) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 127004935774371) (lf 1144014369970962486) (lf 990879889018322966) (lf 127004935774371)) (node (lf 114912724082885) (lf 1035951066443415580) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608413863) (lf 1035940071327039564) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227941) (lf 138003474595878) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p39164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dcca6089b30672140ca5f856315a22b3ca5654c395e22bbca5649b3853a26cc4d894aca983289451194aca97f414c2d5904ea97b4ed441454bb8f7a235443454b98f961ffe46a87fea96f2cbc5988082a9671b9436e94af8c521d62a34c0e701054e8647c949d29193ec614e83489f4b1dcc6ef87711daa1dbc78083230ec61bc43728c0902c64e847d28eb90ac622447d88337067235fc685829d05de06741a44fa5a7421dc476a87731bbe30240b1876f1e021bc47d28337107235fa448c7210ac6126c28f8891113e20fc47d83110c8a1e2a9d0d4af29664e843b88ed50ede3c04332865b20a615642b28ee728d2398a9d0d3a10dca1b74a5a85ab0eb552d63b8854aa9671dc476a876f1e021bbc37281a50342414c2ac85631dce3ae428184e6a95f1dcc6ef876f1e021bc437286670cb60cdc19c8d7f1a160a7414381a105dd4e863b88ed50ee6377c60481630ede3c04333865b27423b9c2ac90871f5e413c19c8d0b034a525a9d0cb2b165252bc9d054b18aca392a9d0c7711daa1dcc6ef8c0902c6388c7d78b29191a02ac9d08f2ea95f1b94332865b0dba121c35e86b7083e08dc31880eb010614343ad54ad85420a7c04154ab847a0c9c18854a98d360a1aa53c311294a1492a11c3e128454fce3b793f2a94b21044248892a9471dbc399869d0f2151eea3d879090f7236c43d54a181e6020a9f8c76b02c64fc2a4fc849108120b6416949d919222c2a4dc57b275952663818778a85f1934a17883ca92f0a74143542b8ed60cdca155495871e1812a49d3d711c5524624d85550a3950de2e69436a91f1984379853aa91b0dec2fc5475848651d29e7c67901564f3aa45c0ab06c60feaa22c7732889522623a845ca8bf0ef404148bd911622f4a2f54878fee0b3e1678062a73f1dcc334824704924e7aa42c8d5106120d644b8834a907126c26454818bfe18d23dbc7b7101551fe33f86b6a8fb1dcc3ca547b8dd60c62a3cc69b0d79514e1979452a8ef230432654538ee61e043bf865728a5512e2a0877f0dc214d2472c7730dee0aec15e944b0a791eb63d688e4863b1dcc121831ca8cf031c22f489da8ce21ea444c8f311111ece3d9889c8f7f018c3df83008f2b1a5c3ca5475865e1dcc18c86e328e719f43be54718ee60ad418c546f89e21322289c773056a0c6a287c50f00fe144a190c773064151b63b98175288151ae39e813705e951a623e845e89d711f423044e589d61ba4272546791b623daa32c3e307be00ba2fec5cd0bf91e3e39a878ea8c708c411685eca8c317542ec8210a8bf1474369864c91771edc45d864ca8bb15dc2e2545b8c9a09ac45e88e7102d51663bc94578c9a238c47988baa8ab1dcc18e54538dc60c62a28c7b31121513e473888aa89b0f9ca25c3e5005d51261ee83d9005d4f469e8888aa88f22bc47b5445856a0c82a21c5d70bb200baa20c49f0b0214f242fc8c910bd50fe0638243050d20e639e813705dd207e2e6864d117a1eb440b88ad11ea09cc2fe84390f151ec62e68839107a1eb43d88817115a2304139881f0bf950f637b84ec903f10d432647b58f6a207aa1dc5fb10332064457c8db115d50e611f826aa75f4ebc326543786f617f2a1ac8b1119221f2a0bc78b282e09aaa19c52128631934447942f91922302a16c65f0cb60c629e5d3cb0f1550ae152830ca85308fc1528314a84f124c2635425893e1cf42c0813709d9508e24f8534a84314741fc941f911223cc42d541d9112506e47988e2a833232440d54179036232447c541585fe018c3dfc833059f231c3df42c5858a1b8c1675413893e14da082c107020a1be2a08c2af06314e6e15682ee89ab1cec9cd44cf899e135437c540f8baa1804335540d83ae07bc38982c8a817075c0f75409846a18d2226c04f06aa0f5c1c8400d801a11341cb8395088a0d3c20c444d87620ecc20c400d889a4e62000c00d000212ac1b244df809a137aa03c22905f550161ed866a89bf084c016839489bb137c26e86f8a807013c1db8082816300e4058540191ce22b23fec8e10ff94ff602693fca7ff08b402681d704254ff6109801701054fee026822f0429214646f8850a7f31dbc39593f2a7ef1edc4718778a7eb1d9441b883f0f6e1ecc47188910a3e1484363863d0ef14fce3528790a7e30c4c36b8522a7df1db4340870f0ef94fb61e08082a7d71c143b3872109264fa631c877911c61edc41b88cb061a192436c46398c7218fc36c830d27cf233c46d883a8f5f0d8c38380ab0b96179c45187af27cb203442e93e3a7664f8632583faa7bf01dc28853dd90c219343d988c2a7b71a9c23153d982de05cc01753b1893e1dc49d8853d07ca0e4a9ebc8f3106d4f56100829705114f4e0e1812f03614f463d688f4a79f119c1e483f8a73b4e7429e53cd871200ba9d9c67927654f2e9db8310a7931a142a453c7826e139a9e2c2af05994f0e2e985eaa783077c1468256a77f1dc41ed853aa77b0dac01753bb8ee2127c2be83e10a694ee63b8849f0afa0f8429e53b791ea4ed64738838a76702ac12e53b187c2127c29e53af91ce22f29d6c76f0f294eae1528312a7530ad415d8212a74f1da49d2c4950a394e8e47988f0a743024405a539f8a764e7625284a7005d4e6e2ea86a1041a18329ccc35507314e5e39b8796a72b156c1e4837b08754e4e11f823d1849) (ReplayFast.packedGroup 6 0x151c4d19087202a40ac7ac8fd31e5e08a4020814b0b3e021c3e781bf04be3ddc3fa821511aa0b4441882fe9347135c4d184d320d9268e023905f1f2e40548158f591e5e00dc1ce81410452021ca0a87cf05a2500412f82149333032c03387710ede16441cb94db1e6640b480c90711fb23d7401880870452011c0a587cf04be098c8008047042a0844168802d282a0dc41ce90628f9f0a4c41388970f9e02ea45ec6b50c4218cc30786670cb622f428685b108fa140ca6a940300960124026828529ca26647c08f9b1e763e3c13184391345266602489991ea2539c7ae4999a9ca012c37286f1009a0bc432d866700920a1480694e7205a266480c54e7898a539a806c04b0dca1bc402682f10cb6199c0248285201a266481054e78ee21dbc5388ae70aca2b12a72c04d0092012c7a18f7d1fea4004262843914e13ffe4f3879b13fd3dde80a8f5904c63ffa45ec66f0b961dc445e848f0a8e176c1bb87411eee020c09d850902b605543b786f10dca53943cd905f1f2e40548158fd3006e010c11480db29ce0bc4a008d5906c25052a72d05f1f2e40548158fd301b6539402194e78452539c12f8293104623544188300a9cf00dc10a821105a200b4a0a8395073a41b2a72c6f10dca0bc4a008d3706c6354aa00cfff1f2e0b6c8154f778cca196c024804f00d2118c2c58510917b1dc43b787630de21bbc37286670cb61dcc23a8f7700960124026804f00d20bc4142851109da154c45e8aeb0f362c024ccc2db04c6266245ed4e3117a2c6c5848a79143e279c19c86910e3e0f4c11f81f5103d22f63cd8b4113fe28ec549868d03ea1c9c11f83d30bf6500445e54e3938a1e6c4d754e181ee04a2a6dc76f29b6537ea6f85550aae156472654dfa9be39742b08eb2a9bf158c2b28e42a9b71dc43b794db1da2537672785671d41536e3b8876f298e5366754855b1ca9531e2ae855f1c813f0e81e86331f76196c7e194c70d79535e0bb81aaa9ab1434a69c48d0105531e37286dd0eb6531c333865b200e0d240ad80f10106012402682871e963fbc13189bea98f534ca638f779eee020a822cd2b208a3632a69c76f0de21b943b9804b009a2d6451a82f5066e27eaa67c71f0e4e3632415c8db1055533646d88cf0db1532e46a88828f93237c3e454c9910652c646a87f4a7434e84a588ea6a743158c2b38e529f871b9436e8fc30eb540fea4e883c9f8740f431986b5207e3eec3b78b5929824e8477a87731bda1bc437282a10106055414e8d191f860bbca61c3351b1952ce39284c7286a17e29d0cfbb0ede40fc5ac850d295940fe81e86b50c4218cc30789b30b963eec3b886650cb640fc286850329865324a5687210ec6199432d8773009201340278a35167652cc22e86890f164e8454647c591c21f12a64cae32959530e2a994c30ac615945718e4b0106039422f54c38aa62bf475380830ace039422f8e52a07f1dc43b9903f1d9e373457e94c2a07f40f43108fbb207e3bb4a64850902aa3ac42b1871f0d121dcc6eb828d0ec61bc4372829d190a340c11e8339282e07c40fa82f11aed532658994aca07f40f435a86211f761d8c37886e50cca196c3b9903f295a40f431087730cb6199437286f10ec61ad481f94c31f7618cca6081550ee60a746618fc30de21b943b9833b05de34aaa61d03d1f76188437886e5298652b40aa82ef053a4feaa61c63329821ad4a598fc2a983056c0778082a9671bc4372833706720bb414e8caea74b0cdc822c339195d3f0e82285a71f8540fe2ac804b009201340278a3516760bc422e86890e3e27ec546833707a61e2c47a88e711164e9455c503d8dba1b943ac49b38dca1b74a5789b29f771b9432d86dd0c621adc7d2c3bf0ead2bbe078808293673eec4d98fa50dba1b943ac86330c621d6c577903d16522caca56503d8ee21dbc15094c3296e1e6ca5f8503207a16ac81f856315a22b3c0414aef93663e9436e86e50eb218cc318865b0d7a52cc57781b5069552ce5948b2b2966020a7ddc9b31f4a1b7437287590c6618c47dd865b0ee6289451194c12992020a7ddc6f10cb61b74164803b1f762cac04194ad29931af4a59c0f106953eee193832916d93e964d986f10dca1b743ad8af182b20b224d9c6e50dba52cc7d2875915e253244d986b50dca1b743ad8f7782b60d224d9c6e50dba1d6c0ad81551eee3eec3ac86210c6218cc3b786f10cb61af44d98efb299e0b64a6554c995e21b7437287590c4218c4319875b29663e943b7865b15de1af415094b713671e6c4d94aef8dba1b943ac86310c661d6c35a8aef298f03c41a44aef8ee21dbca5b8aef0f3652fc28185bd0b623f6423e94c695e306d436e86e50eb218c4319875b29663e943b78af129923ba42d394cd29a31ad41a454cf8ee61dbc6f08b2f06461d8c37886e50dba14240aa81591d763a4c24987250e0a4fa41528d810596502c17854cd8ee61dbc6f08b31165e1bc4372865b0d7a0a74a5690451a1a055419a94cb85de3602a64c76f16622cbc32d850d296e52b424686bc95e306d436e86e50eb2188431886330eb61e6c4d9834895df2bc45778082a98f158c2b28e44a98b21b425849b386461d8c37886e50ee60a744d9850d0a1205546e88ee319fe3aac1778e850e3e0ce42498d710e0a0a949f449b3854226cca5fcb03160a020a4d9c7712986)) (q (ReplayFast.packedGroup 6 0x1e2aa78c5cb0b9a3be2a77c71f0e423afa9e3c577278d53a6a74855f0aba392aa74ce5b0ace3ac296ad39125aa17749be4761a9d21d82a76c72f09ce1b843ad54eb8d221a2468854e98abe156472947619cb61594767475f8ebe1b6c3b054e7a23e475c0c292a8a9930ed41dd83589e77142c79d543b82f2061486753f782aa1d6a9d4c50d0b89479634c83d708bd47868f481852269453639886330eb1450e8f29143085a478289bd17726c210b49ad50258096013417a4b03a29a42340bf913693031a6423a86bc91e31a6424086bc919f1cc4460c12f05dd22c634c863108f61ada2fac03d007617d43bcc323058917d63b1807500e601940378071204a0a7434d86bd1f0218849d4860f27f217d43b2803f0bd61c34810907105461bac37b875b116219dc460867700de01cc038807527fa4fe414e869b0eca1c0c467823d0ef22604a1583131236057c0b1828905060d2447889e093031c0c41bc76529911de63b2894d0ef2238c47988370626057c0b1828905060d2457f88f18cd2067c29e48cf80ea01cc032806f00e24ea49fc829d14720d242de943a91631d9401f85eb130225744bc899112b2173438f86890e060cdc9fb88eb11d2238c46488db11e622c446788f113661b643c584c312e6140c4b648c1944627ac58f8b2f047a0cdc393942b0b9a1a2441e8841119221243cd88b1118223f458189b30c9a1e2c23e843314f94fde01f85eb283625e29d4c29d0d36090c14193fd27521cc4a2282ef032a0d22812c5f5007e17ac01d8065002e00f4039876328461c348109071058a0a8c375820f06461d649f3860f204a3e3ca4c93f729ca265c19b89c2a9cb0ce419a89fca93325644aa833512b940963b290250cee4fdc11e830d106e20f447988c911c622c4a72949913615396a7289eb163e52c62e694b0a9cb1d94a4c54b18d1a1c9ca5853f78cee1d94511899d138e289c2e5870303ea1a3439385fb27ee22aa812c98112b225544ae85cd0d1a1c9c0fa823f2049536e39882eca9934fdc41b54bb83960d22a58c1f50bf550ee3cd8a1c8f6f1edc41b44d18dc213443ad54238e1a0abc810541b8e0619bca00c7650ef14f9e2ea92c0901f2324407524387a64e9a8d3c17f1f3d13ae34c84eaa1ab490c86a817f234d4b06310872d1f75491e87981f1051a09aa8afc69908fa1af2879c62121b71a5435c50c78936158c28f486591922192843d03d21b605fc923503d82f206148635021807600f416550019ed63c840c28fc08beb17d4310903d20421a6c14e86bd16724fe45aa86890e3e1d9c038806f007600f403980750e1a400416282cb13f24ff4191832d0dd60a0c1448a330eb608e4a1583370b7a21045888849018e23f4545855f0f1541c63869000a0db1dac11f83350619418e398905f855a0bb281ecfb1204140b645188db101940862fa8621167226f4346860f007e17ac59485cb007600f43869001058a0b2c4fc8323065a0a8c39381f5131628cc2fd823b0ed60cd481050258bf6408681f830ca033197c35e5015a83220f2806d3e70db1400601d803d055a0b2a138c68d0e4e07d4a1d8270902b23cc40a4ff98dbe1b9c3ac4ff58436400a7ecc69908fa1ada7e1c455088e1ada2fac70d0be93eee34a86068beb1d8c2fa8b551f1f1cac40dc6970f2117d62fa8a8b0d321ae435b847d16223e3c38a872d0e5e1cc459c8ae113f21a242ae8fbb11f2232440d8689051a3e044de898b067607d411d826a9f771d9c3c5833b1f0226f27c7c03f0bd62ca42fa8a8b0d321adc23a847d00e201d43b187570a223e3c52f803f156a0d8c2c5855126f93e3e58885530ab2157457d8ae10aa2508a2fac5f50abe159c5888ae10e5e140c3ab4f858e42509a2fac5f51f031a6c14e86b88beb00fc2f58b29131617d459c872d0eb117d63398013084a019403780c9137a005c03985f504223e147c08f7d13f13e0603a8019084a01942fa83930e3e08ec3478767007200f419d81f51f02505c128825321e53e1638f8673137a08ec347876706463df44fc833b03ea1ec4a15832d14653e0638f868f0ece0cec0fa915f258210d440f4f7d8e621d622f5c5d30bd53d7615a82ec8bd71c2c31485ea8ec71d8c01d803d1eb9229646488a492e726443cd89729eef15e42e249b38d1217e23dec8d50f7a018a4d1c46f0f9f52ec0314763936640f47e187cf1346196c35e860f1f761b9436e94ad0eb605647ae87030cde172c3b186f10dba077c2f082c911460c8c46d88e90ef13d7637886dd05953d6645188db11d13d460a685a5074e06fca6484fe9e9353043ad4f4391021f5e46f87d69e7714340414f33a93a223a4d1c6210c1e172c4d148cd91ce233436c49a38cca012432d804f08ba013402587710ede1bc437286dd0eb60bc44d18f331f0a3df416b8f889e671994024865b009e11743b787731e662a4c50583371e760b6c80e4f3b809a3fba799cf33009a012479d82db1ff210b47a14f3ba04a10b47a44f33809e013481082db1fe9268e27789ff13c627c44e986890aca3ffc28189dd09360deca594999885a274a470d4b10fb51f4647087d0917b1b643bc941b11951f3e37286dd1f7626cc81e8fc30f9e1d6a441c88311aa20c63fa81be83831fd40e047cf8d6a188431985db0ee21d0445e8067019603b4078848d01ce1204244899906ee) (q (ReplayFast.packedGroup 6 0x24c058550387b6540aabcc4730a7e170aab3c72d2acd55de1c78458aaeb0cb4a0855738df20d4c1b755718e661a743cb556f914a177aab6c60f0ead55ae1b186710e0e124c256887310da229443585df098e183c1bc8604aacf187cab35569a8a2147aab3c6050c16193c3509563a8c6558c10755658e5a187c3ac556383ae17b2ab0c34f0721557e33884f10e0e124c1b184ad07e6217c439555d8e0619bc4479451114a23b42f0940103be1de2aadc6ff093613ccaa655318a8a54c2aacc3c30c09211e118820e80c70d944238062aaaf13cc26355558d021c3c3bd436d8d060db49e15553919a23d2aa8c3232801553ea2886d8aa671a04a99554d86c65382aa5c70929fa0f0c3ad554987925162aa3c287051209041095545893613cc9d39543898e550643d888caa7f090c18c48278f76209c149553d8c2252463389490a66f1d343a49336a71f4e3c99854e1a9c2505aa9dc8f5289e505aa9cd41d280154de33b9400aa6b04ac3eb87aaaa671c3c9e155318d0a1deaa97c6550ef554b623983d708b154ae3958796aa531c9447c952911ed0a6e14d8297010554a6a4e887b11a2131c307952789de1d7aa92c3cd118d548e35293acaa43177ca8fc4ad10ea229aa8ec6850a861dea473c46711cd546e39a93f2aa3308fc194940129260c42a8bc865111d5456351878ea71f1d2c9c755138d0a1e02a88c4d30a2d543e24d950d879a1472a81c53f0a6951663b2823f06525162a0ac229282953f63848758a9e70f4c28e54e1895a5356438888ca9671eec4138294a95715aca53c49f0a6952461b185dea91b08fc18a547b8e5651de3518796a897218c43d84c6a85308ec462445b8cba116aa10c34f0729505e1e693a6903f1a4c40f47b18d261ec2a06c0472a054fc63b594a6a7d31d9ca0b53c78ed250829d8c76527d14eae2e694b2a73b122ca6a5395879a4fc2448c76b1121431e3b8939c8c7700f4a0646398c7618e2138c5cd04e140f6392948c93671dc4a2549038ede51ea006c04f001923ce02793b08f5f19e43d748e78d164e5246fc5cd29f9236e3b394f291b31cf49e344d18dd2134246ac1872079234e02194e091a317344d948cb8ece431a464c76b2955231e3b49490917f0cd4a144001874e0002188c76b0621177e2e585de823700cc08d45f98b9a17e20f3c03503cd079601a81e486cb00dc1b24367806e0d9a056c031015902be01880ae8257010c0954129808604a2096c0430259049e0218126823b00cc08e40bb808202ea05ec041017907e602281f883ef01140fb411f8066047a455c76b27550dfe023837e8703011c1c0437d808e0df22fdc5cd0bf521be473886e913f23cc45f487791e622aa435c8f310ed1e9e46387a6909b231c4264807918e201a412c8c710491f3646387cc90ab231c435484b918e2152424c8d51095201646a88048fb723543ed47d391aa1f4a409c84910251fbe42487ee90ff227c43f4875913e21d2430c89f10c11fb644f87ec918b2324a3b48a391b62362438c8db10e1213e46d88a2908f211c42748b9908e22e2443c847110d22de423890290b3211c42c4897912e22da422c8971089209e44b88269013225c4044801912e20023d2c8df0f49210e46f88429007237c40146d991a61b62461c8d10db122fe46586d88c9b231432647c3918619323e0c8bf0c99018e3e180628f771f0403147b98f76018a3d5c7b900c500463d580108f4f1e9c00847a98f5200429e5c3390d221d9c0b1823f27952106420884911fa1e2a445c8f511ce222c292430d8ed60c3218ac76b06290c3e3b5830e86271dac189478b8ece1e2a290c7690a4114963b485248a3b1da428e451f8ed2147a291c7690a4517862e585e08bcb172c2f245e38b96178a2f3c5cb0bcd0d560278354887f013c21f54c98bae53227c7c76f1f1d206e3b7881aaa171c348104fbb8baa3eea8f2c47523c9260633f89808ec71db43b147958ede1e52a39c76d28e51e3e3b7878eaa1303ac05854638ba6518aa1fc6a7287d51063b89440a8271dc4a0954118ee65042a05c22d2815541e04880b0841f01341074211809a0842109c04d0425085e0268216872b013c1ca4399809e0e621c9c04f07250e460278390872f013c1cb5399809e4e623c9c76f0f251e463b787908f2f1dbc3cb53978ede4e5a10ac04d042907be01e81ee8a731dc429c45378ee214da29ec7710a7914d63b885348a771dc429d477f8eda1dfa05ac039016907762ec81dc86b3175c1ac412180760482064c049019118362ea860c8273012c09c40b3807202ca05bc039016d17b62e985ec8be3174c2f8460b8baa182a304c5d50c11181e2ea86068c0b17543024371807e0dc21b7c03f06dd0dd601f837486e700fc1b94377807e0dda18cc77306310c6e3b9831a863f1dcc18f45ef8ba617ba2f9c5d30be51e063b687808efb1db43be477b8eda1deaa7dc76529f553de3b294f68bd719ec2f5548f8ee2523aa30c04d28c1541628a85c48f4b1e940085503873e268a8f5c09b0cd50d5e1ca85d706ae1be2858d0b1231205fc8f555018cc6092412386f929ff1284251802e8143198c33080a1288553f634485fa887f10fc1aac35507254b062ea820d258153ee3b4876b1b9953e638586290ead53de3b487671dc1525639786990baa1884a4a54f5809e1392a79c68d0e3e) (ReplayFast.packedGroup 6 0x5cc0b79442a9bb1e0ca6f94dca0df41bc84084bf1f315bae081809128855ba636f877aadcf224ca4f830eadcb0f4c29056e38a763b32b70c6a30b1e4e5ab6fc5630ab236f2b6ecdbb0aba371aa40c3b729015b6e3dd8835280d5b663278657050d5b5e0aa84d92dab0ed428a548184625202b69c34f06e55b464268884ad9f0f8422f56cd870e020a96cc26925b10aee15d824706315b2e30688470c094c0e3958790a593445c964825326055b2607580f308395606078958086d319fc242836908395b1e35986ad0cd55b16025804903655b0e0ba96af91ca585a5c3cb87063d5aa61ed853f0a71585e0ba8b870641239637b88e4970f19a41238249218d2de630e93c2922f585ca3e8b8d2d522e0cae789172d662e2a48bcb7916fe585c48b8919170e142c28694ad2d5e1afc3198083039e0d22b57d61716f22dfc5c3850b1232245c28694ad0b7a0d225c3d6af2b9e2e2cb35891712325b04246848b08fa5afc5bd875f039a183c31086b506962e1c191868b2d5659e6b52940096f3585c48b89192b9e2e2cb5c8b8d2d521e645c18b890a065b04243847d16f22dec1e49678ad8317140e681cf2d7e18c43af56bf810618cc3af56798e5e140ca7c8b852d5e59ac232875f16fa183c1b19678ad7b0f5c23a9576ad671e645c45617ac2e5acc5c656bb8d2a188435b5617ac2e2dfcb5cc73510355ad633e942d866250b2b0bc5532d662e342bd85870b1e2e0c5c08b7b093653cc446887b09363e3ca518b89170e0decb0b56b3ad66154c2bc857116f62e04b5a95952d6f06641a256b5ab9e2e2cb35832316fa490ca2888ed2d5e5002acfd59f2a1d5aceb548b82ad635ac43af850b0a1a1b06a5686bf8d82193c35f56b18b621d7ab57d5cf171619dc5ad56ad8cfe121c35b56ab8b9a40f2b54c79d0f362e245c5832f2d4f1c24a3956a590ee238a472c53d07ce2392b51c49f09c55a861c7873909c55a7e10582f083831ef40e0569da8da05d4b4dc66906415a660ba831aad2f18847be569587b65102b49c3e108b15a462b59502ad1f573c5c5568d8cfa1e02ae7c7112b9d5a2e30e86950d6d5a265c696878d2e526ab42c1c50a0a1712b41c6970f1d5a063a484acacff22ec40555cf8cfa573ab3ec57903961712b3dc8a5111d59e62ef83f32cef218445356758ade1e5ab37c3bd06ed59aeb37966aace70ccc3bf567186f64d6ab37d66f17161a04ae8566f8e0a2df2b36c6290ebd59ae5c2870716f959a615686f8accf1a14ae85665847a2d6ab31c1d7041d598637582c6acbf15ac271565d855e0b1ab2dc12305dd5966398939aacaf0de41ac565582b21442ae2c7732b89594e31985f5010559463aa87530df1593e0829646ac9b04e4086810b0df1592e327865d0839108e21186550835101e20b84070cd5592608d82fb106a1f52b23c157024159163eb8126ac8700c406c87aa8003000405756418b6e1af2b1fc7130be558f642c87e088c30454165445b88b6118291ac047008648d2b1dc07d0a2d58e603b8516ac6f049c00781f6ac6b193c32e841eac67056c28b56318e6e1e4aa1ec73d026e50f4a35562f8e761a8410686068807100c208866a85e7089401a804302820b3a175c2f30dd60baa095c14901ee12fc095562d94d6159454d562b888e0322b14d49d11851f4e3e987caac4f00b40f7410f821e1be2b12c103024117a62f48372912b1f3444a5623812202cab10c2db03a607e23ecc11b0fb204a2b0fc0ff02d204a43ed87e2ac3b1bd437382f0a79b0f842c2853c826b04d49e6545f807e517ab0dc49f09cd58662ac8cecac2f1c6c27b8555098d585615293b0ac2741a47fd85f7210558463dd88970c35583e24d84931d055836a7f84e6ac171c649d85609822600bab03c23f04dd50861d89420ac0b074c0f25603a7860db4a1056018156064aaffc493096157f607480b6abf7046c3ecc7d10fb157e61ac802eabef038405b55f5a7921df2af9c6910f1557c6ad984acab4b1c14ad255ef84864fcc3758320abdb0caca9bc7052a6d57ae18d94550dd6197c3c855c78ce2571aaf4c3cd07f5579e398959cabcb028c20e55e38e6e1e42af0c65f0641577e2d083f2aadb13bcab655dd83be0d6c2f953e98d224fa2aedc69f0e720e3c30255d98d9e1e2aaebc32d068950b6388877c92070cbca1689030ef9575639b93f2aba71c64a6655d18e22573e199877cab9b0adc10855cb8c7e5002ae4c4950a3d571e1b185e6ab8b0abca809410ab870f4c349843cab834f4429055bfa8ca19aaadec32902c6560aaddc5032b4d56e639c86f8aaef1a7cabb55b78e264f0aab3c70b2acd56d630794b0ab6721bc43c55b18e561e4aad7c08f005d56b69d6865f282155963859564ab570cdc194889182c62242ad4c72d2b39569e397959cab4b19d4a0055a389e61322ad0c4f30959095e33b832b04ad567e33a9538ab3b1c343ad559b91b6511ca5855998e72181a416c82d05c5565e2e6872729995656157831aa8531a4ca14559384925152ac8c2432ae9521ea4381b8ab1f020403e8518ab1b1734393954eab1707c4306546f892651baac4c6492a9d561e38682c8ab0b0a941875583a7ea0c3aac0c0e90839240e3278657120550b636d86e3285a1e42abfc2af0591555e24995568f731f443dc557d8d060dca3e7c493095911b63e7846caaf7)))) (q (q (ReplayFast.packedGroup 6 0x1c0c74d580b8cfa206c36d877cae4f1dacb93482d83ea20b4c04c6112961601e281849f11b1491e92393e6aff31354b1783b707215a4624f969093671e0432a89b2a9a7122ca69577983960d1a40fc767103d5dc62e69770aca718c4b294365874e0d9226ec3b109b9018e1ce8062800b011c0025649828e5922aa2c71b2a8954063b9950086af013c1ab53c7879a4f1ab6fc6832ff11f3e38287ceadbb1dccbbc412b874204aab01d6df2db955363419602a9c31254a70538f8e0e553299bd337271d18ee116863ab0030a94c00411f828e047a577c04b15dd10462078410aa2b034ca8a576581a65d921bfc3a906fd5d6e0a1975aad0b15dcb4255798ada55e281ec68b20795fae0aa97eaaefb056cbbe57678b625d9abafc3e12ebd581610d960486d30f641b456ab8d165aaab45c67b2d155c7e11981ee91bf1c7c46f48d3827a234a468c71f11a13d763988f5c917f1dac45f482181a20a4cb8f882096ef245c5bb444b811e112ab31c22d2cc55cbe0ab962484ef039413b56d387625b4a070c0e12e5d60161dd9700aac30ec4ab0443f876610fa3b1c6530ec5502e01e940ab0071a9c063828ab00308f419b830caf8f0accbe357ff8c560db2bfed78d0c095fee2b28520aff31874b45840927855fde3368c610cee574474557f5a94a0c4abf9d3d10f155fc6314870b1ef95fbe39d860cafdb0f0c28c57eb89b604e2bf4c0ed016d5f9e1df8514afcb010c0a187bcafc756dc0f757e18e1617b2befc0e5019209dc8f557dd8b161392bedc24504fe47aabecc6990d76195422f57d7af2e0482beac0eb2a0d5f4e32f866908c55f46076840f2c455f3e76887991d9d5e760ac979d02415f3639784ecaf97039c06453ed846e4fb2be4c09f013a19aabe3c2b1005d5f16073848eada31a641eb867f0cd552f633a83cd07e52bbe0a98aee85cb0a9417294bd06190d96b688364af870f241f957c18e1254c2bdfc6e10dd21d6a268c4e50e5e134427157bd8bae175437986e709c65eee1d98392ac731f243eb80bd0012049a144c07b2c710a06144865f05015ee62bd858d1c855ede2c78da0af6b0abc196958688231dc42088091291e5da2bd9c327175555f6abe841e8837106c20f86832da55ec615a82eeaf5f0a74a54410782ae0484b1281070a755eb60749506a8bf19fc11b86b528be1062bd5d4e91de94e0e8c3938b085a4e0abd4c6950c095e9e1bd86112755529e2c094a6af4b161c3c944dd89ba5582bd1c2cf110a13fabd0c36f2f1a0d4422c579f810201f428856458cf617b2088d645105d043e088810eaf3b007400a8159077e020abcdc3b5010554560459514ae6f03b4b9b484d8b72056c28c4367ac7a0e02095c4ab069a04ac4268366af3314ac2a55797804602c2b68d6d109f95e5647081beaf270ef41b95791876e0e52bc7c0e901615e361a783b106dd5e2e1dd8510815f03641f880aeaf130504115812705fe5e1e41a87deaf0b19542315783810e5e0606680bcaeff18a433d86b8aefb0efc2de8516aef7040cba957798e1a0abc2675777802a007404157758026006c041576faede0482082c10502415dce03b807b0a315dc646688ad0bf95dbe3868104aedb1cbc396839480c7011c1a68062aed711fc79d46078d3e181abb4c093012a19aabb3c3bf02aa135c2885765885e02f22f4c3bd0bd15d8e13480baaa2b10b405e437f869a17dc1bf444b81c202c2221c443089619aa2c4c5892a295d8633d8fd8aebf161429a575d889e1154335575b897e04a2bacc07700fe19fc2475757805a0e2c1084ff5843e3fd21aac3b70bfe0d52baac7bb106a0beaba9c15902415d462298390a7bf01ec9ef574f8436074c0f3400590960b3c002837c9063036c418574d891e5d2e33f842084ef026413b80c8a7db03cc9f6509b811602ea46ac8d5213605f48514fa39f4606240be8f12ae9312fc7ce508ba10616648455747812e510ab0ec04b009a5872ba2d0510b324122ba1c0cf1ea55d067b181491f995cd609e80f7024d0bd637386f503360bd27fac2d705f53fa6b9a8ff51fd13dbe0a681451edd3e8e7d1817b1e3d5cfe167874f10660c02056c08901595cf60ac851881bf037c0688f52ae770eec1b9573982a204040905737881e02cab9ac22704423f72b99c037006a3f8ab98d731030e05f47b057319ed205e47d14bbf81aa03747934bbd977e18445de572dae5a3c7c0c28f68ae5b061cb96572f811e0322b96c1891e1d5bf61da96fcae575cac7e68fd70b2a3f2ab95d72b20ea166483c572b8b46167484057299f8a05e47d35727918a20f4189572589563dca7b5cf6b09564102b91cbe11cfe058c6da57219c0237fc3088dfcae3f1f2405d571da0521d3c83f571b8bba3f12b8cc13f0251213642687dcae2f011c0218f8cae2b2f7c3088bdcae271b9c37985d50bae13a4273844507255c46b8887490e96409ab88d02f0e9a420ab87c0c108bd5bfe1e196fbadf65bfab86c3132e17192c29155218ce20d8ca905709ae063f12b83cf630b4a3dbab82c49b0a3d5c0e2d39058ae03174c2eb8372adff3f2c2d08fcc912f225c3dd56fd8baa175c2698394adf716942d39074adf315649e556eb80765baab7bc6e70dea0bbab7acf2d030a3dc2b79cfe10bba407a418c7bd10615bc6076848eaddf18c435b4fa58dce1b7c1e08fa4addb) (q (ReplayFast.packedGroup 6 0x653e44787c787a61f1aca5c799329663dcca6d9351bb1652e2a5879931ee3b44602816332923acc64395ed11c62224c5a95c930a239742a998231c3d65261568838b18312543b295c927ea2234c608312b28f500431e9836b28b0a741405943818e06c2c9ec3e10b0a1a9c063946732764f5423193d3327a1542ca0c54b26c564fe33d93c2b27b0ecc23b8082b277604429c853502e605bc374802f3273081c17659378dee621c1f2853cb26b0ad4c96832d2b2255d436d873b05760c6cb2e8657059260bcb9c82eab26760fc1b5c36b06b164c630888deb11b1734c46592f8d1217f2c96c2b5065a4e6c17697390c7551c6a1488ea8a271cdc196939b0a26068ca38592b847e0c4a0f6c71303da0b2ab6dc2292db540de380849309e61c6c81b94ccaa8b0decaa259298e7a127c09b858109cd621e15b9886b24f5fa4c2486bcb24b02ac898592397760d8c5fe59218b02504ac8fd4931191515e2e6868b28ad6116c739844b23b0afc37c591ba76a630c9d742cd807a00ec16659198dae0c32c8bc38f0e721a7cb65591590b60feabfec6952ff9516e2e6868d03ea516a0f6c1ed03d60842c89c5632ab55ff630e97fd27851fee15582a90f4a1fec0f25911a8a2505ac87c5cb2019544e2a19512b21b07d42fe590b8aca490ac84c46528cd23363b593b51199641e06391e4894f523c253853ab20b1cec7dd58d588ea6354c305903845a0842c7ec69131f94f469e894f2b20360b447a58ff836206b404b80c8b1fb1a3c66a589f87761462251c5cd07a66232250c4e709ca1bbc37984a30942013cc4f457f8e6a15fc3c954778b0651dac7dc7372f494fc60b193f0b1f315fc3c758f78e6e206ac2ac58702ea6152c11c47530452336c6188ccb1eb187435d58f38aa63a8492197b8894f1294253989fb13e19aac30c67f08ea6182bdcc58f2f7163c61bc837b09aa3bb2c77c47507ae1072c51c0f7027a628ac3fd7c930fd43060c590c0b1db60fcb6558eb87760ddac74d3dd2f8561c624a9870b1cf00fc01e85f2b08b6114c3158e58aae490a9c7c495271d638e1e49890b0d3124cc3458e18926568ac6fc4870cfe14fcc6ec3db083d636e43884acb0fb08ecc3e88eab1b3173434583d31189635e39d82ecaba71734ae953c1a78217b2a80c73d2a016356225845cb1a75da405a586f91c62224c28849511d221c4475885f30de57a2adbc67b2b6d6346bc693c2b19f02ac88f58cd8cc21be2c58c2a50e0a62c2c45c175311561e629f9878a89b0ac4a2658cb99fa083476d584b8af2612ac64c69f0c09631ebe386f8b18b1c143b2849330d9630e32486d50619630632494ccb163124cc58561b8a061cbcb0d58bfa8160b2ac5ec17f21c962ee1b197c2a88b05d4a224f6b9ed64122c5cc3a72f45612e239984ab16f1cb430258b58ac2490ac59c3c91189552641287dc8fff19d434995488f8f1a4c46240ad8ffe1f1c05658b18e524ec2c57c16330c962169eb8889092a058cc4258ad82f212c2c55c04d009e1832403c1f7100e1f72b0ac71d2c2962a60408210b14f0f341fc58a583ae0842c51d5fb024d62860198037096960ae39285cd07a615841bd982b0f8561b62e6986c83bb0adc0ee589f848a0904017589d87c2519ac4dc7132ffd626633985deb12f59dcaf45895a93a07c42fd5893895a21d436c58918b9a1a2c462463b8c760b12c47c49f0df15a8e2b596a2b11b1a2c45d588b8ae25aa2c44c577026e06b2c43c2b9005d6216291864b0621568624995a0812302440bb5883841a0bb2c40c16330a15c3644493d72e1961fe0878176b0fb203c12d587b8ae26042c3cc5712d5260449ec5877afea6142c3ac83b30e7148c32394ccb0e3619cc28586f82fe12d2c36c725299961ae42787c08f5320043d4586989e612c2c33c76b111a224ca66949f0c920c52c32c49507a6148a8e0c3cd2381615e1eb9856a72f1a949cb5863ac7e618c2f655a38e36568ac31c3bd06dd61861eb841ea80b19fca02585f8e723eeac2ec0ab0cf2096a92fc3c907f54706a189850a1fb470492f817f21f9616e33c88c4b0b30f4c292585788e6117a9dec71327796156190865f0cd21e5c374853cb0a7077cb1f4415a38a498c0bf9100880b101420a866ab0a31254c26584fa4e24a7c0bd910ab09b0f34291584b87ae519ac24c0eb016d611e327865d08310d461a88374a77b1a0c9e193bd0bd961160f5802eb0875da4a845841a39a49c40bf910ab07f013c1c6802eaab31454b6a9558b07b197429e583b81da541a994c209005d486e998921b098a4ca2c1cc09f0122107ac1bc4950a4560d60258049036160ce76f8e6f0ac23b12c18c51502aa0baac17d463042151c6a38865f272d60b63b4849511995abe0ba85712d5d5dc639485cd06f65dc436c82e1305721fc26658298af2031c0d753bd83d64ef2c13d49d0bf9609633f869907ae479422c844b2da61072a33c6a728cd608e1eb867f23ca112c20f464d879a1934462949f111e4e52c10c09101695976157965d02060b22b2ec2af2cba07bc03e81210591598636d9660b03f030422d4b8782ea2e1a0eec241040e0772c0ecbe11c0202ac632581b8e2e1c8c6aa58198c1e605e14686beb02b19bc38185e0a89b1bdc159944d0a79604e29b8539094e0f9c0175811894a0f9429a580f8d3215b422f580d8dfe) (ReplayFast.packedGroup 6 0x15fe03099790afe0cdc77a8eb309260cdc19a8d05054a1c743b587012f6e3bbcc3688e9208d5ede3b5904711d253342e58ee92b4719ec30e8f80a08f6604602457f80c215fc6bb8337066a3bd4a8d8d028aff15fc03094fb0e821c741528337066a2c5c58d8d050b020a74ad18eef0b9a411ccbe8c0508665bb40b781730652397434597b71c3e19d41e49727047a321abdbc69b093e1dc41ed9405294e08e4b2b903f1155568e14e809c91af10dc03087011bae348c3b2871d2826160c6e384950d2e1e54bdb96b90aa60b741698dbd2b4613cc43c886b289e235cc5a94170ea236846c9860f2d4b11d4a3f5497ad4a52c2a09d9711bad4ca6353838f2fa6525a823c49f0a7a65eca09409d8d36160424f85d51d9e0e3404e85510a6a504c33483e702de4ca4141409d8d361dc41ed940528820274120993a9d9f1ce42c0849f09da138c30281312fd910de76784370b07161c3ca44378b06018421b9047328235da823c7410a1e1dac38e82a532ea300c77a8eb1208e20eccc39801190965d63cc9974886f018421b9979a9f635da21bc5831d9e1c7415299831dea65f421b8eed0b9a1a24cc4830f107a20eca4f949d105623f43c58553330a340c14e84331cb6662ccbc8e1cb3171a6c3448b111626127c3b883db294e14f40b781732dda595ca0259858e3a6612b2bc67f053a09047c086bd005e183c20496570bf16626cc38c02886f3b3c2c1998332fa3bd460182a50e3a1c04cc3830f107a10dc70e855120964eec72d868f32f3659c64244379dea65e472d868f190a3bd41ed94a70ee2175434a9405047219fc187949f11fa20fc3f6883d2832229441d873916222c4c24f876b0f16154cb5e853d1cb65f240b799891a06092c0ed8fbb0c1e187477385cb0ce6177c2f094cd118a12a421b819104a6581acc4c67f0d2a0a7412086bd307e00bc2048358b30f0c946425983854a1e64602832932fa660c187598583ea52c43a582e2b307527c4779981abda321aae5d3b50f5a572c186597f917e40fca58597d82be5104c90997b87b61542cbcc57d2d7965de0af9440b2eb30147599973865262c2aa6c83b117d160e767874132e6374ccba8dd90afe143c6de849309e64d8c2a8881b0f2a1b6c2a985831b421a2c1bd97a727564d5c6e8860f2a9965d63cc8dd6b2e7375ca519970b2db0a041189546963319ec58c596b8782123aca0c06129f5411e3809046ac1708fc58a54fb8f3235e2767d4fb32d63b3c6eb99731b8d3b3e2a5904b00c21c04b058d771d9e300c38e849502c65334c33883b32d9582e03087010f32582c6028d791da20ca424a9614ac171c043a094a32c1621fc24a961506525ae4287994117d1582e03087011ace2e5c6b984950652582acb9d7b732e31e646ec57b7892a1c04a518dd32ba62234b5c87951b7a62d4bdb487fa9461c743808ecb2d721e542e68ea10aa6124c27986d910fe163c263837b1c9d65ae030874132d665c41528dd70f323764b5c850f1b7a65062799940b2e335dc5cb8d230652621447195ed185d65be0b1996dae160c52cb5cdc7054a359acb4c0ab30ba06440c780db023206facb3c76b047a616e1e4985aa08f124c279904729996596347878b11ea513cc85553d8e0254f2cb1c81904e55a76118821491cb05d42c088e52d394e9ea2787ad274e572431e815f2aa257aacb0c5872d85657e351858f2759657633987c2b2b70a744c05959a99a5144cabc6470a456556be48176b2a7154cc12c4753049632639d98c8b2a31a6423a98d52da61062ca6c15f0a79652e05583630ce6229442f880f29220ff4c2e860f302f1194c0b5479853a51e2c92c8cd11ea1e2a030c06106666492c9ed3b32bba12b2c9dc16f005d649603098fb8e2251caa62c701092613cc44f94c4b1e308f44625681818e1a9c9b3d4670cd20a1a95dc3632d02524281ed40b05d510ce9dd89810aa1018621992bb207a10ccc7b8ef532923ac424984f30e826524758850f18061c5c16898f11a060ce4348931d0e964d9c030834926c615444c08e5b29d24d943c5819d11f24e6ca4e873b2d563bb2030c23f06720a3435a8c8526ba0c9499f8341254e052c06e81bf0fea1fdca42885505f6018410f846f0ace4fa2c78c2ad1d622c4c588829d0d3664f41a48e5b29d2070c0e3993b0d1e63c47c086bd0c1e0f049d580830c4a3bb281ec433207a4aeec9a8dd6a07b10cc76798f71dea1d04601854b02c60ab441c850f1d6213cc2b19941271a4a2419c81991f62340a58cc61d0d712c5634983c9117510ceca58799086663ecca644338f32652c380874131f665242878eb309e61c6c2498c0506522c5458c876505a240f4682823f25760d240e38c870cee57b447588e910e221ec25884ad022e0d6cc92867f1302397421994cd30da172c7778ee90e262de2219c6d5055210cac92cc87180a154470f80b7324910cea1483d507a21e9c3ee9735099210cc26552bb851a321c33b95ed11d623a4407887130ba095c12d84b1095a387c0ef80a3030a04541ad83db0cfe58fc162841d1dd20d0435a85dd257540f61568c05162e2c6c14e869b327a0d2472e81c3038e321caf688eb293a64ec7c086bd207a0f042e69950b277195433f96d90aa2067cc9d503d8d360a7458b8b1b1f021af430783c1207a654604186251ddd647e193991f2a6d))) (q (ReplayFast.packedGroup 6 0x3cae3ce806091af1a64b5245ed8666235c19187010f320cdc38e82a50ed617b45fc8b7132661254c0088f510765334ae985cb0c82303c604878b2d16159423e8bd28bdb0ccc46b83230e021e6438e82a50ed6660441d883f28a261ec38e87010f326604795847d107620ac41e949d066e0a943b58c7b330617b467d8573330a3b64b5e968b1c2e658476a5981866e5614c00816318f53cae152876b107620fca28987b293e23f441e949d066e2bec57e8e530d1e1e2c2a993a1039665ec79585c3330219fc2a74f2b98f6121cbf4854f1c2e659c0558f2ab303660c35e86bf19f61a5430794b11db164ce19b82a5276a2334c00849516d1649634785650f1561ee24a987382c661cabbcc4652f85589e0e585c291af1e6419988d6a8b71a3c2b3878a91af52ec38e83230e02235ca2d8879102e0cdc1468341053a15c481b987b092613ccb1383e108fa1a64c07845901720de426387872c0e309c5c58a611999589ec3d945b11ea0cdc15293372c4e1e2c2b39778b0f7665c638577998ba29846fa562797e22f4c24985673249553623e856d0b85516e19b82a5276a2334c00849318e1235e0e588d694c308f4ccd97ec91af5a442b594bb306a0a7414f82a128b611f424588d714c2020aa2dd68532ea2986530898aa66f1a44cc94f678f323d9a81bc53f32653ef632a865d0d713d9e19b82a533021d9c38e82d100c21c043a0962731265de42b881cb15e23d9c6138c7118a22dc4a62849309e653fc2e68c8d19261c4c33d86950c3a66227b3c741039615c4578828d054a1c7414f82a1332e3d9c81b8493047a0cdc15287670e3a1c04bf68325107a20ec31c880f10e2533412d9411030a3ef281bc4f309261d9c380894712922f0c99b808329fe0f0c1dd95b718113d9e14687410ae2072c57899970926624c11e8337054a1d9c38e870128b65fb4192883d107618e44079037299a096c0ac8fbd030a3d9aa2dc06900e201fc146999709e608f419b87670e3a0b443808b8b178619e499b8159058a598caa6987b0b8611f435a86ad17a60e441e4860928b6303aaa6c493054a53fc60487130b6e0b24b45944d181e057cc36954ca66f171423e86b517a6159c99b5997847a2fc4ccb8e0eb3371edcc2e4af18a7e540cbf385c10dc21bdc57859998cfe51e2bf3c5c12fce170ab13d98100c2127c2b596912ef266640e5829f131a262cb139978b3335a442b5849f053e589c530c1cb047a0a34ccc97ed064a20f4407985d14c2297ccbc59998396251c4a49978ac4f01fc28281312d0a139c272847d0d6a1acc36d87392cc25e349e196270725665e33c80ab2fda0c943db825aaef35de403059958cf651e2cc9c68f19b16606cc099918f323732cc7c4870d7d663634a8608b31719ec8af598180c21e6419b876733022fe4c4985ed9d4e0b4467d94c50b96173476a8ed90cf61c4c30e97610bda1a549e196632ac21822cc4c5ed2cc65512cc3c5cd2c5252c2cc0c1cb3301660ea3c867b0cfe31ec76a8e17064a6582cc0cafd15f665f61a5997b8aee65d4cbc84870a0a153c2e05979853e534ccbac5772d0a1714cb8c501295965be31187390d2a0e1c3025933890e170ac49c29d2ef153fe2e58363312517461bc843a854f1744153889ea89353fca249933005d63ce3338286af9f127c3b887392f9e63cc271596582a204e2c22c67b0e266112cb0d7ed047a652c41e595187ae65429e4c3292c291dfe19987112ba24f243bf5875b0ce61d4cb758d1847e4e9ac34c66f274d5f3e2ea95b8ad6f63443bd54fb8c3a1812a62c23f054a1c743808493299a20ec45f830d0302531295dc70125754e9e41b830c96331a5458c42d396361e6458941bd847e3082030c061037a0b4c9d396b51aed4e9e16981bd00c21c04a7d94a31ae651f4b5c87190aa6357424984f32d6e359c9d38879098e0dec2c78d46ad6f279c4f29960a9f7018416994faa8231c04c3442d3837a0cb416981bd2bd65adcad6511986c6412e05591188c8f513c24a85230c8e60b2169c1bd2d6a1c740de87012f9e146c3b4849520963bd42a582d31809412ebe7851b037a1e64cb28d030676152c82586910ed20cb41579411190a0c6c11c86570cd2057ccb88e1d0cf24702cb8d9710e260b24b978344b2e3321428d854b0ed265447738e5b0ce6653cc855965ab2206f2169c32d190e0cacaf69341207223a4a6682d3262d64062e59900af9f5f3c0de994d865a0abcb4c5941809601240d455458cf61874aa254578792515ac9dc3c7329963ce158944d071a4f62adcc49f2b7163463708534afdb0c94c0057b78db6206abb8c1f5107620ac171558d8c1e3e02aa2d8d10c114ca6150957a91af04c40e198fe90ff1594cb247f78cfa0a7434d86b90d7a10dccb683c1018e123a2bfc58b018e4ca20ded5cf037910de03c80bf2a8d06f621b88d70afe06f43fb80611ace1e54a5196b90aa635cc6ae858f1a8e0f4caa241bb8f4e06ea3fbc43711ae0a9438e81bd0afe1dac38087410f2a21fca5196b90aa6125428787f709e6163c24a876b0a9641f4a66888d2486147c0b18bcc8fef3ab4ac698f2837b0184cbc857f0e021c7419b8ef52ee23b420ddc7f70376016c0de5771aee25edca9b8c86af6f0ca46025771892a0a943b588e911c653344448647306e058c602457f8b0615fa823c68b2ee1) (q (ReplayFast.packedGroup 6 0x2bc432380612cce3b841ed8c1716a62d5c5aa84fb07d61c0438e8741054a1dac2c0944102be05bc0b9990f107a20ec41f88a5293a20ac451998b0fda1b4c24c8497013a346419a823f330a0b8c78382f905ee1d2cb5e86951d9e5124738983f1e021a4c0e88c9b064a19ccc4c88c509520d841ea818d0f4a06dc3d5409d96aa2d641ed94412dda05cc0b794a7093e1dc433f829d0d3610cc04e866b1ce23c1c3459656b21f0a9464d823d3311191e03084fb0e02047438e82a50a361dfc60b8a6102c619fc19a86471a32226414e9479130211947388557069206d42d45879915620eccac883e95e35a1ccb18701023a1c743a082a50ed6305c5aa8b590396664c77096910ae261e4b5495030a7e2bc4bf385c10562057c3708491064605641658c9b03d608f4780990f1155664e08e99630e3a0a9453083350f723462a2fc67f0d6e517c35e585f8ce61f1a9dec47508b120b6152876b092a528c9d68ebf0b1e565c725888d31c90b8e33f8b5916aa1c743a882e30c1e07c49de8f8130be3c0468c882d1e0d662e08e871d054a1daca6695970b963c1ca248f00b3130c9418946a58d4a526acc0c28d30b9658e388953082c30c4c0b087a4a793175434a98430d75253e2aa81632b9106ee33f811d0f72574467a8ec7066a4f220b3c7112ce505960b1816702ca253c4a581bab2c312542498ea8b04f0de4c1358e78d02639acabc3632f85524ea4988aaad4318742f755b980ee123aa24c5d316aa2d6471795b928910e3e34f838eaaef15ac24f83e127765a842db9576b1eb031c9ed58e986661e02c59c3c931d15f0e23397c2ab731dc438982b12b7161d61f29440b0e307d4cb19808b0cf65d435f506d854a41b22bac5752d051f6607b87d886e308fc186434f869e0dc2be7c4f71cf15e360e18082abbb1a6422e55c18d1e616aadfc5812f9d551634a98f4aa771a64adf47a9806a1ea4ba753d18cea62ca964c5cb0ce240e2889cb291656398c75c847d32ea0d2a888c3e10ada14f281cc76b0d2208fc4624f67abba4eca530c16314c13c7623e85790b8529863b58701092a61d2466d53b0f1520a6c92856527a117b6025813129a5178634a9544823b66043cc879d023a0d7e0308e8a84e3121431a411db3021e6419b835f023a1784243867f28f22e2c2f6869913023f64146860f0af2615c05c8271304a187460745ed847e1a443cc998117f20cdc38e82a50ed617b45e988f911ee23d41e9949d10566614607968b18122dc42e58673275d1786cc0811d0bc211f40e585790a9e170a2f0c79933020d7c08e8bf917860cdc38e85ed17a623d42b2944f282e2f8a24ec6ff0ce2178208ec35f33021e643ce811d0606146c7b38be286bf0d7c19299810f320cdc38e82a5093a444c0b1882908fa262c4c68c670e021254c38986718a2232c0e5898132ea31c2414c49d2226058ccc08799066e1c7415288cd090e19fca3c8829117e33a466c8701092a619cc574829a226058c41448cda22666043cc83370e3a0a9441483150c962334c9285652b8123366fa8e3d0e0261c2414d113107e4444a2892c8893b0d7c19299810f321e7408e83030a363d9c633435f86be66043cc879d023a0cdc38e82a506062f8c3808f67092a146c4668829115a23d40e598930bda2e2c23e8579330a170c607854f2d1660921afc49d090e19fca3c811d0f3266045309039293e23f441f945110760cdc38e911306be058c78e849532ad4b263699956a0730cdcac2942b02c608fccc4449d94c266043cc811d066e0a942a790392226058c187883b107e444478e94510939444ecc087990f3a04741818f671d014446cc08799066e1c7441d949f11fa3c7474099251c793c76cc0879d023a1c74152876b06061c047b38495299929863ce9981023a0c0c28d8f670f320cdc38e8a610a7e5a44243867f1cf251e46748691047e50aca4f88fd28b61e2c71e8553304529863cc99810f3a0474181851b1ece1c746338e030ed608f4c0099610cf22984055883d1c7a0a3440783e10ada1a6423e93b3301e11640ef844b2f1a4b2478e911322221e1c1f688c486bf3a046749925279638f42a9835eb313624c67d5983851a662acc0c11d31f526ce2b88541136504763ce811cb2671a9cc99438f871e3b3ac14c1cb30512ade14e94ba8a4b527c47e883f28a2126c2b1878b0c8614923dcc487333117b65e9992517f1047619985ed06460cdc38e87991d16319cc00883f293e514447e811d1d02649471e849d8af20d7e5f18e8102c611f47408ab51572072c2e1854f11962604cbd8e78823b0c8c2f687990666319cc00883d293a2f8c38e99611c7a1a642b6847d07c211641bc811d0dfe1d1474888d12d163a5a08ec3330f3217b438e832318ce2f8ccb08e3d08fa1a642b696cf300220ec451883d283208f419b811d017211f40e580c70b8a33a4277869104de60643a8411d8f320ccc2f6869907c211641bc832318ce600441f87ed107a5274452883b17c62acc55b871d054a1dac17c82f70e96234474b838f2d1639e474898250b9619cc2ef8e03299a0d7c53080ab0922127429e815f031e064406d87b902396586c00949f11fa20f419b868f28b639e4b488e0332ce29842e585cd051a3a4458c8e96b267031c142584d82c66132c3dc1cb2d4b15c481b556f91861d24ab745ed8bda) (ReplayFast.packedGroup 6 0x1614c4e4b578e0e603247fd4030106012422d48bd8c1e18443028f06906f19fc35c416591fe059224cc8372b0905965ab879f00c21c0408e82a502ca126433d88bd0cea41f4194940111d2238c43893d720da2adc67a84f3318a1f3c3898d1306b62de283ec2a517e60bdcc589401066a23a45c698c5053a2c6460848bd82ca2d5c08e809d0f3e01845e28e11065262c419a8ab7199d12660b28b57023a02743cf80610e021c74152876b093219d424b8329280223a4471887127ae41b455b8cf51a1a13cc1b187ce892f2fcc24b8c0a89331dac5e28e251c220ca42e5866f092622f20b2cb57023a02740b2870120fa0ca49c0867b23c2512433a940111d6238c40793d720da1c4c614823d276612644555449a3c22d5c83e8329023a027438082a5199e0cd411f93a70cee314aa17cab700c14e065ab907d0652047404e879f00c2059438091e1270219d4a0088eb11c6229442f93d720da34341b1953d1a2655dc66d83c907f602ac6145381854a3894667866f066a63428f0c29d16ae1e7ca5d8060a0fb2d5c08e809d0f3e01843808bc50cea41f4605867b05ee500447588e327ae41b45c6829d1632457c6088bd50b9a1a2ccb38b72a0fb2d5c08e809d178a19d43cf806102ca1c04152907d171a0cd411f82f7274d41f61b186750e020a74c498323280223ac452885f2a7a5244608860f2aee1afcbbc8bd49d9f33cc688837b19b12d5e0db88ff8b0605922f0d8ff01ca06c224bc49315e106de0b2809d0e02047438e8741054a1dac0b0806109f6573c60b8e2f0aa2125c2f08f010cf6326c11e867911fe3b1c287849320fa1c4c0db48ff9d9e4eeca5399211e0e39c41e3815f0b9a1a2cb9345e1854a1c7408e816502c20184ae7809d1c5e15443b58af109263b1c9dd8e7127021954a534497982e059e1928c9a82c3059c08e82a50e3a305c5ab8b53013a38bc2c987a111fe326c0b08f010cf60c9411e88b70ff20594380876b05a21c4c24b8ec7092613cc0db85cd1e0e2c6430e85e1053a558a24bc7130cf60c9411e85711c5e164c24b883d107e203c3f693b332d212660ef815f30ea618a24bc67b03962d54152906d062634640af8f8128f206b431685ec82c30c9411e87010ed62bc43d7994b0932125c0f0883d02c1059e0b2854102cd3f3e8f092bc90c70a94bb8906c8b9f15bc2a085cf0ef65adc36d865d2ce9173e2b7864f0caa59d43748534836f533436c880d10ea64f20b2c1b70f3e0184b438164854f1ccc9f9416582ca06dc3cf8061013a1c0408e8e1917f619d4194940111c64f5c8368ab719f905960db879f00c25a1c38e8701036e0a940b283292b1255ba0b2c2a50e3a0474380809d036e12543cf80610eea153c3b58bc50cea072c17b940111d2238ca668889054e173c7e7816530a106dea2481b7285e218cb439448a85f5af4a244781847e50bc83641b7a8921c0438e82a50ed612543c0965702c61e542a981b72b91595ea2496570d2e5994b5ec09d0d2e526c40d85490db659cab2bc09d105b573c5e14781892a512404e8701054a1dac19186970f02058ca5196b90f2a602c2a995c9111a574c4168e268f03512434b8323013a595c3c09665ad7220b6a4d882cacaf2f0c3c0c67d0f021df42a496358db658562bd8792a8930474a2495cbab9e3b82a24c701023a1c7415294492ade5624a62d5cf182d512624a809d023a1c74152876b064653145789449064a63ec64d5589892a1dac0b198812b1261daab7c495013a1c0408e871d054a1dac6298bc5047a058cc3c54c598a60c945e25449982e4fbc60548638e821c7404e806109f65ae42878701054a1dac70b8ea70a8e124c83e94cd10c6528c3ca8ed90b1e239c72953819c5e1c04338995710ba213ca48953d0c1e4e047834ecf8cf618749c0482d80c213ec28d809d0a8e1254380871d0e820a943b5850f1d9e20b29c0c73927012bc63808af0a7031a54aed86b90d6e18141508387091d3b3e83e954f2a492bc62e594ff06c619c4ab74a61ad5a01824a7c23f2cc91926243841f084658d41ec97932d59191e2b883db0d0a150cb5b41bb890e1af204ec09d0f3e0184b4381ba85c75a1c03041bb8f3e0184380811d039606ec3dc82e32d4a2fec67e8ea906520be619a98b085c719fc3dc848703960a94b48968516022fec57f8cfd32f20ca419a86bd0d7e572c34a860f115a52c476d41bb8f3e01843ba8701023a1c741528495090e1ee433f82e305f20ca4530816303760cd4c6085530ac2336cc1283d723ca1a6422c968b0953112ca1098ee85f31c0408e8b8d066a585417bc32716e50b8e24a851b0396047438e82a50aee0b8c5308335306a270ccbd94ba85c7072c380811d0e3a0a943b58951129a2e34cbd86bd0d7e1a543079987182107464468893299a527c3248312813b1c0438e874115e2018427d809d2d72599ca51850f03a219fc3ca858f0b0e394c2a58ea71db20dec006938083a35ae4152876b0a3612542a5907d299a2234c7286970f2a20b42c7894f17a506de4468893299a527c32488aa813b2bc403084fb0e02047438e8741054a1dacb338c17013a3b1c2878493036e346419a94c50b96173483e8f011e0e1c4cb6f41b78cfe599c5ac8b55053a3e04a3c898108ca12142448e710ab60d240da81c30b52020c44d862d0c4a53c4a66409d823a))))) (q (q (q (ReplayFast.packedGroup 6 0x1846df93db1dae36ce34a870d0dc61b6c0e5857110720d24460829f295a534c3118db30b894f6e36d87131ba618ec1718dbf0d2a2cc4597879f00c21b8c24a81cb10720d249cd88c11d76302ca56812309e61c6c64786232bda1814474837926fb21ec2655367806600dc25b463b8c76374c3cf806122270cb4712c1cb068918ee1718dd30e264f6c9be911305c6374c38986e30db64d9c6df905f27361e7c0308c0b2e720ca4a5d8c8f2a6e23ac407823f051a323c31d985d06825a94712511385c6374c389942f222601841718dd30e264f6c3898dd305c6507c3cc8dbf1ba61c4c9be879905c6302c19486db2736048c82f823f0d1a173424a825f0eca1b8c36f86dd039620e41a48ebb045e084464781db0cee60ac3268e652da23892a1ec79f00c150be3cc8ed6a83f1e6477d53db8f323782171d11305c54f1e196831aa6fb1c4c9b3937d2f6e34329bed113285d4d9e3cc8dd2a2271e7c6e94de789ae143a6e9c7130e221b6c6e9881b1e01374e389870d0e223bf47488dd31e55378e0a097549ba71c44389870d1dfa3a44b1a8dd31bbe05846bf8f0118121b8c37086db20be4e6c41c81f102463ae46f18ed51bce159c73183e1279a0684aa24de7b1c221f4a0c94bb051a0a746858691067250e26f1c1630ac6232c6edd54131c1374e38887130e1a3bf4b1a8f010e2e2cac5948e910dc6072c19699352a7e5abc18d8d7f1a163b540af86910676125441491131b93158cbf988ca9b7f36040b28de09b675b543024da39b9a36dc6cacddf271e3662620c70b1881349e9d1945a849f093c1fd4cbf88ce0f24aaf4c418e5652ba44bd417111e217c1e683630ce2577c9c74619912e18625d7d4172cf65122514c45911630ed41ca463787c263d20fec1fd0c6d1fde33c80ab278d07f633e81fc8c6f57440fe42b98b1e51ea0fecde503fa374c15c8de503fa374c3cf8f8f1bc507f60fe96871bcd07f65138a291b6618dc6e487991bc61fdc6ca84870cfe22c46d181fd175d22c60e585791162457c9d494ac83fb07f46df98b528a223b4af68c408fef07f46df86371b92158c6d981cb0e0a567c343c323068918de6d9870503fa36fc24985710f32378c0e590371b2a18dc34385c50f1f53443af4687944e28a427785b70a161434360860f0c5254846ed46378ae240dc6ca8db303fa36fcc0885c11e3a142c6d1836f0ace17ac9be83631bb516260f682ec870715c4a8141fdad72379c2c48de30706374c281872f03fa53e46ed45898f3216220fec6370e2236cc1c18dd32d72379c0fe95310cfa36545d78c410ef60f243388363015615041fd8dc910b6159444494168c6f5ae46f38de50f3218dc3868de28c6f3794b5c8de70f3218dc3978de28c6f0e0c6e98de52d72379c3cc8de30a061d6a1c1c3830b13573c6f243838f365ae46f341fdab9e368c6f281fd1ba6162415cc79b1bcd07f66d181fd1b924eec2c583830533072c23e85c483fb36cc6d1858b03fa072c23e82b91e3907f60fe8d271b4616246f38723092a162c14c8dd30ab21e6c6f286370a3a514447d878b067632fcc8387f68c6f368c2c48de70f3637941e696671b2907f60fe8da285730e0c2e241fd826e0bacb708de7026e1cf42c58a27145218dc11881fd10721b8c37b82b909da0e2401780c50362072c6e9879d1efa378a31bca29144e10fc10882b7107110fe09b873d0b16031c0d8843f0c6e080434384e70dee0bba343c15b01060ed41df845a8c6f162ca1e946b30060e241229886887f031c35380f101de4d9a1c1c5031bc615d46f383831b2a151421f43838aea379c2818de307d618dc1c18dc88c6f150421fc7991bc90e0e5138a290706378c3ce8dd30a0a16e4cbc94ba8707146c281854885331a1c14c8cbf0d22379c2c6878e85331a1c5138a292a36379c3478da3018e5c9c14c83831b921dc41f08b792dda4f6c21f82412d8e551a1c1d7270a360e0c250c025005205da1c1c2992e4e546c6f3868f1b46031c2c591e51b2a0e0c10984a108ca11f46e986373005128614c83830426546c6f3868f1b46031c2c5868708be19a4c0143838532546c6f3868f1b46031c2c58687144e28a439e813703625dc41c1843f08be19a41f182872982583221fd51b1bce1a3c6d18a29144e031c14c81370b1606c4bb883830e7a5c9c8f28d950d0e119423e8481087e374c041863702b60a1c35984a085335c9ca8d8de70d1e368c063858b23ca365434382992fb2119423e8dd30c6e0a1a9edc0c70b160f849ec838927b518de0af951b1bce1a3c6d180c70b16190c31b8a2714520904be98c4107124f646e48baf0ab202ac290941f314d5f6614c80c708be5f64334823132655dc62c597dd08b60efc0ad848101055c9ea8d8de70d1e368c3438a27145204d62c580c7053a0a1c14081b303b6091409a97d2adcb08bc0ed8275041d58de3ed88052c6d5af604380baad6f5b4c9aa56758cfa5996384877aa7cb02ac33c93e4acaf0f5c23a8418ac3702d4c108249063d571e24d856129e5128e25188e2831f058c1e698a70a4216740c7558982c655de2ab96e4aadf1584acf53c18cf62c6430e93c0837719fc0dd5563879a2312251c769094550163b89404aa8b11f4c0754918cf65512a2dc72128b5512638395c6a8071c7cc9753818ad6586a8f0c67f31dd41f6383949096f3) (q (ReplayFast.packedGroup 6 0x926146867f05c602a433787650b961c4c38686df0dba1b6c193832b17622ddcc9a869104762e6c9d7833b078e09ac0f881f5181a1a54306866b2da60924a84841c849b19bc45284870f7219fc3b285cb22be06ec35f865d0c1e60542ef835b083214fc5a38327065609345bb8bf70f8e2f425a3cc5b321631e2234c8f50f5a02a43868e89180257b4641444f815644aa21ac2e3015219bc38697b71d3a1beca0088eb10be0d8c64c994b01564f82219c669089e0a2a1c7c23f0f8d04d6a9c924282270d8c338838e81531c4438680a92f6e3c22054c70d0e221b6c09a8d1501520cec19c8d89325a37a2054c7110e1a10d476e81351a2a1a448068e9b05c61c4ca748e6d2bbe325c05499530e221c3421a8edd05c63a6c80681351a2a1a44a748e6d2bbe325c0548713304a1c3438884691bd20b8c74d900d026a345434884351dba53a473686df0dba577c64b80a92da2091c12483d7092a2d145a486fb0dc61b842bc858b1de23b0c27887210f16372447b815f10e221ec30c84b128de131c1ad811502460de408995f881531c443868e9b092a04d468a8691201a1d9c5a38b4305c6172c37d8e2b08660d8c1e68593118a1f0445d8873109e216ca1a84ad289241f4af483f302920ebc0f180a9134553a63b385cb07a657c41e98565092a223c28e44358e1a1c442348de9026a345480687671d360b8c2e586e1086a38ac1b1867102ea4f3464b8e6d182602ac1e48b15322910d638984350b0a609221ac3db0e1a1c442348de9026a3454348900d0ece3a6c17185cb0db639b4c45946d1de23b0ca748c9709e21c84249945b0ce623e447b88c5283221ec263837906f610d478182730d2a562a30cc4932abd10ce171870d0e2238ac3388e9b06c640345a38b430b961bec3708ef108663b742ac8618a86b12541b184b4913b5cd407b95fa88d31c4438681351a2a403474d86e30dc21b6c2348d8910724e6c1768ec3024607c444e85630ace3b7440b8e6c913b1c84348878b27d223dc146887b297651bc778481787c24f342c281a12a8a4794a6844698e221c348068e9b168a2d2417187130dc20a942348e6d102e3b0c2c5889d092a3b749e6815f062a20f445298251c56534483e847d0396183cc33489d854a1c8c388870d026a34543b382e30b961bec37094cd107622fc0af93cd1dba058c6094817854a1c8c388870d026a345434887671d360b8c2e586fb0dc2124ca66883b11ee22fc3c5815f0ac64f3476e4469854a1c8c3b387110e1a3a6c17185cb0df611a476184932aa6516a234c7230e221c3409a8d150d2240343b38e9b05c6172c37d889d0f1664942af8edd1de21e8cb4889011c56304c41283630ce20f2458a93af1142216cc5983fb102e512483e8469085e02ac11382952c0d227615287230b9623e447a93b5305a22fc76e815f28820f1c1ed92c91c5504d680687110e1a3a6c17186e30dc204d4aec8e6d0d1e583476e83831de2157c44e943528b61e2c761872310723622a1ac70d0e22576473686e1026a1b6c1718e9b201a56446f4960d1dba0e0c778855f0dc60cdc6c48dbf20be20e49cd8f0303e23b0ca77812306f651bca1a9402913b1c4438686db2b2237a4aec8e6d0d1e1b8c47c88f5293a4ed444e83371b1236fc82f88391e0607c476194ef286d2276388870d2b2237a464b889d1b125fb4609560dac1a1ee4778560d9cda0f4c34787670b96639444795f1918a577e3398c96abb3656c09a555f89e212b2aa0c47d16f12ebe3b3868f0792231441e88f92bb20c32219ce2b0ece3bc4a688e6d0d1e0e3e23398b2826b1c3438895911bd238ac5d7889d1b120a9439182e30ce23a6c1b1900d0ece2d1c5a185cb0df61b8455b8ef1026a10cc781838f0c321e2c76e868f1cda53462a8975e871f3bc42ac855d0abe3b74761838f1cd910ce778829d0d121e2c2ac855d0abe3b7476184331cd904d634d8b45169223e447b88f510be53349da97c309260c547368ec302be04d244ec7110e1a3a6c37186db1b7e20e49cd8ab71e063b0ca7781231de21a242ae946f113a1e2a5d7c7110e1a3a6c17183632b2237a437d86e30db60cdc6c4829d1b7e20e49cd94bb1d8653bc0918ef10926157427895f128dd18661e684950ce20d8c3b385cb175e505c9c7888f111a229442f88c510e241f41fd83f30d1212d411383ad01b2052430c500d8e221c3464b823d047640346f4547b86c6625ca24500dab22345224cc329066e12627acc767054a4034a154ed3865a5a626e9c4f11d85342683e8f5928012c9660a95ed19310b8e38982e30e1a374ca3d8ed316462c9437185831dfe1e6c77285711a12585c6ee4d0985c61c4c38695411a12374ca3d8ed30b063bfc3cd8ee506725342aa0c71305c61c346e9947b1da6160c77f879b156e3b92a68cdd30e260b8c386947b1da61b8460383290ae2540c71086750df6500447193d7318654643ff815f279a3982a3dc71305c61c346e997b71dfe3a3ca3d8e61321651444768c8b2bda301aa3dc2e30e1a1c4c6e997b71dfe1e6c77281cb0a361c44a35c579285f3c74c12854e85c70b8c3898dd32f6e1e6474942e39ba61e64171541f87c214f29edc3db0a7936fe37186db31052cc638686e30db655640aa82ee85c7374c3cf806122260b8a31dc6b10cd50b8e31d87131ba60b8c5988b2f0f3e) (ReplayFast.packedGroup 6 0x1b6c41c939b18b63b140918e6f0ab651ba127c70d2f6e1bec74e80bd015223a443886191d8a23ac45282e30cde177c30788e327ae22241248e2d0cfe1d942e586e311ae3e047378d1731ca50a476f83c7107251040ba8d8b02be22fc6f542498e1a5edc74e82e306c602a433786fb182a0cacaf682710f5e23ac42f824e817b5edc38680bd04923262138d5ed0ff623aa124c70d2f6e02f460a80a90e1a5edc05e82491c5a0cac21a42498e1a5edc05e8c99017a1c34bdb8ef30f72345c11d8c911cde3a7417180a90cde1d942e586e1164a0e0c47587c71dbd02f63868249017a19fc21382711cb211d4a3c870d049202f42138e151aea09c472c87131a021a44ca98d6a9c2b02f43868249084e09c472c8c5b8db61c34389867f0dbe1b74b68847507ae316c34c905f1c2a520446b4e158db6417c0ed845d013264b41254c5b8d320a7435d905f290209f422e42718e1a092405e84270cfe1c4c36d868f18b635ac6ba8e151a0236fc82f82011f0209c4a3c4e158e1a092405e84270df602a4171866f18b6320c3478d6b1aea64d46ea8327047a0ce43c586cf274d35ae391878b06760cdc68095911ba9316e3868249017a109c17180a90cde1bec37186e10aa615942b38ecd1d5e0f6c29e8175107230040af8dd5093235d2213c0a90e1a1b8c3708487084e1ee46488c5b1c762a1c5428cd71ad6154ca818e510ac639240e5883932ea352c0dd86bf17a21a5430795ed292e399a6b5c70d1ad61ee466b86910dc61e2c39187211a9620e47244d6b8f72335c19c833b1b4a64d46a54c918e2615e4c12442799221b841c187b9090e1c3470a8c7919f208eca2d870d1d4a39fc34782e3015219bc3b285cb17ee0cacaf688eb11c650a49eb91171ad61c8ca15878b1b96109c196933ca22f1b8c41c4e1585c602a433787130e1a1bec36d8565324a1b3c70a993520be4e6ca059739058a0c8c09a8be12b7a36d270ac7230aca606c5cd8c33065604d2648d00d19223852806c6e10705385638687b919f20ce419d8dcb326a35aa648c68f05c602a433787650b961c3437d86e307a615943dc893f19220ce46738c25064e04d2648cdb518863304c85823b329d24feaba93c70472057ca19424d9baa0ca460040bd849a02f43868c831d120b8c70d8363015219bc38987110df61b846008551065657b40559115268e61bcc1083512dc5093638680bd1d120b8c70d8363015219bc3b285cb0e221bec370832d2aa237546418c0111d661bc11e95c11d9a534472c40bd85c602a4337870d0df602f41268323065a36d4632981d047a5004475880f04b616fe14694ba849b1c346328e0105c602a433787110df61b8c126981d280223ac2df893f3042445429591170f12443a49fc70d01521d9417185cb0dc61b8449f96991b6924fe11e95c1279a38ea2dfd81d0a9e4454c10961b2e4649da05ec2e3015219bc38686fb017a21cc44788eb2aa216fca00893f189e31e45b79435030261425c3c53d0b5e14ea49fc0a90e1a1b8c5b78329192116fe05495ed05c619bc38686fb0b7e11f448b893f170e642c5e8493f815257b438686e32d322ec248bc327280116fe05495ed05c619bc37d940101520c9c3888917127e16fc5c384ef1c2924fe38686e3127d245e48b8571170f1c345fb493f927e250c5c38bb09c2b0b8c38686fb092a12b41b18bc08b7f153c2df40bd849202f2234ccad066e330205ec0bd08d12bde232829d0d7d02f605e8ab70e1a309445282e328920d8c42f80a90cde2bdc127c64b049d2bde38682e301521bec3fd8b88817b1a44171836310be02a433787650b961c3437d86e3017a0ce457b8b4722560fec325900d0ff70cacca540bd8d222294171907d0c1e51241b1885f015219bc3b285cb0e1a1bec37187fb15ee2d1c70a912b07f602f4325994aa25702ac806cc7919220cb46214e1586460cac6488c78817b506442f83fd07f6119432583cf07921afc146826f04d6034c05e94b92c093246b4c8c42968f0d8c33795e930de50040c1818b30a25354a1a4af797620cb4b4c93c72aea2fdc0af823923811fee34888a505c641f4307941901521d942e5870d047e4b249e883cd0ff62f445fb869908fa15b4b6786bf01720a34b0347fb85c64b241e583cf079a08fc452944920fa089c01a80a90cde172c38686fb06522d1c9d3994b15ee1fea234c2e3015219bc2e5870d0df62f042348d97065250044718ab719960ce45a398851c292d1e19c85710df61b84a8c993b207111a638687110dc60cb4ac89935199634ec348872306761e2c23496991c2911a628d85650a9e37cc0e58f1c849323e447a824908d1261e11d93ae922f154c386990b282e15e46f942518d7e1414cb842498f5a0b8c054866f0df650041248323289e229417180a90e1a1b8c126825116de313c194907d1886183c48b9699168d245e7ec86572ae90946a0c885f114a0b8c054866f0eca172c386832706562ec45e09591326a245c1b1944917361a4411d825504a20cecae093af04de57a45e883c7017255145fb424981521c34124824d97c20cac6324249890e19fc191944f293a506417180a90e261c3437d86e30f720934150824916de0ca462189870cbe1a6418f8b472a0e14fc32449878e1a121cc9a8c330f7230944c289870cfe1adc30794b11922188ca5681cd0689))) (q (ReplayFast.packedGroup 6 0x2c942ac80610e224e840e58c5a964b02a41c4811d017a09242a987130e221b8c6b688391d4e15742b38b2500c12d3e1f580ab2c36153c88a4389849202a43888389169e072ccc885650f32369c62dcc910a9e3c72592c1cb285e394a1c4c32d1c4a2d3a05ec0a90f3a02a43cc80bd01521c443718b251aae04746db83891da63a021c4c7110152355c08e8db7065a33a419d869115722ad4124855305c61b8c36d85650ac638f473c93c72aea0aec0b681710472197cc76802f1d2e0e24c3880b92fa52c9638882490dc62c947408563107239e2592c7110db6092437186e1107239e49cd8567102e38f205ec711017a2adc74548dd9b5e04746a947b38d321162124c0a90f320922214c175277d109e1ed93d92881092646e84ef084e1c443d98e81085238f4347824901521c5c3ce8e8b0396121c3dc91130b8a33a46db8be30aee0ce40b18dc91cf1237621387110f663a042148e3d049202a438b86e30db61e7474587b919d2444c6db811d0672355cc928839273623dc73c812310f6520a3d9c427049202a438886e107062c92214c249084e02a43888c911649109e12480a90e2210a421387b31ca6324479548d99b4e04746a647b38dc209241c187b2884f10a405484271e551d4608e8d84884f092438886e10706072c2438afb15fa109c46c8ea6884f1b8412483830e221ee467d8afd15f6121c347867f01521c5c3b382e30df61b8c36d84f309265e9c76c8695084e188c0dd860f18f60a84a5688a310fa237447c98e10ea21e2c16c88c11ad9228e33985cb0df61b7c36e88a5285262641e3835b0cd655ec20e4429914602a42148f2b04921c440e58c91090e2a3454588d9b2ea52ea214c24911460fac05487170e221b8c3ce806119221ee466c8e4b17a64cdc46c8dc906720cec2148da691b3057c0b193c71b4d228e45183d3092a02a438b88292486223c3ce8061039609243b382e30e221b8c24387b92976236441c85772d0a316cc1a997898b727e419d89bc91b3172c638843519e5228e24a824901521c5c3b382e30b961c4437d86db1052490c447888d0f3a21eca66806131c2048c16e939b0f7232bc61a823b30bd11b62a8939e85ab13bc46c87a4849302a43cc824918b62d3c55b80a905c61c4437182d5195e04746618ed308d90b561248c5b01521c5c17187110df61a446a884f309260b5408e83391a7a1e2c1b198db11ed0b5662d8d51092602a4279869104922d3c0e587170ece0b8c2e587110df61b8c36d8d6b06761e2c47c88f71c2a21ec45194cd0992555c16a83790ea2183caeb97a903f935ae6958d3d1da6644c6b64d518492316c5a781cb01520b8c38886e31ad6368c19d8d2b13f227ec6a88d629b471c4417180a918b609246b586910e2e1b8c6d18e0f1b8623347698ea69b471c4417180a918b6092438b86910f1623e470a8b4f0dc6368c6f24e15a93a2294c04953d1a7937960e58de516722cec6a84da3969e15dc62d81cb0e221b8c36d86953156368c52f8d511b31368e34a80a90e2e1a443c588f9114a0b8c38986db06c641f430796b70c0935ae34887170b96047419c8d3d1ac61e2c33888f9114a40e4a9e907d0792361430795db1a99092662d8b4f156e072c054871705c61c4437d86e30db620e4c9a905f27360d14a5d81f102460a3405e8d6b1b4609246e14da38df61c4417180a9169e2adc62d86e3107264d40e583450db64e6c09180bd1ad61a4482f81f1204a1c5c38984f331c221f443d949d11ee64c43c583391466368c6d981fc9ad70c8c6668b8b19e6330c61398e1047a652c43e4c5b969e2adc054871118b61e646744c5b969e02a438b87110db6316cc9a905f297607c414687991b6e092619c824898b702a417187110dc6316a6a8c32d1da665f262dc7990ece172c7018d570ce204746db95911da633a47408691079a24fa5a7c7b301521c4405e8b258f3a3a2a3fdc11d1aa11ece79580a88f4b13ec030446d999a33eca0b938f111e1d24452907c886b19cca1444298e2264d469e8c911a99109e34a96ac87ab1a3c3488cb486bb1b8436d965e849f0f84aa24249847e4fa208bc32b064e2e9205ec799015302a405e879b2f6e1c3408b8c9883c359dccab411781521c34bdb8e9d022e57b460a4119b29e639208bd7b70e1a0924716824f06b619fc05e88e311123a7408b8edf31ca39bc1eb84750832164c388854a822f109c12788ed0fda1ecc474887111d65edc38682491c5a02f40548e9d05c61bec37083db0a7a30542a98429086a045c23285a909e21604762411786560d741b0835b101e38b433f8b4f169619bc3b285cb083a028c0c981190956045c2d494791a2e08ec12d825d051e0a440f0846d0f5650a41ea87a4886b05e4b4a8ec5086313c4aff442981525edc3868427049238b43708c1506560f6c29e8553277e093c1ad88ed0fda1ecc474887111d619fc05e8e9d0b260b8c33787650b961bec21a841d0146112c0c884ab2d2a4f342878e6f24ea4a148aa832d086210a4c788dea886b3a742c98465081e10d4b4a8ec50a1e13c424984b1030a433221ac18d095616a2213c8e311125edc38682491c5a02f43898435084e3b7a21ac15f1d3a6394ae499531cdd109e0af88e327ae23a443d97b70e1a02a40ba8deb064e08f418988ab0d9e362cbdb870d049238b474e80bd0dc6) (q (ReplayFast.packedGroup 6 0x1a5445e430982c20b8c05486110c1e02f41848e990d2a5ab41c3430985c6058433787650152184405e85cb0df6125448086990d2a1a6c7358d1307a61e7c3a18061192a50a444788eb11866194a008309222607f2480c1610152183c45ec79f14c121763cf8ed0902b5da405847a18aee1b8436d85050262139a1c8c0a905c602f4308839102c24034368c79f1ddd0e4636d860f07225ea224bc71b2aad0e4638996d307b6183c36e867f07224f2420e4391890e0e360b080bd015250f41c3c79f1d190dde2ad8bd4836f37b40db8d8c82c302a405e87111d3e05843d280610db60b8c1bb83790c223c1c34a860f070e3b841c68e710aae63941e9938f111e091c432867f0d6e1ae4232843b0d260a7468c438dabb6235c7638e2f0aaa556a1c3c0bd0e22058430786e1070e39c446b94d0870f02a405e87111d3e058403087130db60b8c1bb96d30c1e18447838fbb0d2a0e441c68387092e1adc33f8e2f06c6119c3a59322892f109405480bd0e223a7c3d282e30e261c3436f84971d3e1ae433f97591936502c71796f10a320d8c894930b04a64b4224bc42516aa2d64079848f280a076c2134391884a1b6c7dd8695017a1c4474f80a905c61b7c763855b04da091c33f94050d6e1ae40ed848504ea5b941c89935004e092a136c4f30e3655aa0b0c6db0e2202a417180bd0c1e18447838fbb1d3e058435f828d0d2a1adc32a8c9b03e21c4c1bb96d30df60a7468c823b0c223c1c34a860f2d5a38bc33886d11142229c40a886104da125a368c23b0c223c1c34a860f2d5a38bc1b186710b261854a2486d110e6217c4079419117a09b41f983fb01b2095481a885d0f4211bc42a890084db190c1e683c904da3b8473880b92a8922f6191985d182d1b461b186d110ba39c4aed95a11d8d217611d86710b960f2458a885b092f522c60b416185c602f438880a9090e38bc338847d1ce2119430786111e0e3a7c2e584973176217442d884f10e21b440b08d1904762c520b0c0bd0e223a7c054962f1b1a0584ac88dec8da31b4495d4497817a1c4464d437587d602a438984ef0b6e63ac24b874b06e9125e17180a90c1e0d8c1f580bd0e22125c60b86bf19366124055874b220d125e1e482e306c619c437d940111d623a442f8871092e0fea1bbc6111e0e1a5445e43758b7216ac2db82e301521844307836307d602f438886e106ea305c78386bf0d2a1adc32a853d19366124bbd80ab21be061c85343758b6e0b8c1e483630ce202f41ba885d07f662ec24b8873114a512412a8b730316060c0c48b3086eb0c8c17183630df6213c4389449096e077c08a82c486bb0b8c1b186710df60d7423298bb10ba217c427887111d6512425b940103be04543bc435d85c602a4308860f07920d8c33883eb0df60dd4a0088eb11d2217c43883fb092e1f3c1ae437587920b8c1b1867107d602f437d837507f6217443884b70f9e0d749ba91292bee45f421793790b5e15ac956818717e50dd61718363017a1c4c36d837518222dcc34a8fbb04aa1814a0596d325a10dd617183630ce20fac38986fb0316060c0c484b710e6217cc5d8b312da60dd41bb802b00fe04848d991df0b5e10ac8f34b3196624a74b97926a966346bc8ce85af23ba10bc0cb913c892f0b8c33786fb0eca02a43c3884f11d25004453886106c602f438986db0c1e18443a18749095a12dc36b818b129a254460884970d7e1a542b5829f054218146f296cc8f0f0b8c1b180a90df641f495d860f0e861d2c3a486d7096e4c94128c2e306c602f405487130f0e16e4479894d12a2094424b48f3830a4a723c3c2e306c64c9a236c6550cba1ada1aec0bd0e261b84b69835106ea0ddca6486db06ba5ea47604247817a528c70280a9048e366c0b28d3f14ca1c447178a670dc61b6c3cf8e1f1072230482f81cb1b661a54598854f040a534c2e343898246132a123c0bd0e22091ca518e2e848f02f412394a31c09091e1c480bd2946299c70c8a6518a611b447188890f0e057c0b68171306e61941e38df71cce00bc12395748f0f1b8c9e3446dabda2f121c4c0bd0e221b8ca518a6714ca05d4b57846d06410926c949425076a23ca05ec389017a09242a980a905c61c4437d86e30dc23b4c73c87990f3a0184a8187871b4e37d45458a8d023a353441c8db31c9639a427984931aa11e1e05480bd0f3a01841c486e10492154ca8187890f0e1e643718ed30ece0b8c2e58711156e3cac6cc8bb3198619c41e48e1518893cae55b82490ace0e2437085532a0602f405487170ece0b8c38886e30db60474795883920be40947078ae119e607c433883c91b6608fc40f8ebe9e57172c5ce8d3d195e19c41e4823f1176216ca458c348ea31d440fe4e7f8c22234273cc3890dc20f843718ed3017a09242a980a905c61c4c38887990f3a1e2403095031cf204746cc8bb306c61a64aa2847d2bee116462296d3209539e6124855307121b8405480bd0f3a0184a8187890f320f8417187130e221b6c40b86992a8a11f4afb8459273630d4b698d3d22322e72733c69f0e261b8436d838b06b259bc3024e1584764f74a454de58a0a0734bbc85c49b47351408e8d9e98b73734592c11d1ad90e260548799015202f41248b250ab201842b28389023a154c389871118b6445c6a68d6b839650ba6a8c6112a41316e05480bd0492) (ReplayFast.packedGroup 6 0x5b6435c82810c1e07c410685fb1dd5186636b86cd06722104a4646178ed6528c30b8eeb0aa617342c396b90b1e3b347578e5907a6126c34598f71aea0a9482386191de21ddca79888f31e2320a30cc68b06f61c9424d83d30b9a1dac641823d0c321f04c1588af05c217f230cc66d2ba1185ea9196311a020cd46ba46158f4a3bcc2788ec48bbf06b404b81b08b13024c810447788ee5c3a21ad4df29b10e4615680932736417cb9c8589317d0e3634597a68227172c089438787ae4ef21b0cd6302ca370a1aec3610c2a177a1a8c69728fd0b8ec1e879684db0ca49d340bd8c225aaa054c6d70a3d024ebdb80bd01521c440498e9f0f3e3a348898093017a1c4474f80a906a238143cf8e8d0f7233ac6488e3f17ca0b8c33785cb0df61b846dc826d07063a0a1a8c093017a31a405e871101263a7c5f28351065a1b8c1958ed3169d0d4605e80931b722f9405e809301521c4474f879f1d1a072c05e809318d202f438880931d3e0b8c33786fb06525004475880f047a6174146834886131a54b6542d5876e0e4a12dc5cb0869091e1ed867f0d7a4ca420e41e18ce2078483e41d58ed6582a0b0c1d90495046633f8487015b0f6c29f8418812702a40b080610f3e02a40b087a500c202b405e82e30b961c4c38886fb012653dc77084952a4238bc33f81d51b1a05946f695912aea152c68c8c9b32a208e433981191ce10756054816100c202f438880931dc202b417186fb0f4a1254a908e2f0a96075473898e5111a21ec2ab86e30db64e6c41c812331c23b1a0eac67f0e266542049c0bd0e2207540498d8c83ab1c4405e80a90dc6091a049c0a90e2202f40b080610dc20b8c05681d5222e3b1c38d83db0cfe2d545ac86fb0dc61b7c36d8ed32736417c4608123102e39c42ad946f10fa21e4a4e886f2d561864783835b0d2a36fc102820b280a024c1a486b90d7a188c57740938cfe52b4125848501261072123c1651da637b20eace2f29a219c483e83631ce2229c43097c282c302f438886e30dc207541238d8d04b63b841c18e2f02c220e4763425b83aa1c4405e82471b1a02b405482e30df61b8424a825b1c5e0584a9082d51d8d096e3888247017a324473881d51b1a02a437186db22264e6c41c8ded182e048c76398af0ac2376a123c2471922121c33f86e107060b8c337876503aa02b405e85cb0df61b8c36d81cb156e444c184939b10720d14b9c94bb2aba6584191828d0542500447588a5101e177c1ad825b06a22ed45c68bd5129e1f1a12dc0ad05c61bec45285df06b6203c05e8dcf19fa31f472a823f04b6228c051964a86a30d446d498b51b890d460b198af0a46317c32583c72bca096a184cd2d196235bc6a78b9f04db0f4c3499458848f0b8c33781d5015a02f405486fb0db62adc71283231a12091c6678d3f280238a482f88eb0e321a34c4a41d5815a02f405482e30e221bec0b291131bda28e451d866f039607546cd81611a12371419187a132f20d2a128d40128e2311a0eac0a902ca444c05e86e10706373c6488da907a61c446f68ab7198a0b8c33787650b962ed462394712bd9058605682e301521bec27984932a4102b605e86fb05c602a40b08251061209b412380ad0f3e3a341e6851b0cde1d942e587130e222adc0e58ceb18d2075471f942911d60956343940083ab072ca3540ad86c6125433787650c2e1d0c3a48af1095a21cc4368871114a217c44488e928922d1ca5e95e930a250040ea80d904aa02b40f2426d8cde18447148e99092a0d8c3a484ad10e621c4452885f11d251241a895e884a30b8c0b080a90c2202f412886d102c20b8c0548611017a0c241288e291d32183c37d826d1cd611f460886bf192a0a74138823b1a2509b60b082e30152184405e830904a238a474c83631db619bc38986fb07921d2c3a4835d04da52ac76087cf10e621c4452885f11d251241fd8351a802095464a426d86a24c9a128c30905c6058405486110c1e02f42e587130e221bec36d8fbb048e0e341c8825104da0e1c6e781651ade632c6b58e550ffe2fea1c3d113071909b61c6839104a20c2412382e30db61a5405480bd0aa609b42bb8ea884a31a54128856d0db90946184824705c60d8c38986db0d2a183c30296d301521d2c128835d264d094612880a90db61a54c558387017a2a446d481651b66353a128c0a902c21b6c30786950c0a1d2c3a18309048e0b8c1b187132da61d9438687110dc20f84aed847d2a8a57dc0e588170b8a55640ac813b2396441c90a931911e6094416e889c8dbb0c2412382e306c61c4c36d860f0c0a5b4c05e80a90aa615ac1368e4d06ba1d2c99343878612091c34a80bd01520b8c37086db02ea44443a187490f0e0e1c29d853d06ba154cab58e4c870f1c4c36d860f0c0a5b4c18486e30caa19a41c386dd063d1e1e37086e30ad65a6c29e4375847609c21aec0a90e921d2c0b0837506b91b760b08309048e0b8c1b1866f0eca02a437d8323280223ac47488a510e21d2c3a49325264e441c2db878687230e34184824705c60584337860f017a1bec1c88e3f08fa2f9435f8c6901560cac146829d280261f467543918612091c1e480bd05c6058433787650c1e172c37d8c6917ca02ac195940111d6217ca1483f915ee33aa1c3c6df0dba634a184c2e302c202a4308860f017a0e441848e831db6)))) (q (q (ReplayFast.packedGroup 6 0x7f41bd9385230210bc9bf4e159bb636cc2438a1e9bcb11cc22d4ddb946a28146d98a1f0c16013c0268021009201b42758a0b2d0e28ec3cc8a2f0a064f9c507836f142a07f42f5856706f628941b193729b67376c51d879b1b65376e2c9860b00d201b4ad885189bab01b403485109b7f1a64027804907ae52226d9d5cf1469182e3058a1f1b6628d46df879f145d36fe6d98a351f1e182c50f879b147536ce305806900da14442c0877e8d3b1a7439998aa8c1b01a403685148c17182c2bc8a0a8c1716ac2d88553009e0134277860b0af615dc2b88a3b142a2864390849b29e620a4446887b098e0dec0fe860d085a4be41708269139213544cf460d809e0134024916305c2272434a97ee8c17013c024804b246648dc2169148815b2854034804f009a008403684ef09261454396860b0c1a183c30f864f144a5e4c05687072a4228126bac6990caa110435b4d6b876a0efc22c4d51a8ce144cc7a4d01b0224f64c094c918c4262da4c3c677130d1d1e456944f2b8d1d163a28747208d1d16345837b27561d148234c838096013c2764c018a8254bca5542e382ea615437586f705c52d3e027979a968f1c1ca7f48c787a6231c598cf3311912c361eb847308b921f6346887c8a4b1c842924b0b8cee0caca004af7847a6602578c23b27652bbe0f882ea94c30cdcc58493f8dd21bdc460443d87a6571ca8b843c922f061488749038f360922480c6450f1523ce19a943920da1b76146832306851b4641e86c906e1185e24d98588be744742cb912084930924ae78ef08a270ecc1ca42498c2e3b342c18c010a263754194876b0dba218477986d11a0208fc19c8c8307fa23cc37d86c90e060c34772883d0cf609244078e1b015657049d9985d1cb2077c14686990be61af41ad846507e923ce64186771de61b4468086910a26375419c823f18020ca43ba86171d9a0ff4a00951928b24e9c471815f078e1b3c9d194410f163abc2a9945b0a7239642a8824930491b4634d829d0da2240433d8b191f0223cccb649018da235d47798ee519061c0c33785131baa0cdc1528c0106521e1e11e93a68da31b4439d820d20bd1b4614e8c010a263754194876b1dd61b44772866f0e06320c11e87870cfe5b6470d80c71cb2515ca004787853a1a6c7c09479078218d411893d505d6066c1a446d19de61c7c3448c01190623cc36888ad0f5a1e1a479c67b1f0218aca3c80bf018e092424748c98e4a1d0a44ec0930ee219841f398c690c71dc4c66853c8e4f1c7c3c5463d8e4e218a30bc6171de2146c3bf4617990618f42898dd531ee35d41528617180256f42a987948c2f185c31ecef30a26375419386dd28a222743bb8e590c7a190c1e68e1b13020a3414e8d010672232441e93f52832154cb0380b923c918f633b8327047a148c29086c70dae1e249d343fd8da61b1436586d527610fd61fe863d07e909362ea85d30c69092677988f31202093448182490e0a3a22481d89b0cfe144c6ea8b0d16160ce4680829d1f0251e41a4862d09125e32126c513049924062898dd5047a320a479c6910d123404ad18eea84933a247798c830cee3004c4d80930cfe144c6ea8b0d161657b447588e3274e203c9d193d7310a0a8c36782a527821e2c1888ecd1aea154c0af83db049214f475786e928b6417c4608e5928c6020c34c847691970c9cc0046dd99061b7476695cf1de2144c6ea8c01117b0c9c33b823d107e23b40b194010d920c4a459c5cb0ed608f4cae46dd91da144c6ea8c830dba3b9433995cf11e51b7636e88bd1c3619fc7c0860f07b6232c72c829d0d3622cc5868b0b0ba62c64a028eeb04825aac75798f9093e3bcc468837906d6109a45ec6dd1196396448085131baa320c11e829d0ed619e41e488bd0f863b942e68b191dd52406347868b1de60a9c77548cb8a26375464186dd053a23b44c08e1b0cf2232c33d867d1dca23ce7788703122d232e36e829d161a2c2ca3c8f8111e211ec47980830c5a232a479c6dd053a070c1a448cb8dba229c14e89811c363e043078ee520fa3a2236ec83f0a26375468088cb1aea0a9419a86dd1905232e2898dd531ee3bcc19c883f11da320c36e86c92b9e3bc4461c677122d22f62e5867107921f0a44ec513113a3752451c3d30f8522760b18c0090fb0cd483681f5202a09aa30bc5130c2e3752289c51310f30cb4aca48418126598c16347c7846a07ba3e0c6e328e51c4e2a894e6856b0ad4049832d058d144e38987c11de6146c19689031de2320c600832b0a26152c9a047c18a361f043e38817acce15223e3d4530f831f042b28e590aa6146c2a598231802144c6418e1b3042633a3e0cc0102be144c64187c71de20cbcb3393ef1c363b9433c83cd0f82216ca458e888f8f144c641867706561f0447194010d8e1b0c28f959128a2340447d95f28f8322249d185210a3e190c366878a8e871a2ca1b4513ab2234041578c830e863bc433b87651da63b342898d7506763bcc40d947d0e66154c2c78eeb1cb2173434583d3127d144e60082af1da63b349e3815f2aea08e4196809319062c3458585132a023bcc1638eaf03be232c4478343101e0a3412b47a1893653323c3d5ed1d111dde1e997fa8e87240c77994751a020cecc9a8d748e2705d476647118ee2623a36ec23d061a0c8c193809328e63bc2368c69b053a) (q (ReplayFast.packedGroup 6 0x3cac3e58805001e17542ec82171fe244ac7c582e103ee087c80f512b81ea028c025912b1f4e028407c803b1ed944ae82086e70cb2068c818d0611ef71e5c3c482f69d5f17542ec825f04d23aba795c5d50bb202ecbb1825f1d5f085c7f84e59819e036c7a24d098cb219447958d091cb21ae2684cd090ca23e04a3c8ddb846236ca684c29d0dce1b7c3ac90311bb60d2217bc2f71c3e196432886b90bb20bdc2e987c685ef0bdc2ea85d92256342410b86f51d5e1b7c1658f7b1fd60b84b9c8f829ef71b7c37a82cb0baa17648958d09042e3abc17b82d905ae5ce47bd4d09853a34227c3c2e11f053abe9418eaf225627f44ff86f50dbe485470f82a10596472c1968f871a59472e37386df0eb21d6c0ac836e9f0f44ac7c38cb11d5e485470f86f50dbe0b2c6c6829f05420d0419185d31b021c0c33787650b92362c8e586b520960f0cb7d8d790b8a15e42b894011a9e35bc1c788eaa397196432886b72f3a5c427c3c29d1d5f196432883491d5e1af437386df0eb6056c3ac912b13fa27fc078836e9d5f44ac1a483431b160ccc6c6879f039635e2684d12b0cb2198c328828320621ae217bc2f71d5e3e1c8e5833305ee3abc7c391cb06461b9c36f875b0eb244ac2ea8d870ba6360432c86511b1a19bc38186bd1a1234fcb3c92ac9a1344ac37386df0eb2174c6c08d8d0e0619bc3078d08a55b183c4ff84750912353cb2996ab0a1235928e5c6e70dbe1d643ad912b13fe19443be834b02b63fb632c86510d7a03c4b294f879d5e196437a86510dbe3e1c35c86bd1b6608d41634f87864644ac2e982f71b02362c37f85d51b0e184475786590ca21af41998d8d0cde1e7c6bc84871a7e34266848d589d5f0bdc8958eaf1fda362a757c2f7242a0d047e0912b13fa27fc37386df0eb21d6c35a82370542410c79d85a71af10bde75782f71f0e3fb414e8d169fdb406c3a591ca9f0f44ac17b926b1d5e1b9c36f92ad138a270c80d8fed0eb20b6c31894ad27ee3e1a956c29d05ed49ae2ea85d9045e084a82ac08b10410bde17b912b24d6415294ec03b0bb2175c04b8103005d415632c8663050640c482a526b8ca2563217bceaf24d634642e98d0d0cde1c0c17b832318520cb46629285854a1e1a93ac36f1d9949ae19982f6a06317542ec823104250bde17b9030863f174c2ec86df2e3e0b1a17bceaf0dbe194417b831f06520c943be8c9a863f49ac18f8cc4a4d71b7c37a86512a7e311c3be913c85ef1bd417b8bb52a7e2e328efcf7b1f3a17dc7c6517d8cb245f217bc2f70dbe19443be8c169d5f49ac75785d50bb244ac12f821723be3fb2935c6632ae93abe75782a50baa49ac1918371107a5274a58928324ea3c1a941c6512ba149d62ea85d31df608fc152870330d149ae1a192158dbe1bd470f82c6a397406c82a874d20960f0c8244eaf8baa1764895825f042e3fb437386df0c1e1d6412f912b0baa472c0b28eaea3bf07f40fa8cc4a3bb44f45b941b7836e3a7a8e5cf051b1607d468b51af8b4a416a83dd07b20cd469e8d38fc8a0f741ec2fb8ff6a34f3ed42fb8fda8afb17542eb83950afa0e4a757c5d30baa3abc749431f8cc61bd42e985d90dbe597418f519d93fe2d040fa89c49d133a247ed518182da05c4a2150358e0e40d2733ce67202145f63318282a27b44f46f6832b176944f61938325182d44ae89586e70dea3b4c1a482ed1bb63962895c6590ca23b4c35c511981d6445ebba80b0a2235bfc82551078786412a810d0211ec306140bd8f60a09708dc12650478ca2196435b50358cde3422812c231042140868d38f62a01b0f0c1264fdf80f601e41264fdda0263f9c1298f2c9f7708941148fde9e5717542ec8f2a9e67175437386f50bb20bb41a48f2b853e0a741084ef38cb2194435e4ef18dce1b7c3ad44d98baa175c26c83949dd73f742ee8ff09dcb08acb084ed38dce1bd414f829d28c20bb2766c6590ca21ae2757ce990c223a72744d71b1f6539e6062845e9ccf3d9425590089cb308c4a3042d58baa175c16a4e1f8ba61764b8f4ddb8cb2198c6ed96f69c37126cc154e159fce177482e4de582125d1a6edc19b050d281650282489b670f041264c019802169c2d2938898034adc2d092b2859b024c16695c4944b0efc35f4a0f8f3a01843cc8e8a940b01847464921877e51a23bdc0610491082e016820b072518363ce8061153d182ea4e88de86df18c43198082815b0124027860b1b66287c05684eb141502b60568db3143e182c1b789210c1a300450c460d815a36cc50f860b06de2484a988a0f0ef61832490c6db0dc2320a3bdc5650aea28ea306ca050a3602b46d98a1f0c16007400d8049009613bc9c78a252aaa16e4a6b436f8c1a02b46d98a1f0c16013c010804900da13bc28197c10ef6283c50a8a0506de282c4908ddb1432505c9c7888f144a5274a99860f0c3e5aac0fe4ddb8a8259d2490c5670ac228ec2e78a188ef71c2422d85b70ef6193cbc240ad9b66287c51a80ad0a06248451740ad946a36cc50f8921015a28ba490c7992d0e28ea056c049009e182c6d98a1f1bb6379450580ad14322854ae3888d10e2126c2b08a35009a13bc5078705096224841bd93e703f924866d98a1f0c16013c00e801b270a16e4957892102ee05e494140ad942a3854024804f0c1636cc50f8ddb1bca282c29f8a0f015a) (ReplayFast.packedGroup 6 0x407c7dd81410f7d20c60038f6d0f7a3f140fb8661020d1ef682e905903ee03ec0038f6d0a563e9c0be817b20663c8cb8187bd20b65bf4b9c975320ae5c5c7c5802305860e7c09f901f2a125ccc8048fbb10611ef60b586e70dbe13bc3ad40fd829a03fc19f80fd1e865c6219fc5d50bae12e425f979120ad05ae0b58fc5067e1ef4124481784ca20823dec0071eda5c0c2d287bc867f05ac7e281f701f6205c82b85810a1e416c3d2905d000e3db4b9c8f8b097e2f5c19f8e74902f07dc07d86590ca215f41db83b30d6d1fce0ac87d1877e145a0b5c7d103ee1fcc28d80fb0baa175c2c2819f033206742c083991e9a3e9c8208f8b20ae022c07f881720660c1c0b587e30fca1f6c3e6975b2a2a416cbbe9058902f03ec820819f1e9a0bdc32c866306824024143879d04ca018467047f38fa20bdc0fb80fb0cb2198c37a86510baa175c2c2819f033216041cc8f4d1f4e0c84820905701161f5419c830720660d0435c90090d7a36cc10c88208fab07f46e0837b1b491f460fb858701f51ef682d86ed877e5cf22e4c101288516563ce8799180515a62e985d51779144e00397391ed90cfe0da833f1e465c241aec40f2fd10cfe0038f6d02f646ba0fbc1f720b903a607481f98162008cb2341e38ca25ba207dd05d20c2001c7b680fb03f25dec0f141f98dea1b7c37386f303f1078e2cb905a81f7418407d833f20b6144c0038f6d0dce1bcc37a86df03c6146c43197d11e4615241ae8f4c8a93012494e4513897212ec0f2905686bb41842ea85d706ba5ef472183990872415a1aed061084a44ac44a856883cb17542eb851283c70cfc82d80fb20c2001c7b686e70de6174c2ec973903ca3e2c1d084e71e46010c3e9814301fa2b1c5f48eab18d6221405282cf0432078c376433f800e3db437386f30dea1b7cbbd81f990c607de40b854a83cb103c2a440fb81f6416483080071eda1b9c37986f50dbe16742ca8fc520b65dec0f240fb800e3db407d8fc503ee5cbc7d341f7800e3db437386f30dea1b7c0af81e590c607920f3c0ff0fa604a2050c03b009604040cd80a083cb198432896470a92008c20e9581016103ee0038f6d01f606e609f811fae723e2a07dd06120b203740038f6d037e1fc43fa87d7299603ec82d97530237001c7b680f502023e2c3e9971881f7416483080071eda0eac07e87d301f604047c540fd89fa1e9427f40fba0c2001c7b6803b0cb219842ea85d709721f4c25d8f8b20ae012c1cc8e792885001e00380fd2e52046c791905d2fa203ec77940fd8396410407d9009203e051c37386f5023e0b4417682ef280e03f40cd882f1f4e3d343e480d104ca426a08fc11b1e4600e407d81150cb21bcc33186f50baa17642eb811f009a03f410b8287011e066cb04411f81f6402480f9041028e045437a86df1fe245f413082d71fea329c41782c90666210c657879b067d046e003817f1f4e06147958fc481fb1b9c32c86630dea17542ec8197032a0a1c177821681f7001c07d8f23030a062c9858fc481f7407c0a386e70cb217542ec80fb03ee3fc4117821320825bdc0ce903081f7001cbea9728800f045437a86df0596001c32c85d30ca2176470f87c70d75003e117827928c1001e0038fa701f2407c0a3811b0faa20d408a86f50dbe0b2c00785d52c920b449ff8ff11fea4102003c0071f8a03ec79180fd203e051c37386f5023e3d340ca82ef20823abc0fc411f800e065c7e240fd819a065c7a640fb800e3f140789506800f001c06d80d513464022003d01f028e001c0dc400f845608a44cc4007a03e051c0198f0b0b92174c2ea87f30fea1f44a42800f1fc6387c804822902360c0400387410e961ef4832839b2811003e3fa94850fe61ff43e881470066089408f811b06020bec003800f01fa03ec38e87010f7a07940f3889f0ce622841ae4f498ba617643e34f2b8dce196482081992061268ebea8f229333402435a9064900716bc40146ed83de3f8a1d0c39b0dce1bd437685d50dbe416c1d097131e55201637386590f21200e83090410dce19647bd47d3897217542eb84bd098a416c458905683f33d3440296bd0fa6046a0fbd323259207c437386f50dbe387c0fb81f90eb24b4417690650cb219442ea89f31b0617dc82b86b7076652b20fcc6f50dbe055c16541f7846e1b9c36f81f700fe01c40348f49049907de32c866103ee4c9435a8049009e587482c8f4d08ba266482b41f7a68e387c7f181d32e6603bc0fb825f043e1964330807507820edc1e1905920ae416c2d088031e4607e40698f4d011e03240cf845883f301143dd97a3134620240fc4803808a590c98c88032f46268c0fcc37b03f14c9611b80ef0ca21b7c992824ca68f08dc07786e70ca21b7c1cd824d0eb61ad40ad9059073e415c0279325aca60d043be531981b2033482c8f4d00924fb20fbd31926464c94964821f0ba6176417f882f100607dc0e9971f1fc54c960a581411f8a3e2c0809646a633387c98c932385ae410298ccf6d028e087c7f181d303ee200c41782faa6170d0481952c9a5921d0482583c30e9a416a968c5d500da013cb0e89f12096415c2fb9064a5931d2c83252ad811e54228d7cfa72ef646ba895c0870baa175cbb2978120b2109421c97bb20ad3cae1ab9056900b19643318805051649ac14348059e9a41047578087019a))) (q (ReplayFast.packedGroup 6 0x30c798842b06f9030e0698f0d00bb00440cf8f1480a3004478a8003069a3c4402d805f0196014478680d11e361ad479a805d1e62066478980ff02521f7442583810bee136478c405d8d6a3cd4786803b06f21b9c32c86610de6174c2ea8553087213b42318e4514e2391c30891cb1c9101460088f1500060d341bc8f110dce196437986f50dbe152478980ff06fa067c79884ed10c63cb42dd833f0f2e0bda008c05f0006035406787e300ba2efc78686b5001e3cd478c89991e4a0d342fb80111e22014478980ff018603e41c0963d2e3103e64cc8f250972131425f8f311e5216c41df965481871f8c042c6f50dbe387c165405180062664792834d0a9206947878f31098a0d9c469401181aa01743f18bbf0d6a3cd40678f0d001e3c644cc8f250bee01440248de50021014600185d30baa00f458f85dd1e2d0046008803b0b92017406a87e3019e3c340078f19177e1ad479a89991e4a17dc0018e1f1e2e177437386590cc61bd42e985d51e420c840fe81a701861e5c07e8d068023035402e8f130fc6033c786800f1e322efc35a8f3513323c942fb804900061b9c32c86630dea174c2ea8e1f1e2e17740088b1f28863c8419081fd034e04cc3cb83a11af5004602e80d50fc6033c786800f1e323c5c0e98003177e1ad479a8f0f01f205e44cc8f250bee0d34028805f006e021400887a710b21f940d3837f070205a42b08f3080bb01743f192ad0f9901762ec87e30ba65c7c06780030dce1b7c35a88871ebe3cfc2ee81ab1e9e01742308f5510a6013493582d102561d747a388010e9e39841bd81371d6d04ae7aa8f4f036a000c79c812b1e6e5bac0d44853819e221c2308f5503563d3c00187e30d6a3d7c2ec85d32e3e3cfc2ee86e70baa1b7c7a085f710a61d5c77b48538d6a1d247af48019eaa3d7c37385d30baa1b7c3ae8f470ffb1d3c77b4461819e221c0d58f4f00061f8c35a8f5f0bb2174cb8f8f3f0bba17542308f3909b23d042fb96f71e8e0b6c6bd4461877e017400180cf110e06ac7a7834d0fc61ad47af85d90ba65c7c79f85dd0072017c06586e70baa012c0aa8083045e3d042fb8e5f08c25d9c3c988571eb60bdc2b3838088c32004ba7405d8072221c2ec87e30ba65c7c0678f3f0356017402584251e9e1ad47af80cb0dea1b7c23d87fd1e8208bc041815108c23cda3fec0030bba0dfc42987fd2e9d017621280cf1e9e033c3f186b51ebe033c79c80030fc6017426c8f4106fe17dc42b88092c423d1a26cd6f724d50df602d805f06f906ae00187e30d6a033c4438f5f0bb2174cb8f8f3f0bba032c44a84451eb613642cf81aa89b3033c3f1888700061ad47af85d90ba65c7c79f85dd076622542228f5b09b23d542cc8f550006268c25597391e6d268e2e9847d1d0906ae0da86590ba63ce4b7b8f4724d63d0416d8d710356615cb114999888e22562ea85d72f750df61be8128910f4ab43f14807900e049a1bec7dd10960df23f1c7e308963962441c3a3059d210e5eb8bdf06f62f1a418cfad02f23dc2401cfad02fa40ea2e4c04b0b911f8e06d80d51e351f8602380451fe507ce0f9906a8faf052c81347d3843251847f447cd81ba5d0a3dece870c223a122bec6e70dea17542ec82ef0425144e841974920e512d67f58f8720350f162d0824887570124a5643a1866e0bda19fc4250abe53720fbcf2508723cc20f9d07f097e3e520f3c493096906e60dc818102fe3c7a0dccf0f03063da20b5c6590ca2412c35e411b85b25e2207ec33905ed0286a6394dc800f41bc00384bb097a3e32003d069098a3e4a001c003000e0ee4b80400780065c041de904680074174050800310063f12001c0071eda046c7d3977b20b6000c1d590592e720e82001c0071eda046c7d3977b0a923d3407e81b50142000c82c85ad2fa24184791912b0f96532cb9c816a8007001c7b6811b1f4e5dec07e8465000e3db42a48f4d019e416c32c86510a263e2c0f380071eda15247a681f7110206e43eb8003025106e602085d50bb2220444287c90fae0b3c096812904320b440048213017607cc7f8411b81fa028408d85ad0b56416406e81b903ef407c82d9059075602842c980071eda1964328874d09fe5ce47c581e7867e1ada0dcc0a10b26220a08dc0071eda5ce4830811b01fa06d47c581e70fc2221c0b5d0611f161f4c82d80a10b2617141d084ff0e9a407a08dc0fd0142164c0038f6d0b6e5d4c82c811b01ba5e5207ec00703723db207dc6e70de6012c02784e881d30124ad740a181f6001c7b685d50bae07dc28d80a120ba14ac7d380e91f8a055c07e8585033e06741cc8f4d1f16415c04580ff02d21f8c3f287db0f9a5d6ca8a905b20b2047e1df851081fb03ec2c081f681d3001c7b6811f01d2416c0a680fb03ee41742958fa70142146c2c080fd0afa415c25f8be92c3e168c042808920b25cdc79140fd82d63e941cd80e920b603ec0fb905d0a563e9c2ea85d720b2168c07e858507320f12074c0fb03ee001c7b681590b0214441df816b0cb21944b7740a1a0ba05ac0038f6d01425d4c77840a181f607dc2958fa7014205ac0038f6d0076007401197371e4605ec7e280f1239502860038f6d0f7a3f1407480fb03ee20c42958fa7000e3db43de8fc520b205ac3a08f23014200c406c81831f1640cc02183411de25bf482b82c3073e) (q (ReplayFast.packedGroup 6 0xe5431b837f14de2b3c56a83c90ce225b41c0988d114254f48388ada870308e411e944514250dfe2a993970416020c1b3837d0ace29f41b18a8100320e5401f837f097641c428a8a850c6a18449bd437f86c600fc3c4935086fb00641ca8039007e154c5728b3f165e0d8c1be8aff0c6e2a441bd9125132202ac4a6437d8aa615842aa8a91162e031c27543678032154cb1786a109aa0834bfc8433018e519c1aac6b505010d3e39e8093055a1c4219fc799155909fe38798e684fb0ab42c4420b809a012c175409b813619fc04d92350cf6082c13f9239008a483404d867b2816480c13e90bf07e2258c52982530bba4844358924084ff0114906809b0cf6502c901827d217e48d41d986b30d5e0d3c9089241245e094c2ee897a84fb01048a595f70cfe026a105d22f017f0ec41a7409b8082452c04d80bf0082452c04d80e701ca01e4022920d246a082c13e8214841709fc020914b0136039c072807900f6011490692351f363e64bae820b042209f6300827c84ff01048a5809b01ca039c03c8045241a48d432f81db042209f62ff86ba8137011490692351f3601048a5827d013609fc2ff8fc284ff48d4022920d04fa3e6c020914b01363e64bae81db08aa111c108822f04621aea04dc0c9004e009404c809b281e62a41c9427d8082452c022920d246a3e6c7cc827d04f209fcbae866b06aa1ae217ac093020907de0dc85950f36304a0dcc77b17b504ae609811f823a2e7207ec79b175503a60e5867b08fa65d48af405f8aa24f6c2a5405b80b64ddc216937280b710e4217936e80a3014402d97e9081e112c0748051019602c4011805f0ba61764b8f9647023d03a680980d11ead037e37386590f2e0bdc001835b1ed61e24b92908080b7017c02880cb2f2e1bd42e985d90dbe016c06f971f06820b1a06fc0df1e8a034c807405f80a2032ca83805100be016c0d440a7888a225202fc05101965e5a02dc0390bb2175c074405180a2035c02d805f014e03e40f2812b20163dfc06b9011097e000c1a680cd1e8a00447db86e70cb21bcc37a86df037215247d080ff033e0df407e90168373035c0668f4500223edc001835b1eca399c5eb817f032e3e82095c0a70d6a017c07c81e500a2033400886e70baa1b7cb7b875d24d604ac17a81b91f263e747c191df03ed0bd637386df0eba3ee42ea8fcd1fb6469c0fbc74f1b0506e6b7b926b0dce1ad436f875d01f207942ea97111b063584b0984bf000e067c7a7412badee49ac35a80f903ca0bd470f86e70dbe1d742e985d502563e4c7ce91df03ee1ff2095c6e70dbe1d740dc812a85eb5bdc93584b48373000c1ad85d305b63fcc8018eeb097e1d3c75b40f98dce1bcc07c84e88257409c16d8ffa823f1bd436f82ca814f017c02d805101ae033406c80111f963e447a9900f001e3fdc81196f705b6408c83a86e70ca21b7c1a088050eb61df417b874d1206362202fc0a7076a014406c805f01ae403c0668f53009200447e5815b0cb2194499286b6814f014406680d900be3d4c02480111f96056c06b900f014e0f0c99240a780a2035c06c900f019a3d4c007907b00a2036406b900f019a3d4c0078ff71f22000c1ad86610ca210742ea90232dee0b6c69c80a71731017e02d805101ae033406583bf00be056c08f8f450092266409581b924ea01cc009857d22fa03220dcc6e70de658cc0cf84ec8257047c02880d7019a3d144cc805f02b60efc02d86e70de611242768510823f017c0ad83bf00a2033435a812b009e266479c8f5f2dee3d1c9358f4105b652b400185d3007a047c4f5412b82561ad4b7b926b05ea06e47af8f4f0bee3d0217ac6f50b1104ae35a83bf0dea13640958589037107de001835b0bba3bacb7982db1ef106e60ad83bf075504aeb7b80030ba6175479c8f5f1e823d1c16d89f11af627bc2ee94c104663cfa08fc5dd1e7d017e02880d7019a004479e8fb713321ad40078fb5234e3f6c7ba86e70baa1b7c7dc96f70eb20b6c3a58d8280b70144008805b00be16f42db8fd080bf036400886e70cb23f2c2d990790f2e0bdc3c4904280b71b9c32c86f30ca2016c27484e70ae6225416a86b680b70144008811f0256121c02f805b1eea16ec7ca405f9f9a16ec83f405b8b26035c066801100b6017c00185d30baa06e479e8fb71f921ad4007834d097e469c1c08e0b1d6a21441b1888109f906e637386590b6a16ec3cb82f7035742143c4904c8257047c02880d7019a03640088fcb1f22419c7a9900f20ea003c25f8ff70cc21bcc33186f5032e0bd482183211f522e1c1708d1f1726058c6ad411f80a2036400881e503963f2a061c5bd023d01460288f2500223c5406196fd033e3c340698f27023f079407cc3b32e25030e79886e70cb23dec79040519e221b9c379837900a23c3c07b80c30aa613b407c84c50aa6000c1a6837900223c5437386590de61bd436f837d03ee3c340cb80fd8f2e218c19f82f681f3131478780f700060d340088f1506fa10ac79385bb1e59030e0088f151e62030c0cf8f0c81873cc40288f110186004478a80d11e363c3c02d819906823c4c0dc87d88187034c7938f3100223c542da84b9097e3ca402ec15b023d014678880111e2a055c02884b9098a12fc7988f290b66017478680d3023e3c9a028c003069a3c440288f2701a63c342a48f1301fe) (ReplayFast.packedGroup 6 0x17be19f95cf09fa297c08b89bd131608ec33c803f067e573c594867b007a17bc3078573167215ac5a2871708c2172408b89bd0d221d9c3e193af28a222b42fc94b106f227e431c8afb284a2b84b558a8b0d431a6423e856d2d2518e619f95cf08c2172427e8a5f022e26f434887672382505c0af85630396622457045c98b9617345948573167113f619f95cf022e26f43b38039007e19fc8f085f5151611845a2848702321c5cb25841d156a2becb5683c7092a642c4c5860f1052223c19d949d04b627e459485c90ae65aac59c44d9867208fc9f8437f8e121df21bac52f02ed0cfe19f867507d60dd43cc8015155a2a9483886010e06275c506832f12d1019638184d8802b019400a801306fd115634a8c90867f0dd419f83750eea17d433f8a4286eb115427e87750bea19fc01f85eb0e0a045c838899713d6272c4ac8375123518363828565026913f613e84fc8ae719ec2b944fd8f3227ca22ac4550f321e6c306833b0e0a1dd401f86010c720a9435084610232296433a832f09f91a8611f87050eea17d433693a7007600f43bc463980e6045c00b82d1041e00e401f8a2d143a17ac9f38119144607f4501836303ea257487b80ab123d18363828775022e26e42fa866d12aa0cbca11899c8c0300ec01e8093065a4f122b9c03d007e5a8222ac70508aa13f433b832f0c020cb42b94601812600ec01e93c50ae71e6451644fd812600ec01e8985023a13f49e2895c89fb0cb44ae44558e460b443828117007600f4a8582a3055e0b14191845512aa25744b79499047e125431c93a688ab01cc08b801705a2083c38287670cee500419788e9142e12549f3959703f90d1e38286752a72505a13fc29d0685045e55b834720e215cc22a827f0f0625cc08b84550e0a09fc33b832f09f915ce22a87750ae609fa27ec4550eea045c1a380932a16564427e86eb123e57b42fa88eb0eb219fc452860f20fa280a22ad5910c0211545194601868e180422a907113f1180630083470c1a1a8422a856a8d430c8c13f9801107a229441d82a50e46045c1a387670b961c1ca66849308aa2b8439785f50cfe297c83e860f0c6b024c3ac460d88aa262a300c03b007a0b122e4d94915c10cbe19b832725090c76197831c8afb5144459457393f21e6c4f24117868e573c13f8ab50ae62a9438189690ce615f44eb950b2b220a8c5068117066e1e1a22ac03b007a11522bed071068d15ce1a3803f0bd515ae01f85eb165113f61a3803f0bd613f21aac72d0c421d5a1a3c27f068e1e641aa4549954a27ac0b28a2289fb56445114355930a09f41a38aad04fe13f4a9b88e327ae27ccc00835489fb0d1c1938355ab2228b21a3c35504fe0d1c5a284fd14bd13ae3918f58868f0d5419984eb04fe19f414e968d28f20d1c2dd860c89fb1ee430644ebacce29621aad5cf06aa13ac4c54355968a09fc507807300e201bc03a84fd06aa2d1455a803b007200fc2a484f315c215dc85684ab22591526039807100de01d427e8355156a2d143808039007e1524894912d29c214542b58afa8a9301cc038806f00ea13f41aa8ab506c62ca42a48071007201d489a91310aee14522a4c0390a9244cc2d699948a9316dccca44fd956a2d14ac883aa89d702ac4a344d98ac6567a25ac0432a69118623087990f3a2c42230c2490f362d1222ac333058910e68d990e302fe49321bec5ab0f2d09fe13f93f906f9103eb73851e871b46d4c5e924e86fb01d40389591147200f401d827f058a26441998b55157a253483889fd2a160c8c11e95ed11c64f5c455815f02c62bfc375959d0bea2adc32a94410a2109feac8827f04fa0df2153d0a3235605ec8cc427fab2201c400c80752baa09fc5568a0d13ae1dac15286a50a322a7ca8d95230b0e2a5ca5185530b1e2a6c27b8aa9072a29ac24d837b0e8a4d5a13fc27f054e1a9412442a784fe1a94030427fabaa01c403a85930a3210e422a840f071a05944e8827f054e27ba13fc55b092613ec13f438d892613ecaea8a090ab6528c513827f871a1e7c13f440f881e546c509440fabaa059420744558b1e548a21cd5d513e601c40378015003201cc03a952327e6528c39a93fd166a0e5409c8adb09e2163c542837b25ea48c4170935688670deca13440faa36276a1d5c9f902ca28ca13fc3ab02ca288c13f8a32875727ac13f89f886fb27f455e8b4d02ca28e21b3c6770f0d0d562a993970416020c1b38abd06fa0d9c105808332920d5454d8563152d0e86b6c947886ab031c00c855316f218dc1ca962f041a0d521bec3670416020c1d0962d0416020c00c83ab026e50941be839287570e841b3820b010629ac2b38a9687430d9c10580830aa64e5c55e43818e0e54821b3d94906cd0df610682ea86cf082c0418039007e154c9cb836707020e848f0837d07562a4457f855b02322c5a1d5c039007e47842ae856714ea046453b43a194ca15742b18567149e292caa08a3e8703154c9cb8a4715ca00e401f91e106fa29bc561855f02322b221b3c20b01065dd4bbb836707d60dfe00c984486fb0df42b1856115210df61d08ae486cf082c04180190aa64e5c1b3839506fa0e041bf80c7075615742b184eb15d10eae2a98ac30ab213ac564437f8702154c9cb820b01060d9c1be837f15860e862b28a6e8703154c9cb820b01060d9c1be87670032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cdc34087e72d6a07f23f3c32512fd1a064728b370fd22a9c3838b1d0d021f9ca1681fc8fcf1b2436380310066058c0c8970d0fcd1fa60188033132e06443f48871154e26b624a98a0932f057c0b1887903f923964728b070f3e1e6c5998f8f167923964cb88e4921b00c401b925e91cb26e401b89b111d623a447188a510e24e8c9eb899d163a23945998799167a15d456987ab154d239633d89ad14fe24346208629167a5fc47c089ed136a41b4391833b03fa516cc928ad311ca2bca4d8d4010e0a2a9a4d6caa7135a295433a8997006200d401b8705280223ac42f880f07f6192c4d849ad935a26e633b897e935b2a9c3828699006e000c4d68af3280a08e44cb8031006a5004475880f136309744bf49ad954e265c3828495314221c4474953712fd268e3828495314221cc42f8031006e19d4af44997932e24e24cec035006e266638185e6932f0cac4bf499182820b640939787280d262e392837b0d1615841e9849b289610ea009c01324e903a600980e89243004c4904987802646021b7c01306dd2276009889c930b004c5a7497b80263402213c013084d10fe009843e8d83004c36048ff802623fa4bcc0132a7517b600985ec92e7004cadf496f802665d24b6c0132d8525a6009988692c7004c9ec48e5802623924aec013326d129e00984a692b3004cb574955802651324a6c01329a5251e00997c6923f004cbb5491b80265b0248ac01327d9239e00996be91bb004cb7648d380265ac214dc013053522de0098f3a910f004ca60488180264e7243ec01329592166009946490af004c863402f802600ba041c0130105214e34887cc90a31bac3ad481f83ea207a425cc3918ba0ca45b1446988d20cec19c8d289057027c1f4481f9192511ca2d4805838a4ea2252c4a5093e0e62400c013077e5282093c141024d091e32f82468ffb1a2c70d432f8cee0cba166c2af059910f62b0843c8fc71d944c347dd8ce262ea21ac59308691f6603088dc8f9b1c846e4438f8ed20e3a09ac7050269074e02281d28ebb1a643ae47b78dde0bd230cc6910c311eae38095a088ef0f5c23b47a98ce251ea31ec3350c7918de2c286368f471cdc9cd47a1819a5af23c3c0932afd0b1e04982c68593024c164409b8086026a14bc29704020a023bdc70732951de638f881e83a7074c3d446498cfe19223aec3d731a91d3e33f99508e8b1d949e847358cf65ff2031c03700c508de00983c3046e530235dc64f0caa1172357c04f0096127cbe6464daa4a545c4734639a8424782300d509292117d69ff872d281617be04994ae88af0564b9e84570e5e144222bc1592ede5cf2228c45708a219aa165c0930595172633f845527ce17543b190f32d76005cb72844d2d8d162631290da8ae700c406687aa8ad719e40b1823d2381152617595cd05dd0bd60ac82f485ff087c16d82ff0a8f5e1c09644b784ca098c97844afa2d2458c130917488c3009c015817681cf039cb15427d81a2035c84c4117828604a204ec4b70d8e12ba03ac013010608dc3ac407380264fb43ac40718cf618a4bf0403f85b25cd201ec7052a7260da00bc67f0d2a121431186b6802b0d0498a401380260a8c2c4401384fa005401f87030cde172c3b28013002e27f401e940111d2160c40d96b913c21c543d089da807b09f400b803d002a0c9c4ac4017807a09f400a803f0e0619bc0098117002e270ca72823f274e0ca44a64017802e00f400a803f0e0619bc08b8071064e08f49d3879f066a5a1c4d64071807a005401f87030cde045c038940111c64f5c836895480e300f400a83291229005e01e827d002e005401f87030cde045c4dc89f3047e0cd49d38327130900f600b8601002a004c51c8a2d0f3e5a1c50e40178026045c00b8071138500eea58903f20d9005e01e803b058a0c8ca8582a3002e08fc8388015007e1c0c337807129ca4e9a038d50b00df1bac40d401780e6045c00b9071041e005401f87030cde18040498013007600f451c899d138e1cac3ac82c50c1e0c8c9f381fd2cf252c201fc601007a00fc037809d144501be2a38015007a00fc2a4963f12f209f419389eb20da0a9419a883d10765274415806f08c22c8a037c27d13d6004c039807100de01d4a5b998529462c7a2a4c56b04fa180433d8549164515ae009856b0cf62cba2b5c64f2605151e08b803d007e26c404ec67b2c7d005630095cf022e26f4519827d13f2151c836883d293a02740098b55002a2ca42b587330e562ce4c048b448ad7573c009881b16a9151eae78a3313160c944a344fd84760c94c2e87b720d91186ae785f4813b573c33f801316aa1804c7b8a330bea27e45a2809d1569113e2c38546875708fc43e433f83ea232202dc05b22f645fc215917880731cacb0a40198ed21932009c33f2b9e13f452f81170026005c00c8075156a17241e383c9079a2a2c57d86990ee200e42b58b2908c2174c33d857308fa15b43358459049651b41ca4039ab9e0cfc27e8a5f156a17244c5836307561d042f78a5f007200fc4a38551089d17beae7833f09fa297c1e48a8b131600ec01c803f0b2611f43d188b7128e072c3fc80ab21be449c853814501ba06fa1d5d5cf067e2d1413e86010755172619f95cf13160cfcae784fd14be17bc33885c9022e26f434887670476231441e827d0c0227e451997ed128d) (ReplayFast.packedGroup 6 0x4e8c435889f0f160b7426444318eca00dc019873115461c14af384ef0a062b3424984b310da21ac44f84c90546596a02ac90b0aa601544f4843108df1cc43ad86e30ebe072c1a488c1122a1712218c90b0a1a0a6628581cb00af21f41a4405592161c7c3b285cd006e00cc02a84ef0a062a8c56687050926158c2598aed10da256444f82a5144101562a9829880a703a4002831d00a601542b3843080ab120c02b89e90d121c7c2378aed09a223dc551871f0e0a015426144d192161e2c19b89591441130e344871f115e173c2fc446f88de2a8a241c37b086356ec56640598eca1254aa7924280af2a8c382805900ae0de41bd8acd0a060fec2188aec80b3159c2b28acd300e2bb202bcaa30e0a1a2438f80550ebe183c2fc88ad0f5a25dcaf6893480ab00dc01984ef0a062b3424994272b6612ca029c0e90c5203a43858f7d063a120c2b3837b070600142c985cd00a6015402c805700e217ac33d8f8127fe50840e584d10b46150c4d489530cee179419b899b0bce4a5c26192f68bcf1d9417087fd047255d22f2c49b0e3e20a22d1c76513be255c4ca83d30cee50a444795c68a870cec40f44d18b26014c02a805900ae072c2b89387255e130e30d81bf11721fe2241c3830e3e1d94bf886290cf627644b58f810cee269c19d81f504761de43d883c907a6232c5228ac1311628421c1c50303cf1cbca7c40e9800a0c74ae78b431642079c56c96b916960e0c57a890f090603a454144838aca2aac237c705086326b4a6a924287075ae45a586892b9e2d0c3b2890f0b9a5a4452b867501d22a0c1e4838310b622ec218898283cf573c5a18aab0e0a079c43888e9127a57b44c1440d8d46526a1c1c67512190016ae783830ce200145a18703133a229c43a840d03ce2aaa206c6712b9e2d0c4ce88a710ea21843818593006200dc55583f5121a11ba1fdc72f2d4500161c1831d081a00142418671133a229c43088750e06164c018803707ea24341fd846f80a6015402c936709fe221442a846e890719c44ce88a710c224343818671133a229c43a81e713aa1c0c338899d114e21d40f3848314d21c0c338899d114e21d40f38861098600c401b8a9907ea11945bc44c3806200dcaf444838e0619c44ce88a710ea079c4d287030ce22674453887503ce0c7401c8725114221dc9d1868d03ea17f41bc848315760cec350878b0ac62a620f3c0370066079a241c68d0e4a00dc547833b0f1612ec3e78a68800b63dc20687030ce22674453886110ea120c4508877006e00cc00281e7120e2aec34495e70a1a142c83181f10bf61d0c3078a6908fa1b02002c4830b2600141fdd5bb15290016029805500b2015c018803707f624349b3864309de13fc3af88850c1e00142fc44838d9a1c7cc7b98a115751036ae7840d0e3e1c945a9857515bd1036ae7854313ee10343838ab2881b19c401a80370bce229c43a8483081a2aca241cab30ce200dc01a85e700621ea457c848316a615c445088770ebe183c46883790d12229c43a93a3006e00cc2f289bb0b4613443c58adf0976130c25945e5914221dca5885cf8c1e1d7a2a1d5cf006200d455987a928921c1c57c88a1114e21dc43a840d0a86120c5a945438ebe183c398875b0dc61a242fd81f129b5103601b803309de140c259849315bd0e0e18e95cf0a860e0c52e87b90819168e19b9591146110364dd840d0af62d4c2a98911039615dc2bc8adf1512173c2d196aa8b9f22bc47b85cf11b51036206856f80722d4a206c911081a2b7c2818487123510364dd856f15f2158c0e585cf006200dc8909355082610342e145cf8672575c518456fad222b7c2418b533116072c2b88a312af215bc19c945b1511168e30788d28adf23dc43888f9114a00d401b80332a062acc37084910dd21c1c259956d0bc9120e2b795b0870700dc019866f0e06267445388750b46173c4d6848309de140c259849109260e0c56044838cde1c0c4ce88a710ea1a044d686470906072c2e34681935a00dc019853f03ce56ec56046478bb6121c2e381cf039a239c010890906e604622e7c92b0cde267442788e90e062c2c4b345a38cde267445388750e06290401b803303ce56ec5224543ab9e2d0c337899d1152204c4c195cf168600c401a843104ba0cac49e4431847a08ec5159591136d0c7618e843114a90c762a183230d022bcc4728b37063a2c1c2a08939006a555458e8aa70f5e25fa2a1c68115e6239459b831d13662c1a218c68115e6239459b831d0c8e2c1a18ec68115e6239459b831d14aa150c3428431167a1e74b328b32863b10c459e831d0f3a2cca18ec8e5166e168c3f5831d06465a9a2d1c8e5166e00c401a8037114a217c1fa846508ce29fc33e86990d6e2a9c314944916390c7649c8031006a00dc01981930322057c4bf93e510e20c749d9881110c20fd42d1809d154d0c764728b37047a08ec0fe831d136910c63408af308622ccc39597a488631a0457988e5166e173c2188a550db62a9c01b80330f4a027236dc9390db60c8c01a803710e24f944bf443191ca2cdc2188b1d0e1e1a04a8e8af288631a0457988e5166e173c5838035006e00cc37f869731f22a9c569843110e622942f3867312fd1b6e3408af311ca2cdc2e78b070cfa1a5c9f7877d2a2663e458e8aa70db629545699477197e29fa340c93911ca)) (q (ReplayFast.packedGroup 6 0xc3e1948163061e0ce4611879b156e31fa187d3f5061e560c18894510dae5c2a351c3e511391a16b5a8c8d0d0a5a1c63f46858f3e3e3c64542bd855a0b2a0b6c2bd02da0c6a340c68d321919f68d6818921490fce43083f28ce30d8ca8f94488c8f0b9426285fc8c8b08d4165464383be0b2a320c79f1c5918be3cf8ec4840f35443348859040e600a311c61d327d187e1de835306e5186e05d82c70562083a27fc2d9037e23840934117828613fc7a18116817f02fc2ac95688bcf02fc2ac9910859b0cb416640bb855a0b1a005c21d2c6e1f2c05d80090016201a2f2c1592f15168e3a5978889ab0ce4af944d3868608cc16340bf8f3602fa264c61f056b1c2c3ac40bf89aa179447d8559017e0ad426984c9266e1e2c391857f195d132626485e509aa02fc15a855909a611541bc8621084a235c2d18ccd0e42126ca929369111a111443d935f0b42131a269c6950c4211542c9829d1f0220dc35f96d9081f0ecc22397c4856b02fc20785e50ab223ec2188d112b2207f205fc40f09aa1794264855911f610c4348878b0e461c8405f8d8503fa5fc47ae940b056902fe22a862127ce134c2f38e4b1ac6235cbf8940b26d64b3405f8eb90bba4d4a2f3d49532923532269c5590f06109422a85930a3656a49b484d30b21103e26a85e50ab223ec218881d0ece103c2f38691047e1e2c36587230e4236146b19247292a19b44518d4c8bcf179c34a84d527ce188420785e511f615642fa80710c361e2c3918caf1afe0a746ab8837112e34f230dc68f0c8213542f386210e5a103c2f287670f0a186c2d18caf09360a9436c86fb0eb1186e26a93e704061a3c322840f0d2a17d4038862108aa17942648559053a20dc35f80bf0c3635346bf844525a9186e22a86210d7e0ecc34a872d315620fca1583232b520d2c0ad80f10105179e20785e50ab223ec218883f1b0a1c8c3c58645062a303a207c4d50bca156447d8431081e0f4c347857f2fe23be44598c928aff024cb4b440f881e13542f2855911f610c440e8e690d2a18849f392c103e2336499b9439051a5dfc41b8e631bea225c71e440f89aa23ec40e883f0ab2103c348823f0afe1e2c9f386cf03e20dc436e826a881f13542f28559081e188496088d7199a5fc4685889719d1103e2f2855911f610c4688829d06860c8c2078c0e8aff17942ac88fb086220fc348878b0d9e52340b18c0e89ab17943ce879b09aa15fc6c499491d8515fe2ac88fb08621e742f2879b1e06135476187230f1664943488e6d0afe345226ac55911f610c43ce85e50f363c0c264883f09721c84a2d878b1cda19143488d15053a13546c48c13062a50fc6f44315854a058c18a44d5853a58bc10684d50c460a041c5975126d1179633e84c931d1103e0b1830f91f620fc18786d7081d178e3cd8e9a8b9f1cb422a862106f21d5c27784c68b473364a4a8cf28adf26042a644c98b26146c2a584c931f513462c9854a8993164c28d84c38666152a241c72d0c4253f2218c6890e4d103e20783110d9e240201ec3d3007a619431f97f487ef053cbaa438383d660ba18ec22d31490b7646093d3018a25a212cc4812e1d0956102862532090726460887c838b02ac42f880f1ece0fd2074c1c70386020a04ec679101e217c05593e280671da4ab14005800a0cb418e803306660c8c049809d1462262411e867f1f1e2d4c07488d71efa1d6454489f70e5e2b7c7c08543137503a60188035006e183c3148b270ce6178c816825c813b071404e823d0476286c4cd93f90f3628da04ec677006200d412e880f11d654dc7c78abb0f362a72019c333064600c401a8033013a293452e89611246280433b823d04ba20443f6819102c61e6c524858314c502760188035006e00cc04e8b0f128a28c44c4823d0cf2097440887ed10c203a204ec031006a19d40e2809d143608f412e880f11d654dc54e409d8cea00c401a879b013a097411e823b146e4fe44cd409d8f3600c401b8033101a204442787ed10c202741fa85a72c0224d4620894a838b25c43cd8f8f131d03a60c985a707e9027601a80370cde266202ac72b0eb5014e018803521da43bc25f90b2807307140e48082800b573c07480390ade03a418e95cf000a00e4593838315be014c02a860f0c5e13bc559849303ce027454441e78d120dec2b393aa813b244445b8ab309de247c04e88d106f215e4c0f409d806e00cc456886f0139015655984ef0e1600dc0198f7d13ee262402a886d013901569eb81cb2bae28c4bf6894480a703a4ae78039000a59b4593403981d20014029831d0b9a00e43b28031006a00dc59689130c5219ec16e8f810966263c54789c114c619dc11d83c9162a202c42d8259302e0fda029c0e9000a0c74029805508620b742418a3d03ce29cc4d18a6883cf120c51e82550986079c53644c3920a154c4ac846f140e273c5348a610652249a12ac675006e13bc2818a6914da1c143e78871039623a412a4483920a12ca218c31d000a03a402980550d121c7c2188905090628f4259c70b0c52663cbff887d0a1a1d7a241c031006a19d4bf886290cf6273c7c0896513420cec11d878b11f2203c12e832b124d10c6074831d000a014c02a82dd8c525d8202aca7b1546173438f868900aa10c44f487650e0a0b7423e967c85bb00dc01984ef0a062b3424984b310da) (q (ReplayFast.packedGroup 6 0x4daa0c4c189136e4a8a4f0c9e126192746075807491ab01b403485169197573c2a8438d91aa0e32257c8cb095e274498349e5a3b6061489149e1a46e4cb497c91830017050400549dfb00a27521eec423004e0f74abe4189831244540bd9276831305f40c449d793ae4a6a4edc043246526ee4dd91a5030a434a4ecc179030a432a4d3c9a72281275e880818523892756328866108311086328866108411a9635282c8921b0aec0b6890c8d4b1a9416249d184d24b6a4e7c52b0a99272e0c0924e8e3b0404cb247198e361c7438c8d5e80170b6c005497d808625f24e1c0811385271e15882ca80f701ec03b8514938701f428a490982aa25c246ad43b234205ec85542a791aa0a9c48490c1232527068628185232d26f6040963a937705e40bd90ae9373408478a8f611e1e05e478941898312433a4dbd0e50306493a4dad0bd030a46424d9cfa31fa1232e25b84ae8f7f5bf4465414582961efa09ec145027926c68dc90e902fe494a4d6c3b5072d26a60bf90e0934f061484c49a58b96173477d49a3a4264c5417092de934300a410b497d808e25f209ec13d231205048d4499d876a5442403c807044a08ac96b499b93364c6c91282db25d9266e4cd921905ae48224cdc2d905c24b822eed22d247e1774900499985b20b849724997806e03744cc49898086265a0a2c145131126661d281c0932f011c0229206900f4b141139334875f167c403414784560eba09ec147028a04f48fd499584660b124c1c98322b2033486b49919322265406c80d32119265687080cd22b5264606a80dd019e42520f4c1e90595263e39886349313052c09f918c93070354067909092ff0f0c28b4285848a47ac14243b1809e0ec4041497d8082451a4bbc0d101ae4232441c047110525c60848138875f0ebcb9f496b84c2099489c496781fe26424b2c67f2cad258638593c292af3e0414e96d892a715742aa8bfa9297056cbc5494584ca415249cc3370672329249ac6510cc21072495c92725fa088c9624927844a08a4961492382066552095c12b176524860aa8984922f08bc1074913827a0b6401f890faf0e0bea486d593005d02fe24a80be91ab0a9c0c488d4921702acaf449098302060c84e42a7a10e0a9a005c26300150bfe0a082fe920b15645f347c1857e1f0207ec43f069101be03782af055a2e3c375881b176a573c5d9833b16ee2adc07e406f80de2412483c79f182924164838905066e0cd47d88b8c920f241419b89510dd61b8c0e181c7120e0dbc3ac4907920a0cdc60a95cf182e241c3cf8c04920f241419b8335156e2e32482c2ad173e0ce45ba8905156e2e5a482c2ad2b9e24065ce879b173d239624d95432b8d2206281945c8f1f1e3c440829f0691238604985d50e7659a246dd5c9283a54da469c0933239234602489209197198432c845c9177056c28848b98052008c12548af8a1a0a6ca5d481d8d4e2072454d19b249206148644885a552475c0bc927a8907120c44248138b9a204a453cbe90ac62fd2451c7230e3e1c846af48a1835206b40638590913b0cd419c8d3e912f17346c348858dba311a43bcdc50aaa373a43ac17f02f646b2439c5df02ed21be43790a901ba4272437c0d901aa46c2436d135251a05fc8f4486b89d2162c16a47e786721f9a42ad6c5036606b40718082903f01341188082903b031caa34813892613aa23fc47f08f2020a380c5630aca2f2233ec67d21ba4a840c591ac8cfb1c040c3867c900f169c2d2938a8ffb0cec5bb47f98bba073a3f4c0f702351f9e19b8ca08f5f031cb6c46dd98360cec615448389061b723d4c037006a00c487547a58f4a37646bc83351a091e963d28cbb0676348a3d2c339066e329a3bbc1630eed1e162af8bae831f51443f6818e8ef320f4c8c475782aa06a2050d4df01411d1e0b180be8e871d0c2d285a726b91d0e95385a125491c9e1ce94b2886b5dd4bbb81768143028421a8ed0831f02ac33c818e8df71a2438f907d06c602ac45088a72746218437d878a8e1f17741d496108df7166c1fa46dd986e0cd4614448386720cdc60c430fae721b6a0e7c30f191a073c37d897d0e62552c3848f7d0906453421f8fb106921524150812f00e910fe0e181c706dd0c3e37d86dd187e2db40e7843f191e25f41878c770f3631fc2b894bb08de0a8414f88b68df710fc6478c8b2b9e1bea380c91723a11bee3cc8c8c8dbb64d40e746dba0c6502c15e46cf8e0262b2352c2b103dd073e21f8c8f1862073c645811d0f3230fcb5a8c8c839f30c421f8c8f12fa573c646879b18fe073436783370f120cec61f8c230f722564c498c63189a31dc1918346839b073c0e686a506de142c2de86c08d9f30c421f8c8f12fa0d2414e829f0542308c45b878f0b8a56a43af85531912183cacd46a5839e07341b7875e887f1b3c611951b18da10fc352858718ed1a963678c230db61a9463f46db887e1b6c2c78c588db71b3c61193f9191613dc9f987331912126c21f85530d1619341bd8c4d13164eac23286d98c1e0d42367d8f7186210fc2c685870b1e31b463b8c590d0a528c644468583ea1d1c464443f887e58c4618443f887e56c4645443f8d0a30fc0b28c62861f058c194830f0ac615946368c59087e20fca4f945111de318c366c705328d10fe4be8311184610fc61883372b090c4611f83390621) (ReplayFast.packedGroup 6 0x2fa1a7cb0116b22afc46d8992857f0ac4159824b12f10ad624f85510a6907b632a865d0d7907862408082837b23c41b7418fa83619bc1c788ea822707b4a054019ad720cb400c40fdabda506c0e74019831e1cbc3b182f50a0e0c8c07e80930eb20afc3108113037a1e6c5ed8dfb18c236bcbfb8e851d0e08f42e587030d1200641978e7d069e354a0dec72f01261d6431095cf0aa23a2c7018c671b6e2f8c74b8e9129e208f4339856b0d1200643c28e81277638f2089c0fd0a0e1cbc15f80930eb2188430795cf0aa2063c284832302261c143cd84b7056a10040f093bb11e219b4a0088e3111206f481a98811d910786382876703c2312c6f88677065e183469b834f1c2507863828675206a50040e78e571dc623ac11e98e2837b1c14625832f329234da089c72f01261d64307876305ea573c2778113180638746428dd71dce08f43bd856b0ef20e02089c72f01261d64310860f2b9e15443b182f509de06f408981e10ad610dc9dd857d0df6385a2bec4950e8d15aeae783370db60d244fd843e886f1a6c39780930eb21884ae7857d329210da0f0cbc3181207841c093bb092a2fe2089d4f10ece53ac2f38c27199a2e2c685823d0ad6044c67d93bb19b1179e19c861f0d524eec38585e70df731ec76a86fb1db11c2e7138e170e3e5be2354c23f06721d9c3858e271c4631446fa871f0abe135435488f9078e096a385d4f10e16073c73186790f091c2e3b381131cd21bec62e46a99c4e1c7c9e594a71c2d187e5e181e10bce4eec5fc44b78c5218cc307836f297e40d45284401977640d45fe42b59b2640d46e841e1978630240f08bd2837b36643858ddf277607846d340fd831e1424397867f037a024c3ac80fd056a51e4244840106dd0ad6397818f037a024c3ac867f21e626043b387632b9e142419184b718c236bc6708aa12fee3a1c71a823d06720dbc38f84890d7a0ad44bb8d52896f03f43cd818e88031e6c55041bd8cfe1424397850701261d6431981bd28f21224468881f050106f607e861f0e5e024c3ac86290c1e1c1433f90f31302063c3b182f52b9e1424283832308021af415a879b0f4a12dc3888367037a1aa2388c2a3054a1c446178d471462359a354c36714824e9a25bc1fd187a348c65d94972bd91006319867f0ec6122435488d106de207c88b9775003e092c3359405080261fc20a89d9096e538a30fc72f01261d6431480fd0cfe43cc4c0818f0ec6573c284832314660dbc24486bd28f2197415a8a3700de0d24b28861f2b0128de3b3879b16d62eac5cb8bff179a2e0c33b823d0e4625da519c79b126503f639795cf01261d644c0818f0afa1cbc07e87588afb14242be8a3906dd25de0fa87b13001063e196818e857f1d8c15f418fab9e1cbc3b182f50a12141c1918a3301261d643148a3712ee154451e8db918d23a347028e93283623ac476885f031e4f3c74193bb1c7d28f639780930eb20c8c51f80fd80ce03f24bbc3230a121cbc3b182f51466024c3ac8a370c521884307867f130225dc6dc8abf1d323a347498e3f06de506caae9589091223ac7419479293a0d3c67594b11ab125de284872f0ec60bd4519850714790ad639782f5069e0ad44bb4a3d93021cbc04987590c5218cc3078a4306de52dc58d8a932aba639451e4a43838e0d22520c66f039d28de31486210c1e2f944a88b73182228dc605836f2a6e2f1424488eb0cfe51e4452949d171a6054a5881df057a2e7a51fc6290c66183c1b794b7206a299a51ecb01147316043574a378c1e18a481a8c0a9467573c39780930eb22d6407e470b9b9a15646ca8dcc857f01c438585eb057e55ca518c6770c1915f6314836f151a2cac4c68ab915fa02b4c85868f07a615f2516c44b035128ae2cd92b2909b0efc4264a1b94361542514d44127720f9c064495d87ce2572513c44b2a0e06ca50dd6950a9517a62bd85e88f7f1da4c6c4375813e0dd212cc69904b100163a080048ae701042b9421b843658821ecc7bf14350dae1ec836a870f1a641c343fb8a060fea3dbc6e90f6d0b8e2c382e284e31c1c13844a78ee2129a4b9c09312e5288e04189470c8928860d89835021200ba4edc04713b528765b78b5f023a2d72502c3bb2f411f6612487d91409286e330865908bd285e16c82d72415284e13190f494230f0c3a98514941b0bac40f8f7c941308a448949cb88d2272c6f583351b15272e2348d168e03272c3808bcb0ace2f9a4e5cbf317f615845ea4953b066254c2b285631c91254e72885671d4924162eb85d50cc21964514464f8c9e195c14148a792d2635a0c3c187180a254c5f94187914e254c482417d9412061c8da817d2341061e5048187139528268e992a302f249da503c14b027e4872501d28d23d205e495e47c1858a1f041644a01acc6085c15882c68d770f5c35d841893fb08cc35249f9a1361e8486549f7a566478c0c2912e93b3450484c817f22ad260eabd945491a7009c1b945e9ac2a4eb437595e0856b0af446983532e7617a415a40db81b6260a4e0c9c102f605e485049a99352467c4ec924a935326a44ec817b215126a64d491b093e74054b034423877e108a4f7c2132baa08424cbc0030382265c1ce906693db5f541a449eb87861d624bbc54b308d036e06d897693d305fc0c0911493c34c344f080d1230526de9a7928f060e)))) (q (q (ReplayFast.packedGroup 6 0x60d42a480e50d76235cae7811b29a205542ef81ad00fe1a643b1890508da1164aeb817708c2024cbb6810e885b03942a48015306a1cc421686bb853e200418d442db06a01f421640e58a9200544c786bb035a06bc0aa813901ca008c14e80c88d77263c2a4801512120a742f04573abee1c4a2a4c015069110b60aa994302aa0b742a4838b3191017637a88dd10c5005602e80148017034400543ad84ca09a496e40d38cb207942314015802a056c0e3879501a60c6c4bf83c30c6623fa18dc699070211b46b586c081a7071c00a815b01a60c6c0cb819504860eb44bf862106de100c4d743ad8a1e056c0698015063605d405086ba8637056cb62831b087e25fa18dc15b0d7e11b43608341121a10b418d40d38a1e071c00a815b0fd2065c0ca80d30eaa0f0c21f8a0d009e2b2c4f38b1b14f2287c19b8567226d034eae7815b0d7e255c1a0829f08f6541c4c28455141e08543d29345267a4c549a1922122de4b9c88783ad0456050416d80d3085e58e42b947e9ab9e071c00a815b2d8a0dbc35f811b0682017c23d853701424d3235dc1952b9e1d04b12854b26d24e44999923d0fd247a231ac09305921bac3ac442d8dee532208dc6e10dd21d6200ac05d0a1e00542c7858514ae071c0cc819f033a21e4ae7834302b6046c3aa83c3046e28345758b131596279c4998b1b2b56287a08dd5cf0e8210b42a6847b023510b6ae788bb1296152c1da86ba82374d3c9a09277262e046c9114015802a143a13fd103238e05fc933401594ae3e3c45d894b076a0f0c13f86352b9e16441a1819f033a1bac39896990f4a11ec9a2801522de4cf499c933b244208ac0a080d3006e10b4a064a5d9da2058c6ec4815816e105c40a4a59878622ea52bc34114ab100445d49af96122b2c4f38b1b14f2150c4d7461f8c3e43f2525c4012c6524d6001835b126913ee52584fb1ba5292ebe78e9a949329246fc84fb1c190ebe52a83af149529561d792b90b364ac2529ca5319361e7c64c4a538f3a1e6c64b462d8c5a18ac04141d983b25c7a226d561089a5d2a528c73112d1293e15682c8949b076c13a824a949716842cb92b4949313dc2788e00948f1dc4294858504ee19aa522c2d9024d290eb9c81ac948325541644a3f849210de030843688f711ec51eca3d06560ca461e4a3d990a0c946eb4a378676214a518cd050f32340a43bd03d017511ee60197b316d5100e39897b084130824c0140ed81da100a1d8c2a1076101be03782c888075fa4abd8402823703fc08d42ef8dca1bc4177445d8f361e7476143d7ac0621da1d8c3d70d32259414f83b108b9033e06a80cf2131078623d81e094570ce4a4647c7804a1f1a512d7df0351284e39087231725283e398854892d3024cb34475d92d25a7a3a7d10921760b6c87c46019cf635940b28ec4828f053c0a3424384865eba006c67f0d321d3c3ae97690c0200324dad59d0dd6561a4d3c3b907660d620dbc1b71e11261e6cc89799c56047469e411f9766047c60949779fa2169483f49758e421c8c6ae46158c2a39ec27b84f11d3925ae3cc824889131224242808291e301fcadc470f91e2165c2cf92b6844f089c38748f1a71a169495e488b9116649246dc4f1270523461bd8ed8826b04d46eb487f9a2a0ce46f444d789ae30523c2c6630dea261c190477b9a32530c6f64779a4fa47640bf9120816b112c05a97e9012a117a158cfcf2a0e280a0f4c2b103d11d864da91fe8e8f1c5c9f44727934e4572388d0fb237e061494c470ba3ae49ec0bf911e823f047c60b46fba8261e6409ac1351de90c2639c83088b2b16548db90e702fe494236dc59f1455187e30f86db04c2099484746db9426424a30fc61f02fe1aa6354826104ca453a354d15304c6496a30fc96b237a098c89d45e7999e22746cd45e39a2e1a3478245958b2a468c0bd90ac8b2b06140bc90d089af135c5f2457d8b2a30122b5c56b0f3e1e7460b456b98261e6c60a41dd804a077406444d7976a05945cf44b7896e1e743cf8e9e896f178c74e416b8cb219440b586b689031a6ccb686b8886f283c746439f873e0e949b844279dba316c77041fb85021a6c10481fb2a8d108e0ac989e88030f0c512434f8776108a15ac00307520e7483941bd84020baa09ac11d1aed032e7838b191e0102fe3cf81b680eb0cec38f887e8033573c00c80030cc21bcc2e985d90bae1cbc19182b500ea2c4c5508c83160a154c337836314a236fc53c8135017e2baa03ac34f0a0e0064b8085090e5e01d400180370cb219442ea85d70dbe21f468487592052004c35e90131ffa3fb40de8f49124e032cb7880451fa20e4c7f38f2d029641ac1298726869f154400c85072e02142439780758cc2194436f834f2d9201d21a7c6590ca21ae435e84892ca50bfe83b85a71fa10ad600c86610bb2175c05f8f8f00320bdc2a5879b003240a46848ffd0a12141c3a084b9056a0bfc26b8f94856b196437986510e5e320c1a7908500261af42408760817f160415a85810d5e109a00cc0bf003214242838581069d02feae780bf003214242838323068221f41a7994112ea2c4c5758aa10aa6057c46d43818092013c22d434f868260d443e40bfab9e00642848507017e28e443e40bf80321424397850732920c8c1a0881b10fa0a74ca0983502be154c1a7879b15722bf44fd89bf0676) (q (ReplayFast.packedGroup 6 0x1cd20bec32902f90b7e249837b0e4a23ac474949d10f66314b5588c905be183ca9384ca8ff75aac3a484c68fd30c9442544a5935a0e649cc8397094a269c2e247c7866e65ca3d7c7310ae2072cc1a846f0a1622bc1c8463f8c4e046a2bec7fb1ced100e2b084028a430a94394832911c6128c9eb906d19f9128e471888911d21d9424d9872831f172c0c7435f9d060be467e430f8e0a1c0c6d842e3861e5962006c03b001a3e3c0dc403bab9e00ec0068f8f06be092201dc7c7001a1fa4375873700760c8c1958a3d05c621e4a9f815f18d631d46408c2f184251f424d81f50aa6163c28f8b3118ad10de8f09421070d00ee006803b05c61fa439582490f8e1e54251800d00761e542a987e90e56092417186fd00c215f421b945111da5fdca0044a38946090c0d295ee886f126c28f815f10f100ee006995f001a1f1c3f487370e5609242c187150f2a154c01d8dbd1b8e36840fe95c706f61eba01dc6fd00763a846ae8e4302c60a941e993f50626148431f953880771bf401d857d02c6500446193f50c7e22ac617403b91d6238ca4e888927ae00ecae38ecb10c610da409c675274d1fa640d800c8f8f528c00647af91ca223ca4e87492d5515f60308e7c886f33dc8368d668077393c0b19704801b573c01d800d0f5e15f4124832d086e55d23d7c03b17562dac11e847b18062fa4602800d0afa0924ad4966d2bce2ffc5ed87c710262e5a305c17f07f100ee01d96b50c15185e1e994312b8d182e006803b065a55d451f8437ab3a59b41a181d92cc110c60ba96c512d900eeae7803a83a31dac0e8440382c6185a1aac49b309900ee0068a3d086e092401d8dd71dea579c6bb833706aa56a4218435581260d5201dc00d147a10dc124803b2bce1fa46918dd9197659b4ad4840303fa1d7ca0d81f50c1e182c475403b801a10dc12487af0fd228f421b82490f5e1e9401d8eb31d1a62c46bc403b801a59b4ad487c72f7e1d7c30788750cde00ec6ae8cef054a634201dc66f113e00ec44898b12836359c65388eb11c65464a4e93d702be5aac9e688548077338401d8d52913f3a1c6b982a527d51ebe00695e6895319fc8f284a9070d10c677a8eb11dda0a743d797ab1cb610c4a23886286ab0d547768d032bce35dc836883d0ebe5274ada487599fe35c401d8ee28f5f031c3d7848090c70a7446496ab03e2183c3278f8090ab33548368d468fd356a43f448318d360a74bbf47f183e223223f4c29d0d361d7c1a486310c6665b40e1819b033e065c42a41e1853a031cb40829727a607823e5c4932c511f1e38287031d091c4e4b1941e8d77017c29b400d801a143a2a4c9c10a91025605b80b101da101c202867f012a1062251d7b91d423ac46778c6b1d5a1bf4585823b0cee128a224c1a9089206b227fc6fd0b9a1ffa0bec3fd0ffd0396175873e81bb25fc40086b6814716440508a02807f05644ce4015869e056428b400d9f1e573c0068c0517d21c8401f80e50aa600549ef8fb1170621e45b58933175611ec26a88f5276a13fcc008b96801b573c0068eb3007e03942a9801509de3bd49ef8e8d0e0a124c35d8c87065654dc47588e9101e21c42588115071a05f405180b1012a0cb477a8c870cee0cac6ec80dd047a14ec12e86f70c851aee7468ef50e0a1d942a9854b0ee216142938e5d0d762c2c64346bb89260bdc47488e310f6024c5288d790e52509c1bc837b1dde1cb4ab386f91dd20a8c2e5889e884b1ca415294cc81bb3bd4768849b01b90afe959928702f644ba06eced11bb22974ab488bc801b003401f8878819f18a40f7400dab9e039406785910a961d8c06e986108ea277c00640dd802a00fcbcf93df1baa1d0405b838d03125ce42f281592f3a0b0c450836f130a1ea427f89db0f4a4aa49b5935f26a64b3406e8a07044d04f64188fd0819f573c00a803f084a28f49ef948f1baa03942c287710aa63ec427f8975057e033c33f83db277e04f437b811b071a0b2c31487c70161033e9ef84ef016e0e342f282f50bd61cb406745ffae623efa212c55127be37540728585007e154c00a84ef1f6213fc3d284250bd61794209857289ff024c7be82ad119e0dba212ca3d0b9225d406782bfb1fa1e943c540cf91ee23d443d87ad057e3ac472d8eed06f6033a201ceab1d0a37445308d70827b5e7c9ef85e52f3a1062067ceb11f0a3a2a01fc0e502be06940d1803f180a2fa40678bab02ea2fd41218403170628dc5cb40cf807e30145f4872101ca068c0af8553002a033c2ff8fb11705033e1529659172d00fe07281a5002a1aec2c884252ef6068cae783492f325f5409e94e70e4e1d840679783019a1f2c3e487db0fe206fc8da803f253d033e85590e5221603dc06784fe8d775dec07281a3002a14ac0ba8349053a5f54a7396590f49110e221945a8bff13549db8a2a81cb56c407245df9fae3dcc0c28f308ae722a443a90dd02f2429202ec6f30dce01722a4d1a921b205fc9224443a76e0c421abc3db2e950afe07e941b1d09039600a98350a9203943aa875307860a7435a87630c421ac4355887d02aa06b42ef85e1120a575c15f987f06ae5a4a216c5ff2eae22c218bc3c30a2103962a48015306a573c072842d053a1d8c46b86bb02aa05640d681b1068a046ca6887130d6615cc3d28785062e110a2b9c5510ae6061c9b44713802a) (ReplayFast.packedGroup 6 0x328c0b18565054a0cdcac140fd8396579c1a4850d0a16082c43e4077956e01da065ce9b023a355a03bc0fd30f6094468c8e711bda38bc03b877b1b1a0a94065883d02ce0dc2065c3c90ed608fc64d867909fa096cc48828d019501de07e82511ce261ec71783c91bda1dac68c8693047e072c2b883f900ee3c1c2e6834529760c8c3118c9a84a361ec07e876704a2370c6d38cc31b320f2414c8d2b0676150c6db945b03fa23e447b887106c237a43d5835b06c6182c6ef4361aaca377c12d8c44853309446d38dc30ace072c2b883f91bd236dc03b849309e607f4252837b0c8e079a128d33730f60a641c885ef12f209442be83611d8509463678251064a30d408e8c9684a3159c39084d511ea4ed447c83393186659c12846cf995e047468a439185324cdc3b3987b039615c403b83911c9633cc7078ebf0b9a1a1c1e4823f297631c4311c28d0cf259fcc2e4391839615c414c8077094a0e442b386cf0d0e188a367d337067221fc6748ecf1a2213cc24993ab0c8f1d2c99546238ace516c955935b11ee0dec76788711e063a5c0e284f309261b3a1c8c1cb0ae201dc252987b1cda336471e8df51cd213cc19c839129763174c2485e1015604bcb9c82e9223a446c86e90f5142217dc4f245fd823a3b0a2f7c8d91cd915fe1928c7084a341b461a40fd956e61ec12880fd0afe33146968dc51b5236e46cd87290d260f242f78deb0bfa188c47495ed188d188e43887ab06b60d8c6f0860b8126188a2f7c3c90d261ca42f785fd83fa17341bd81f50bfa22b43f18c468bdf1cb42f78c470c8e37822bfc29904ce0a642bf86750c161b4438287af06561e6462147af8f3250044e58d2711c51b463cc8db4853315c40e598350f1e246c40282988c8f08ec138425181fa15c40e583f9206e01dc0fe84a50d0e09446e282678f323702128c5cd0eca099c6628da91b3637ac1e486750dfa0942133c57f0cea0f542e6860b0ace0dec3cc935b198236d4382940111d652743a282671191182e3cc8da48aff1e646cb4443986e15fc6c040fd956e03f20bece2d1c0a059469f40fd81fa110c0be8cf50f3233c20bec571039640dc3058e4d1c223b1437e817d0ffe0cd42e68d6500ee3b02305c571039640dc19c84ff0c1605f438286fd1ced182e3cc8e0c89ff1e64724444381fa110c67a8cdd0e0a0fe4651832f183d110e07e857103960fe481b830b1cf639346b28e110e0a1cd2185c23f06520ce418584430cea0f240be83fd20721b42221cdf91a661c141978c4886170ca46a18e311bde0a94382881281fb03f422183290ae2072c81b830b1a2e336c6758ccf0dfa059433a9401196223ac4748077114a52744388d132a7a5aac3d58d0d0c1e0d6cadb430b8ae2072c81b83290eca13fc34785670c1601dc25286470cea0f243cc8ce71a1e1c1424985cd06f650049ad88eb11d22314185986c8c8f1e64665460b86521e646738a61195913fe3cc8cd6888703f41948571039640dc1fc842b088632c44e28ceb199e0a94382867528021e3c474891b275263142858d130c421b02221d03706521d942218675079213fc252860b0e0a2984a008cab11d623a44719891318a4e8c185945a8c17159c67287e72ce113fe194872d0bde13fc5308c19195215fe11e827089ff328460e884b19c5110e64e87c7198d10ae1948cdb19a2298464f43f98afe1eba0e2c339088503f607e8571039640dc0e286470b12129430583290cea0f2427f870509261ffca0085cd0daa23ac47488e31e0a217c43893d709e65044c95817f315a0fe47e3842b1fa913fe74e84ff1d31182e0e58e2d1c0a38a438d84f309260deca5d8c530bc257b4091937d11d1162619480770b1219d41e487b10e0a05f43ff9401066a272c2e586d511d623a44718d8110be21c49eb968b282264ac232860a8f633a746ac86fd0e6b0cd40be458990aa381203bc1cb0b1201dc09798fe8b131a5439d98ab04aa1622323c6930ae2072c81b823f06520ce4a2d88f911ea1e649da87ad06e2630c36487451186313a0e2c571039640dc11f83290c8e1cd47358e6f1bee38fc2e6868d0dfa19d424984f328b2500447588e9114a21c4a9e84ad1cca0fb433d8093038a317a39ac3290ae21a4419c87991c7637cc1fe870514c219d4a2c8d4b2a320f1c0af853d0dd20e42323c571039640dc19486471cde37dc71f86fd0cea124c0b284f32802353c474873b10e212b41b187351cc9191e34a857103960ca419c87991c762a1c53093eb1a960a8c39d825511821626aac894d0b890be6041887d0b1103f61948571039640dc07e87af05f2191c3d8870510aa05f43ff8335112d215644e99731a7d1ec611f87651ab23a647028729066a41b40fa86750f61191e19483390ace516c47a93b520da0dc4c6186d70d921ffc69c837b2a510be619482f906521a4419c86470e0a29841fe8d2f0cea5464a2c815f078e14f408d860f0c5240d46a4464786721a44390823f1c7235040fa942b107a527ca4e88fd0c8e135207ec23f065215fc39685ef10aa218c43a80fd11c64f5c8368c371b0209c469f48759ab2381474983350e0605f2431c3290672516c47a93b50f5a41b41b898c301fa34c436487fe90ab08fc194885505f3353c17c8e3e90ab0ca442a8a611a5e35241388c2c90ab350462a8e3710971c0c19747358126))) (q (ReplayFast.packedGroup 6 0x5c006812508fa15e40e58f1d0392153c1278b79018207443cc8db51b2e330462195ed04760cac4758271101e3774cc1985c840b15e429f982283a71a642bc84770cfe11f41c088052ca6235a092c017001a11f42bc81cb1e3a171427780bd0392153c12786a101720314060837903a25b540ac8b7907c20e043cc8469024a35846378e770e0a0cba092c32907fa4e4c3b28721040a2984a15981d1c02339c632883d107619d4348832f101e5064462887b0d8e1c0c12e8273079e0f2c265812503a5081619493931aaa34ec61993eb04e2647c1518d7d02be0b2c0f5885683a311f42bc81cb0b8a0e04402836f063507261c3982523ca5a2c2258638817b11f42bc81cb0b8a2adc07e89c3017a0e1c46b83b5085a60c205ec0fd08fa15e40e585c513863c741c086990a9e281435083b52daa60c405e97570729064611e949282cf132c0c884ab07e902f639d82dd127e4f4c03b83df06b102762bc81cb306a031c353809d052e4f4c23f96ce813b15e40e598353052650c2308109040d01de06080c50e760e2c1c282dd114e08140414017801a5a1c0068ab7002d00f61bd85cd093653cc21e8617111e02e411c949d0fe20a2a00bc00d00ee53dc01e809d1bda37349d08dc31986369c00b8d2b0676516c47a944f0179005e0e593371986369c6e182ad0692311411d801703fa0dec05e888f28a22194a4e88fb2b862324134945a802f0a7c51a873b118207244a680172d1636646ef86790b96185a05ed90b1b6d027601e800d00ee027468c8ec71ce23b840e5868702c6100c449949f117e36340e5888f293a2d64c9586d5071e0d2464d86790ce638bc780848731365a2c43e8f07025e2bbc464409d801a4e8404e816302ce02f47258cf31d860f4c19c86190e2e222a05ec16727424cdc390849b017a0f4c201888f111a5144a4e887b11f6516c26a887f0d9e074439d8255137e0ab44608c27129a22ccb458d0a83a33b3c68884c70e9217e20b3c1632742059c7258cf307a618642bf84d882cf1c8405e840328a223eca2d84d5066e03f465740bd99b21fa49e5409da74200347538e5319f6027405e83231c4902f676e811d1ada1c8426a88f5276a23dc43d8339047e0dc436b872129760a343a381f105d6417c091873b11a2133204ece53013a0c9463d409d8e42135447a93b511ee21ec47c949d01260ce411f942b06e235b436b898f0b9e183cb558ed8807b003403b94f7007a027405e8dcf1b8a36a46f595c70dfa51444768b0b188d02f605e82670e42126c2b187991b4a3304ae38829111e5144432949d11da072c343941b1bba059c6cb84872d1607f43ea818f919209a4ae14167ab8e223c1e986752ade1b14a148c42817b1e646e5409d8652027405e816302ce33d47268ec50d260f4c37e818f1d7607443ff82511c21074636986cb0daa074429142518dfa121cb458ec10b9a516433b8c7282cf0ca40b395c70ac2223ca28949d117a094464c871b0dfa55bc62984872d1632541bd96ab0e922392128c3292b8e5144476941b117a073a0b3ce6f0e361bf40b388c318bd059e66d823f0396126c0b188eb11c6128c40788890546147c2a9834918be0a342f082572e72190a05ec09d00ee53dc76f86fd017a230c63e40bd9caa33f4349823f1dbe1bf475488eb11d2238c2908865293a35bc05e8ed704a2154c0b38e190cea0f24c468edb0d2a1cec30e968b0c0a11942e8416790f61c6c24381672d161b5c76d837b0ff509467548edf1caa33f411f869311d61bf42908d6f017a3b5c47188e904a2386433a83c9311a162476d425190f6072c7548edf0e36395424381672d16171436b8edb09de01ec1bd838931fd059e243968b1db6583cae940bda93a2c042e580bd0e8a3b6c70c86950e76005c0dd82ad03910276194809d02c6059c2b287770f324fd4a288311117a30920b3c4ff06521c842b187992796335a04ec077013a059c3cc8ea482cf059c3cc8cf882cf159c39083290672135447a93b506e21b243d68799118631e204ec7991ca100f60068077007a059c6e78dc51b52571c447945111da02741958c46813b28eca0d8de10bd601c42598c4706b6077c04e8d9a82cf00f403b81671b76367465b80fd1a3e1c8c19d8829092a36aa0b3c03d00ee1c840e580fd02ce094424d95c71052223ca28885f101e23b41358299197a1c0c58586dc8533267c2f584b318360d6c6598677121509ae19d86871392506c6928071096630ac0ef8af11a3509466908cb90676516c47a87ad187657b46d641678e420f546cf8cb51a3a126c2b1833b0f1623e447a9419293a513ca87851d1b1e192c24385c903fa07d4a58981904d500f603b832902ce09447268ea902c603f46b282a5007a39ea128c251065203f414c81630ac2100c9fa9451117a30dc8368c2885330ca41af8d6e84a3395466d816304a222fc07e8d4e84a3058c194883f293e514447786cd1c7d059e07e832900ee09441b08167065208fc19c830b0b92228c14c8565158a39cc6ad84b30e0a0a94c348ea286c3334c7208e311a8608fc19c8705092a0ff4275425186521c84128856705320d84201889128a222f4241436192723294cb98cde85331a3c194823f06724f2c26a88f911ea4ed43d6906d3186278c3a28d35283612cc6b44251865210ac19c88911a8a65cc719416799da) (q (ReplayFast.packedGroup 6 0xa4e2a3940681b7275c11494e701b60a4c41187db148a1d821d2c3a52ea90a261448c008a43149c2a5451f8ee214a4b63451d80060d6cc10983b13a913fe34b867f01da610c35e44eb89d60b6416b90b523da05ec8fc44eb89d60b6c87a929502f6496a27eccad194613dc65344eba3fa42dc0bd91f089bf1e6c73644d9ae5a3c547df818b1ec51336b7a8fd0878b4d2c1e293488997460c132930c894b0d24b638c00873b0e741d39068810f205c4a280872199128e93c911d02fe4752248d155212e05fc89f43c58e9a0f1223fc67f31b911e64c38e2e84f708bc13d821088ef470c930817f21fd11ce7e68fab02f63ca21c2c54b027909fe1c2827e8017401c7a5901d1fde002c7c44267832a139a0b8c90d02e200ba12ac26704a911a61c58a310491043e22f87a48123043c048445f93961e743cf877a88bb4434939817f239d0dfe397870906fe00643ad4443a63e49c497e894522d90e061c089a324420b6c97343898712165221ec55f0ab2394221cc9bb1361106e14f841a84df1a441374433a44e45cc98e92ef00164c120c2c185226510b63a68f508857140ca76441f803253b220dc04b0bda25ba206c217108e65bcc8b848f0d7d100e6c68d8b0f3e35e21fcd2cd260e094c88f43f58a32139218dc31b30810f8e040848e87bf195c80c42998d2a0a64acc42d385a609221c5c3df071634521efc79d0f3e34621eacc870f3232121e7d11d260a094c96543cb9dbe155c7374395ad2a51049dc839183da65ac7de438b8f36345a1c4c59f0b2e10e21c3c4870a9d0e161c281830316465a1c2d0a1030243121c0c9a305b20b5c9024361806e00d4969435faa920a521acc999142e48721aacd190d9e330a18dc70b082a27641148945102e021c8674311a62e49c40c1910a861755eca5442dda3fe42f40bd91f4854746348dd82e123910a6639c996f31561894074426784c2099a10ec21d04524b8a0bcc17921a9090688a824124ed0a5e98b91cd030249c2145d30722ea4c7c914800b25e109ce93d92a902f6447a0bcc179213e05ec8ca4179830a05e48614271808601048a2426b9f463efa133c26522c1059e8b8816724450966974934104d245c212bc2bb0941095696c9166848305fc8e94239807617a400b415382a65932104c59b0b424cc2103cd3b08ce352a102c72508650746a52958883930eccba641b788ba18bc763418f90fa0d0a0bec0ab0bcd059e980800b25d104968e6929f030a442a05ac6990896479405a40cb86f6063a062c4870cfe107a05ec0172226003204ec1f525d501de11e985d101622249eb9394802f573c0068017081a049403b8017001a37b405e984b1b32031c6e187210af2072cc148c453286057c05581230212032c31b8b79018a36dc1bc846508f20274249825d00fa207426f8345051a600c191823930ba2034408887b0fda21840b340cb946a3734250849b0ac62164c8487f6817b049403b800d002e15e405e8473039102f60e58ded19861a442bc80cb03fa11f405e85c31a5631142a7833b03ea08ec12786a101720de413988192805032e6db8d990396370c24987210ece15e434f847d2d16170c2e28ddf0a9e13bc3838b4707c2095433882a31ad614540ef8159059503063908563119901de0068077081a005a03bc017001a030403b40c58c6e0e2c027982912c6090410440c188fa031c2bc946716f20f7c1f181cb305212845104077801a005c23e81d1024a030403b825103a606dc0b186cf0d2205f43e685fc80ef00340e580c103a2003400b81250af201dc2e184a90a9d01de2bc83810d3e15e4103985700ee54b2060c1d1001a005c0928259039606dc36781d307c21dc42bc838101821cfc12786a1040a0314afb85c5120a0bd4458802d04d6215a060c1b701961b3c0e983e10af20e0434f96cf08b20314060838b070a095c014826712f257dc2e2968b09de5d4c1388b570af25b3c13593cd09221bdc321867084e335fc08e8efc84d702e4348815f0cfa52ec191828d13e60c42133c53f2d52541c20d4259801a072c006801703a23ddc2bc825913860f842bc86990d4235ac4589757306109661f083810d3e1cecaac96cf08b204bc062838b0eba095a0e8c00d002e11f40e841d3a74a1dea0e8c00d002e07440e585790b86074c2a741d1801a072c00b800d04b201e40e84259801a005c2bc85c507c20e0412c88b684bb06c44b881ae84af258c42b425584aa56a434f872d315616dc48f863f2ebd09561f081cb0d3e1cb4c55857908be171422c80c1116e0e2c313811b0c0e07fc389425184aa3b72103c2071a3202f43674207840e08fc05e825504ae3b1c6c6877b04a20c5212bc11d02f909565928ee084a320fca2881630a4a0d54717417d9ac636346578d6d067205f2103cec31e12345476e887f02fb058c4294125801a005c206800d002e04940be8dc51b72124c382869908fa15e40e58f1d0b8a311c0e484ef140a44f433b95ed1b36153c47588e901562de44078871198a12b411d836304ba09446f0417d824a005c006869908fa15e40e580bd0b8a3c740e48a050a9e093c5bc80c103a205f430086750652081c37e940111d6203c12a848315ee52ea12ac32904aa0a94cb9836718d109561948675280223ac4078c371ab208f422193b304a319ecc2942079b163a744e59972824b) (ReplayFast.packedGroup 6 0x20dc1f14087895e0a2c27e89990a49014e495808726c500fe0e38697007e0f7c35e80950cfe153418d403f81da152c18d40158012067c00a800906820cb41998093007e0b0416180530a421be4048850f022a071c0e1803b033a06d42a985290aa219fcb2397d7013e00ac00e81b714a612dc1e780f30d7e1074316979281e719fc2328485091216a417c889b11321cfc43887ad037a5044af6887f1e11014e0e3803b033a292c0798591130257f449581b714a6110c1fc80870b4213e427b84f5060220bc41987c9020e014c22284cb13f2460a029c97d00a60b3a083c27d014a4402043d185010e4c3a079c585020e036e1ed8390812315bc2c8403f80120d045258015007e071c0e1803b033a0cb41998551013e02441ae978f0616205435f80250d2a409417580dd08be4bbc91382db2639027e30a80998f3613ea048c4b7036e13c42518477092209940438469043208741d0804d091100fe0048341065a0ccc01f8591130257f418d403f9496071c01d831b096e06dcafe957b061613c4089810f26c500560cc80098012024401f801506661dc42a586650cb6026402581510692101c150945e81333f4c7d7817b145a3cba00ac03f0122002416182c101320ccc00a81c90126148437c83490a425b4414e80db07aa06a433f809f2fbd036e15096d132921644a02973901b607740d440db91c209ec175401580120d2401f8091002a5ae42c7867f053a63dc34b871d144900560488009007e02641968333002a112c0b0401586920a7400a9949021e09ca00ad6d1007600542c883db0949027e34a8a1b0e7d00fe0488333007e194c32d87710a9a3f4c7d7817b324e3cba01fc3330aa20ccc196809900120b0c04883493092613c01f96b92946163c01d98f70d2e0a7438e93fb035213acbef86b30d620afc2d382070e964afa01fd94101260a7404f8273021e0b44ca4803b0b22294c06d81a702a200fc43e8d7508820f0c60040db83520b74224845108a6010c60082bf0d62108c2d3839f06c2439405280da813f16042c2803b013e195432e97df02c1028e355863a813f14ec37487b7020a23c4600409180120264196833301e6027c04883492f321dbc0ae409f8012040c19680f30b0e05dc04f858d094211840d180990122163c0d282c30666273c01d876f0692528cb638399132230044be842302b226f428b87a912fe27bc1cd80db06b2028a079c009065a026419980f303460d2414482ef2f320ef2203c29f09110ef682783b1853a043a144d799069227b40aec1030cfe05740bb99550d5a60e20aec5332d8e11fa079c33300120cb40d282c3058202644e781a306920a7407982ef021e413a079c349053a273cc108103012605740bb809f007e1644ca484cf094a1e94079403f86925b1c2c595dd007600fc252415d86920a744e781a30a661604b63803b1322129421181590a2e00fc3d4897f073625f406d82d1021e028a06dc80701b64a7c6f191fe81b7281c2d397552659028e9af85a725510026199800901461dbc2c3858d09fe153405b97e902b902462c685870ede024cc109507307602443c6840702b9028e0048099065a0ccc05183492faa6124a84802514360a7414f8413082e112c0d4835d0076379c2a594050d565f8c16582ad021e1d0a051c00908960cb419983492faa6124a84829d053e06a4ca08289077a036cca4812f0762028a1dec5810076379c60042898d5a11d424484110262028a0aec2890075044e15682cb07b614eca0286e90d2a044c82f40db821e2212004c333001207240048099065a0ccc06d8573328213842a68349053a043cca4815d025e164443e91e1077a235a270c0db0ae6002404c832d06661dc4293858100760d2414e829f0a3e26a4234845f0b4e0ab447082cb314a05e41758269034e2c0a06dc0db00110576ca482ef2da21642004c099071a06940d180090b0e16342c7832d071a002440d86eb0d2e1284230876f06920b2c14f81ef0cf619accaa882b003a626c287815d10f9002619994e7065a0494004829d053e137608784a7855a0bac9cd873b314a0b2a201ca3f017f1e7405f427781261bac156964c81b70cccbcc40998cce195c32f8099308603b41ef4099865a0ccc06d83492f3209dc04c43d589c21c7213bc3d504ee0586b9c81a8813315cc14e809905961bac156881b021d026614e9941012607640b0809903520ee409781c9021d0ee6150865f0cae21f431686b7077264fa1eac5850a9507262c3854a81e7092409a941307aa28c43cc86770dfa2974a8c40dd88061e6c3ce8d8881b7197c3338657065a036c2c3858d0b1e0d2413b95e30f221bac06e871d124606a206ec65f0cce195c1c682cb2f920a740b040db865a0ccc04980db058203cc1a49941053a0a7c06e8273021e652401d8c012e7219a432f8657035202640e440dd8cbe199c32b8159099e03720e4c1a932821124be584a70b2103ce06d82c10cd2197c3338657065a024cbe481a3020665542c085850a6200ec37c8349149a0bac39f8547180203cc35a860909ba07222a3c159133a25fc3044525a17a1e848a440db8cbe199c32b832d06660e34be481a50346539c06d829d149a0bac08740db824a002639394e713ae099406d82290012205a13ac161138e092a0edc667045e5b9413a81db11c20842291c79f1bd5))))) (q (q (q (ReplayFast.packedGroup 6 0x21433086f304f90216042811281db5d147e040d380263f7a007c0d3242a034c1a080d31c3e01fc009800901f2000c01b835b0ba603b40f286ed014e053400797110492301c74480110b4a420c1138fe481db03e40f280a7056a034c0078e1f00fe004c0048003006e0a7c14e8d090fa607dc400813b02aa0144a4380ec83ef004c00185d52e2206e46068be12e0e12acb0941e5a08e03e606986f5063e034c00986b5220e01fc00483412df606e2069d5cf068601fc00980090dce19643c881f705ed01fe2c9807f0b7616dc2d682210d6a034c245887d1c3e0534b8881510d6a004c00180370baa014407c96f703ca49ac00780071fd23af4c5c961281bf1d244a940d3844201fc35a86511fb2225400785b7044616b432c96ad0b76164cc248e1f040e1964373879705ee004c001835b0ba60a7406f97110fa6086c74780d31d110886ae7801300fe088432886590d72122c126807d0b5a06ec33086f30a9e09f6b12853c844301fc00986590dea194424586b90c8a093210dc5df0f12400203fc07f0ca21964009821b220e1ada10dc07f0cb21944b2041c18f320bda069c003006e00440e0407fa506072c03f893500e501fe00982bf1de603acbeb807f02d501ce2e285710a9d004e778821b002616f4039401384fa000c1ad89d50026012477883d901a608844998929124a119c83b4283864e0d9a13ec21b1de216e4039c01301a61b9c32c89332b9e1e4414189488027086c13e8ef102b603c437386df00e6004a141c79b05ed0886281822084fb3bc410d86e70dbe3bcc11b87588443086c06986590b6654ac482828281e7404c7fe82631ead03b615a822101da3ee40798fb2844309f411582211fd509f6817821f2005086e10d921504f9051600180371fa20514814427d8696086e1a4821b1de21b9c36f827d05a6277a141c6610de614d4380908484fb1b9c36f875904360a0c1a480d30d6a0bfc13e42839de20d2428582d484f7000c2e9827a84373bc400c86e70dbe0b740ac977b0242008c10d950906163bc4001835b0cc21bcc32885ab0b6e14f414140198a06006210dc2dd1de20b0c10d81592e7203b4028977b01a61b9c2ea85d70dbe22c4b8b82ef061727ac28842ef8baa175c4588003006e1b9c32c86610de6164c2d585b706fa241429e89970e023f5a16ec6e70dbe0afc169834885ab034c00185d30a1a09ec43e4047937e2cec1d589fa801f011c00787e084fb000c2e9992317b509ee49b892d06c62492111c39d0005086e13e8fbb04463f820a6c14d0fae3f32023c04700823d3a103cf6f2e81034e06986f5040e561c37386df0eb2005421f420781a63bc413d80190dce1b7c52c875881a7081c37386df05a60d2c77880d302b2081c1df827b00321442069c0d309b2081cc1d821a85a71ad43ac40d381a6133428e813c81a7573c16982d50bbe09ec103854b0cb254ac17b8ef104f6006433086df007601742ae855f0092034c53842d5ab9e0b4c4dc827b2f310b4e1ae8206843b421483b859d1fa1081e7fc82bf1de209ec001835b0cc2194410e841d05a60dfc00c8551040e26ca169cef1057e05641e1827b0a210876778815907861b9c32c86510dbe005410e42cfabee0f6215fc6590dea19441658e1f0d790a6611a82c685131b9c379886a85071074135414d829e05347dc427d9f76401213dcef10a0609ce2c980bc84d7573c2a7421d93a21af210dc5ff2e623e7c0c08f62842f3e8c1358f1503063e7a107c5930aee005a103c6e70dbe5dec3ad41ff9f5a3cb40bf8f7080ef0c9403b41dd849201843de4015803a00520e4c4010a2d06f69cd80bb05d61cecc8141618bee2b5a0aec8770cf6024c43b80bb27360bac39d8382827f0b4c09f879f0f362d4209fcb590f3a2d2204fc0090689002e041996f04250026005819d0666002433186510016066409f83410dce4e6c37a83210cb2206c68486bd05061bb407c80bd021e027c824413f8682044e32c86f50ca20b2c7a486b8820f01b4035824c81e73ed47ba8051000600dcb8b87bb1012469c10d40ed81da3ee40a08f7481db04fc0a58f8280170ccc004800b0b0203cc0d180ec81e7002c2c580090dce196437986f50ca20d2470f82cb01e61bb407c40f38d6e441c16a84e881db5ce41c2400b80121bd400583491da6387c043c71d0595002e00486e71036002c01d8591065a0ccc37a939b0692387c14e82cb010e06a4225850f08e616940878fc0810f17642eb896302de0056034812080170ccc00485850016068c1c28f330e39002e2c2803b00121b9c40d832d0666196437a865127360d2470f829d0596002c88886b680171ad423a87f32e2215344e5904c8013002400a83410ede1b94333865b0ca61dcc3b686b90d7a0f04078819d2736067c0e18287103e043c0054053993202ac71640158012067c00a403facc6271c1074015802a5ae40048333065a0d0400a9949007e014c048819d0332043c50d828a80a7024410a82170052591c0f4403f838e070c14c996f0e721a54c5582f901065b6433f81ff08190056004819f001200541a083330332067401d85870b1e071c525803f05861e8ca5186970122021c35f83df0d7a5a7404a867f0a9a27842d08052810f528c34b80ed0a96021c048d6d90901021e029892b0886053c3a68301105e1f24043969d042a) (q (ReplayFast.packedGroup 6 0x12cc3dc96bb17ba2df45ef85cb0cde0ce4348871f0f1623e41c78579178d041e33f96ba81f71bf43828e9c81f30cdc3fe40f786520cac62140f58b2615dc05e40f3804e00b41f2885681c30cb43c340df8f322f82069c6770cea2d82061c2bb02e102be6f48325192d029e15682f081331d4478340899b463952042c59328ba02f203fc57b0b8901f65d883391711018e38b872117dd01764ae853c80b31b8c42840518856107a022c1cb083500de18181d2802761842264011839a1e3a007c70500b1001e0e5896e8007158447240018026000c0368069000214640538003800e000c00886590ca21adc35c83bf053e221a003c00f0002000c008815b00261b9c37a80d3220e0f0c4bf881f03c61e1440d883922fa003c009810f2099000e00780010022000c1ad86610ca2001c2109581006e07e4007907f00063dc4255908906b6004c32c85d30bb220dcb8f87491c2a3a3a01bc00306b6003c21089d500261b9c35a8ddb12ca078c8be881b01c203cc2344007801e41fc0018037000e4224022973900a23e54021814720510116007805d1e5a41fc0018f710956422400987493039001e007907f0002004c3738651000e3dc4b9c98e910361e149cd82f70fb2026437386f30512139a003c00f00ba3cb4009800320fe0e9c0a4800707e241dc35a8db31bb6404c10c823501ae0112003c00f20fe000c255805d1e5a004400986e70de637ec5db8a49031605fc81d8fad0012099a000c00f00060d6c000908900c6001c24389d480c7004432c86510b7a1ada003c0030752164c008800f20fe017479680632c8e040407a8f9500fa0fc483b85b50186001c3a4811680fb003c008972f1f5a004c001835b0ba6041c0c1903b05865c7470a8e2080c7003c83f80110026000c37386610de63dc4255807f07e241dc2da847d0f2614d484297bd01bd0006007800306b6018c03e89d50001018e00980110b7a0212000c5930022003c001907f074e0174796807d20ee0fc406c847110d2219c42487c500c600040578f7101125cbc7d64063801e0174796800320fe0e9c008803700c6591cb9781011f5a3e540c197e520760b0c81482251fcd018e0078f2d20fe000c7b881ff095605240c5806280fb004c008800f0dce198437985b508fa1e4c29a90852f7a03e44a94063801e1b7c00985d50ba659cc2c985d71bfe37f47008e030dfe19bca0088eb293a018c1bc97911cfe15d417b4063801e41fc008800320d60d341b2819503e50176afe8011802201a4036805d002614640534045801e3ff40229013000600dca5988271fba57dc0794011801e3f4400880fb00ba004c001835b0a1e5dccac784b900c603dc04183bf13aa017400985d50ba6003cac7814d2112077410e9077000601f4089856906c6119c1f88bcf059e3cb207bc003001e053484483a9006e17542ec813b02b205547b890291f2a03dc11584b505a20b6c1098ffc80fb017400985d50ba6003cac7814d21120774bb9813d00fa044cbce821c827b004c00185d317820d8c603411380260174bb9800f1fa201f4bbd811280c7003c07d805d0026563c0a690891fa20044001835b0baa175c09e83eb13aa1224242896502760e4c814906b0456018a09ec0fb028a017400985d50ba6003cac7814d21120774bb98fd1027a01f4bce977b022608720a2c00f01f60174009958f029a42242ea85d300060ea474a8e8f0c26004c557800f1fa200440a2414d8026403209ec5d30baa5c52089c00f0026002440141078ad2004c5e040fb801e01740098977049203e6007907f0e9a40a2053c0fb0026041c027804d0096003c2ea90891ffa41ac0f9816080bb196402e80a70dce16c43cb82f7001e06aa053d04700ba004c042c6590ca2441c35e407f8026174c2ea972080fb003c09e96230999017600785c10b8e029c2c980030af215dc05e805d2e7201447e8907f205207cc216405d801e000c2ea906b20fe3dc42558842801f4a0c02e8013001e1b9c32c8791027d017602e800f00da004c2dd816a80bb003c034806d0026017428c800f002601f402e807f0ca21b7c3be8009010901f6007805d00fa01fe0098107009e013402586e70de6174c2ea8c8311aa001c56e8acb15a22b5c308908b234d01f602e80f9001e006c03e973700fd03e60078013129203b64a1879f126501fe02e800f00d2019c035806d0026198c37a8009042e0c6403f408581f6004c083804f0096174c2ea892f128624dc49d86110a2501fe295843480fb004c0078107208d0176007806900ce006c035806d00ba15142a08015016209ec26c89b9066210d202ec013001e013c02586e70cb21bcc02e8c8300fa16dc003879715ba0704571407d801e017437986e7190601a403680132a090176009800f00da16b40b5400f80fa0214007807f0ca21b7c08980f901da055c02e877d0a9a101c82340f980fa0d04076c07d022603e4007807f00261b9c32c87972e22092414e8ed301da1e144e5411381f201f4007807f00261b9c32c86610de61bd432886df0d6a412c3cb83b709c61164089877d00ba1e1414e8d0901424144176810e822701f435a800f0026412c1db86e701f21bcc271807f06825cac006407da50601f207cc085001e01fc00986e70de6143cb9e83b52e7213b203ececd00fe152c00986590ca21af46d9807d001e) (ReplayFast.packedGroup 6 0x3ac497893b1252254436b81e682cb2e7460b8bf117a6150c60740eb929224bc49d8937125a24a4381816480c7018c2e3405b80b6450c2559382818b03ac0e6998f090e11b411180c500d201ac036911881d7663c243846d044603142e3850d0a1603ac035911881d7663c24382230b8e142c23680c50cfe106407588b704665f841b980272a11088e3af84870cfe1adccc785030a1a142c2d585b90d820a7c02480212232592c1b997f104b9088600885c0841b08bc1064061849201840ff421d809653d210dc58d001907fe0ff8e8d2d7200320ffc78303fe1dd451f800d0ec6024c39787590eb618cc314801902921a920ffd5cf1d1506963b587808347068c2c980bd1771068e0d195cf1c1e38242c181fe83472ee4ae78e0f1c0e08740d18d91034a3124054c32927ea08f445e831328a202a20d2ce071c12154c2ac87951c21068eae7854d1c0e2ee47048e0f10f20cb4157959104ae3324624832b03464d342ac821b1c21068e0d181a5037a210412c421d9772057c0b188791b21086eae78e0f1c121e7c7c78e0c83ff1e6c708418f8012014a0b3c2ad2bce263c467831682cb173439287cb2d5504460b28b64819b160c5fb4045808a2e340668b830f365a3a07bc507003214240c74045b1ee01145ba96b916fe1ca45bb82a5019a2e0c3b5966b05722decad885871702126c6208b850b96533444698e516f901160228b88819b5a24b4796b301fa2ddc5ba968f2cd60cbc5ad40ad8282044417e40899bd21e746f640778a9a12ba029c21d068a0664aca819d01ea033402695cf01ee0a3414e820b015a084c1c0805313ea27344ad89fb11aa01dc2c685810b161e6404440ad868a0334ae781992b2a02b451a895f0656014a07bc0f5068a0334ae7821d033256540cf80f70b0e04fa07bc04d0502153425789ab133e07fc4df40cd82ce0d14afe821d033256540ce80f52b9e033423d8343053a057405780f70436088c27b8221218a0c1c3cf810f2d72370a110c183044249c2111d109030649ba07bc0af01ea11ec3a6879f0446433488e80f72175088e0c1927925120886227810e81ef0c1c16c8d2a815f03dc05740cd82ce014e1a2819d033e09c4ae795fd043a066407a8343051a0a740ae80530a9a45c49a58311222a03341e28031028e1ad49a74053868a57f410e81992b2a067407a85530b02161c01d8a53021e06dc06e838b221e488499f9315098213dc16d823b27d2014a10dd105030649a20b3c34502b657f410e81992b2a06740cf80f52b9e071c10d83c30c5a25fc40f823710ee16342c082810a9a0c44257828b02ce0d5419584828437087407a958f01260d1407483bb327e1a9410d81ef058e598437880ca843b0d140cc9595033a03d40498343053e085c3ac875f0c6a1cbcb3085e50bd607bc10dc0292c8d085e1a1829d053e0a340e381c32cb23e3cb538631087e1884314881f003e07bc1638059015a084c1c08fff008d084e194832513190836b31861a840f15e4b1341ff8652058c93b41f981261cbcace87590a120dba03fc40b07fe01fa0fbc4bf097a4caa0f9c5010a0a21f20f4c1552dae14543d983c308d907962d5801083c70a74a3c820d0c9d015e008850d0a16015a098c67b0c5a1ada095c71d0591028ec9a85933292005a039c47d1eed0046ae780630b5a1e54008404596fa2ddc0b28b748023018c2d68073002201145fc853f03ca028c60b89590256123424581e28147305c5e98bc317c611944ac846f17662e7419b80a317e20fec9c083b30262123447340a387921a3ca2d856711f2217c43287dd087630241bd9565181d0116031848700c6164c05e854f0ee216b44ac848d0916011455b852f02e6028c016824b01be52ea0f2c47d00c5004603185ad091a122c00884870a9e0794022c1ad01e65104b9c804502620f9c5118fbc83cb16b4aeb8771156e14bc0b980a3005a092c06f8348814725cc23e848b12c60e4c272973903d217b2044c6fd1ade02246e78cfd0e6a3862008c0630b5a00440518593017a11f4245848d12b2078c26b879917c22ec45cd8705065e28720f1cfb1297663fc097887c8023004403140a3870e018a000c00101450776000827682a700040a94095800202520e9c001148d0706000896883570004b26417180020a120b5c0010809058600087b6829b000422b414980020bd20a2c001280904f600097da822f0004bef411380025b42082c0012db903e6000810481bf0004b6340cb8002593a042c0012ca101fe000866a80fb000437c407380c6121c28d854e80c701cc29f808500c62fe403f95d70a7e2fec03e8bd901fa2ea45fd8705172a0cbc5b4407d8f322fda031c07f010a01ccaeb8063182e2f8c5d9807d0b8a305c609871717c612543dc8b8b067220a42bc8bd280fb125444085c517e22ecc390857917a620a419b95e71739018eaeb808500e6032c06f85c5092a03e43cc87b90aee01f4031857910522f4207ccbb50aa61c142bc8bd52486514447688c316e5037e06f8be48197575c04280730b8a044c08b84b30aee19fcb5d87b9092a1c142a9857901fa284c09e92431052223c07c8865293a2e4c5cc80cb16e904f65d18b9116f62f3c152990109a9045e5da867f09661ee4b5d8c0b134a2e34608866f047e1a342bb876917e615e430b8bd48227154c5f28ba50cfe))) (q (ReplayFast.packedGroup 6 0x2fbc5f48021034619d41138bc907921a3c0078beb10625fc42f580710c522d9c0228b932ac2598c193998d034a17345f6400f974e573c5f8879917de1e6c5f4822717921a3c01081a3079219d40418057001e18840fc846504262f5a007cba72b9e2fc43cc8bef0f362fa401081a3044e2f241e486750106015c5f68689001e2f5c10984650ae2170a109c76b042608f45b3400f8b96573c5f8879917de1e6c5f48227179200840d1878317ce1c045eb86890e3e19d4306800f060a2332113c02103462fc4041805708fa170c5b385530ada0c9c5eb834717cd088e3cf95cf17e108862dd8010843739bc3cf8e70837b16bc0de42178aee0612109c5cb06c60fcc3e1420b845a0baa101c73d0381014624f80510aa2529a0fcc0830d7e171c150829f007907de39b905e83e71a5431282032b3107962828501005e52ea0f0d5cf023d07361508066820f055403540038006041a0dec00303c906160018220827f000c16640f7800603da098c00303f10476001813081fb000c0f940578006015a008c00300210176001805c81e7000c07940c38006030a076c003148103a600183b8819f000c203400b8006002a059c00301d102a600182f8814f000c0f0409d80061222041c003039901b6001843e80d7000c4004069800608da033c00306dd014600186a2809f000c4bd40078006001a026c00312c5012e00189548093000c48a404780060a6a01ec003116d00be001887c803f000c017401d8006020a00dcf8f00121e5200ac1630151000e00181cb0035000e001801d0eea04fc01e801f017a569c00a80192f6a012200fc04b008e01340278051003d013600e80030eea04fc01e8003003a013402580a700ce0cac1c08ffe80cf000c00e879b1325013e001801d0eea04fa023c01b008e066443c801d00061dd400a813f009300f400d804b042e18d2023c03d003606640048047009214a4a20801f8036007c035806d002a22ec02c875f019e0b2a024c01d0eea152a023c01b068203f4001801d009a012425794e28037650400d806700d201ac03695d7086900de34c83e108c5006e0238593007a02f40238037003665040af801d007a013c02583fb2d22127c276873d013a296c55889f50cea05d43828499145d011e01e801b003a1e640238249147200ea01bc03d01ea00da04ec01d0f32006a01bc03d006e160401d4037808e006ec1a801b000600dc533803d013a2c6cca08067009e01b4295809f0b02161422a8ae71526123c1138b40803700f4001803714ce006c03380b3003a02743ba804d00961534c1a809f1326029c05589ff223e42f417090fa806f00f40018dbf1526027458d994102be00dc580957728a223b400e89932bda2afa01bc00307b6650404e8dbf152600dca538ae702ea28ec01e804f009a60d404f80fd08aa029c4e28b4113fe467419a837b25d500de58d803d0a56005455f803715ce37542ad80ed09e25f4495c818523cd027601e8049009603d40d840478f360072001d8f71f1e5a1c3ca869d003a00f4004858d0446657c10d809d0b06000c023822f03fa285450588c71431011e01e804b065207da01bc069009e012c03685810d5e0fd200ed5cf006e011c00e809da8fa00f443c857b0332027a00ec067003602c40248037048626fc027801f00962d643488879329a0cb40af8afd037a27ec19d801d046a0c243e68ae2803b00f4034804d003a43d4973818b024246f2023c03700d2007409097b4806f00f402780fd013a1d04ae78455122228d44df8b3b047e263410980a71f1e27ec11a94cf006e011c5ac97ed04760b94148828f107a0504180949d10661a0444188de813b573c00e801b013a05dc2c18b590416047204ed5cf01fa26fc51a803d003e012cca096c50396002402981bd1b7e27ec08e8a8d066a02745ac424d87d2037a08ec9fb146a04745a4424ba6b648ac25f936480071a74caf8002847728d431e8b3a814f1cc40534235937e2cec0fa89fa813b03f44df804f009a1a74b5c98f716762b8c4fd837b013908ce2b0849b098d029e026804b014d08be0fe89c903ea267a001c00313e9089e1bd846726fd000e38c89dd13a627c44f389e306f613dc00140fd809a0124ca240ed963612e4034804f009201b428888db157d00f601e95cf129100f607689511466072cc1a8553046615dc2bc8571125e24a4498803d045e03f44a1403d81da2544027803d044e24ea01ec91d01da25442a189190d3600f43dc8924807b1a3c3b28675007908ce49980ed0f362542117c0ed0f322542113c4550f32250a076c6971f1e526c0764223b1ee1a5c34e804900d60a74aa3421d8d0625820fbca010701079e43981ac820f024c4a3807c81d74da497d82612625031621180190bc901d600c851880c70f0440f405b83ee486a01cc6b50b8d008601080c50c6218ccbe080390a1a1d4c3aa805b13a252ea01cc48700b600e4031405b8036019c058402181fa03143148487020e5f04324853f01d61ee47c78075039a031431486492f82121c08380fd0a7e03ac3dc8f8f00ea16bc2c980211b7e0874bc980bd043a005402780490e0224b402d892880eb121c03185c51b7e03d4496891d127624c4494895100ea0112075c0c50c521924243810709de140c3a985b90b561e4c21b82730a7e5f04a7b80c50c52183c243810700ae) (q (ReplayFast.packedGroup 6 0xac01188b93136093408e406b853e0d040718157015a00ba034c0dd1aee25ac6bc405580aa055c070405581260d0415d9575055e0b1c074971e80a70a74057834100aa03bc037815705a20834061806b0ede5ae411c87950d2e1c7402980950702033c1a8899b00d216843a7818324de47cc16c9278815f0354037815701660d04056406b80aa01bc04980c706820b44106806b01b202bcb9c838081b3072c04980c705a201ac20140d5868201bc0ab809309a61bc437580f880d75ad403540c3ae5e01ba02ad5cf0396015407b806f02ae0b441a0829f005e01ac07680ad839a1d7c1dd85eb010901ae0378157005e0a7407781cb05a20d0443c82bb02da030c0ba80ad032a245c1b4854d01950126024806b0ebd0156a5181cb068203dcb5c80ff001e047c386805480df072c1a0806f0332035407b80d9294656b4b5c95b1023e003a06cc0d506821e1c08040d580de06640ca80d905a2072c1a082c90f0e265407180d50dd65f5409483810f260ec40c590f5216e0b6c882406f83960d04037812701260b144ca80b3025227f4bff85512bfa1c2a094d3ef0d49049e0e580f701c20404a5196b9001e3e3c08fd95f023e160c3cf8bf7053a30345e886850089047eae7995f181e2f4c14e8583008a1a145fc410186821f040e580f705a2038c076c11f0f36241a037c06f01b20b440e5834105921e1c4ca80e301aa1bac05981010702067407687930efe0ec2080c787058a024c0c0810104fe496414b89fd05c20d74afe93ef06da47bc936847b00d20674104410181260b6416b91ed24ba067407681b881ff56b40cc95ea8133026478140e3868218d403489b480ab1cac02a80690eb1036607f80e301b2072c1a0810101fe01be1a0806e820306740ca809301da06e414b82d7237d03fe1a080d9032a072c0ce809301da06e48eb40e385a203561a080d481b30d0406682d101ab0a7410640cd854603348de82db231d033616c82d72315032e1ac80fe812b55ec04a40c7868251ca056d7ad13050216352812100525c7c0d240438e520b9201dc44b002700ec009924f02fe0624938814b0586495411282c1219e03547d7804305f620cca4287f5037e164c93d80ad251a069c00491f52cb2049c17984f525120584062808524fe0ea494740ad8b26493c7d785530b3216740d69289250e04040a88149019a5faa021c03b02fe49c493d82d92e7247d2009c03b02fe5ce493d91f500260b649384013819605fc0ab80e30396024c0cf80ad00764a34b9c927123ea010c86780310282031c26284bd25024a2400989850bca4a1c10c927f01b20e92063d1f5028249ec093812d05d64e6c3d1873b0fbe028441a80c705f60c741129254819705fc0ab803b1f5e5ce48fa927b012612e4065820324e20b64093c141025a1f7c41a940705f63fd4931812724ba09e41064127844a0b0c92a40138766004c20740ffa5e20d6491482db263d00ee01d817f223e05ec9549739245203fc0c1934105864c7c09382db25e205fcb9c92290282067c9b4821302520d049668225223e4c1c1fc81fe8427413c25c84bd098a02f49b193590b3605241da8603072e111c9af41ff81ae0d7a093c03b02fe447cb9c922903064d0498f814105864b3411280ff121e049a01dc03b031205fc161984f04260894117973903fd084e949817b21e107fe85e817b23fd073e39780190eb5053e00c95a6807705fc0cf8093015a00ea065c6e901f102b63b885370dd2032a01dc19f0336089c3c48879039605fc071803b0b2e072c0498157015a084c885902b243a0c4497e82c305824b14129932f018a053c99393350be21fe201dc03b2d7229720a7c1610786021411d8517133208da056c1cb02ae053c1a081cf01fe0b642d18a45015a1f7c3a68845067a0c1c4db80692695073e11190bc829f024c0ff834305860b04493822f1f2e483c90080d704a608d40a7923b02c203140e783c3010a08ec28b8359046f0bacb5c8c36839f17c42ee81ce846b08bc11b8a17046a0c043a6874b247648fc11dc3c3103d08de17d82359066209414a422f81fe0b640a0890f1489089e89a923d03064d341a0931312ce4cca111c1832445084e1a0831082ff0e34109822306821054c20870b12ce066c0bf4223848227a40c190aa82ff46440bf90bc84274684867818b04820e341a0819b082a61043858a0923e9023e04783dc83ff42f488090cf223e259c88541b9abea152a0d2c2b3058d01d608285bd02b601d2082c3bf020904fe288872f0a3104162de88ba81ef07fc0d28705042604145d580f70aa600342c58bcd17ea490ca2888ed11862daa082c00d03721cbc07b81052b3903de07b800d00c21cbc09f40f781ee2e5c3ca8c05175606940ff8705065e2daa07bc2230492003407b95e684471e5460287990349084e006858104261e546024213834a25ac00685812b6230140068581093e573c35d81751756084c19b8b9701ee64a2109c00d0b02573c24f86bb02ea2eac0ff815f034a647c5b541f980ae170a0d2d5cf1805033626d87310fa101c600780710f3e06e2038cb6f0cee08f403880cd0eca5004362995f10362f4439986170d163032038c23d0cee23accaf858329462f445fb87bf1819003e007807117d2088c5f7400f801e3e3c5f94071801e5a1c5f9400f974e573c5f887990f36) (ReplayFast.packedGroup 6 0x75c116831d00372c640f7400785d204cc0cd802b2db20804003807d0166070434d801b003e0d4cb9c82bd03de18acbf1407d8cb663ca03cc0ad0255012ea3980be8087092421e83ca8083003c2ae8376804f009c03f4035934204e2013c1cb0056071c013803507c2036a01ac1cb033a0654199802700961dc4049853d288214e437485512e72054c17682cb045a502cbff80b2804f06743ca81cb010200341998027005a15aa013c1c3010202b40e5800d033606540ce802b004e059c38e81390596008c2fa978f0502187c0288778804f072c040800d0666065443c832303360674091802b038e294c02981b7047a01f4829917724fa4c24990804101a2022c114882104be098c02192f3012e01e4bc78095004e009434a8399204a084418e935b26da26f496783a326ca00d41fb40798396130c03c40978666066c0ce81cb23ca025a03ec333039606740cd8081001a028403e8097816a153403c40818666065443c8093039604dcb5c81cf0102022612481350dfa01a4a098799054a0a0c64340818126073cb5c81370666065443c83230336067409181cb005602048bb927d26124c84045822914a601a4029856b10420a9411e816304c6094417286770d8609b2040c093039e5ae409b8333032a21e40768093039e5ae4199819b033a071c040807d016d02060e596b90666024c0e7819b033a01e42a6807da3ca01542af85571dc21e7c76f4079832a5ce4385407780560a0400680092b9e071c03a805f01d60e2a03ac281001a01d49e6898100ee014203ac0a100df036c29e4067810201e414c801c80b30eb48b2826122d5014602c855d2c3100be03386be803709140b8813d050d001e15b99388007006c0018593000d000e037802b0002575c01787952b9e014400d8003053a0a7c15080751242041c0d0845b00fa1c9ca7382b113ee10bc3c486db1cb901f600d977b00dd01d6c7f807502c2040cbaf81e680eb1374a73406f80560004aeb802f000600ec0d74051800200acbea844b10f206bc017c20f013d006e000802b003603d404f401b8006000401585c10e1e0182001c0032b9e1344000806100560044003c0fd0179000e028802f0056000400d829d053e0a8400182a70b2a06bc0d68a29017a164c2cd806f020e26a2001c02f02e601fc00385930005001e297877102e60a740158001003610c4017827501be005c003806080a3112cbea802b0002006c0d7402f805e00ac000801b148500be015977b002200bc3b694b4805f00acbbd80110206000400d829d00a2068404b85e10f2a1a6404995cf0a9614b4218807f058201f401783af00ea1ad407381db2fba1824072402f8056004401740518056000400d9739036100be0008060803706f404f4003853a0cb413a801b00020024ae7829f00560184017817700061dc403a402faa120424253816f0a96043ca7340038002143c19695092b9e0a74150802b02ee1dc424f800331fe044ca6840038002143c24f87712b9e055426d802f00060da40284075875e1c3c1ba80de80df00241c4405999fa155467a404dab7609ca01ec5b900ad00e600885c6805b004c000834b010601b40e3875f02622952009c0010692000400986bf0ebe100403a4013800201b41a44005800a4d842cb935c800b16842cd936480033e3c009802b05420a7c01c87632b9e00f402c85510cfe00040a680c502b25e74b7797d72c95000601e80130112021401582a1053e00e4ae780590aa21724002854b07b60c8caeb8093053a1d8c3a0800111ae046c3ac86eb059600b406f8409043a0762016c6eb059626b410a854b0aa219fc0068093051a1adc01685db278607ac1b5989b0826013409f813b02aa262403780af018e2e7c0228c1107562ed2063c439135215cc2a4822b0b4e244c85840af815e05e42b9854905ae031a057c0450f360592037c0cd10de02bc03780c78ae61e6c82240af973e353c21c89a90a9211ac772402d83de00b4012973b2a12592a000c3db053a1d8c35a86290c62000412388d304e9016601582a1053e00e4044800d0026573c3af80590d621ad431481cd0d560ebc465854b015e074c0a281a903b2054416540c38ed6109202dc12300b501263c18048815f06f4bcc405d8dee0172056c6f103b9023e2db822080ff00f41a140498f3a1bea009c013007b00ac1a24013807a0224042829f002601240aa802f02720eec014810b0bd607bc1654049809202b400982a1053e00ac042803901120a74ae7800d00fe023ca738125065a120c06587110ec2411410f89130f3605f4855408f8196240203fc013053e021414e803e809302b400982a1053e00f4015803901121d8c14e867f069e61840248155011e06a42f085910a6210a41ab817331ba09d4356807e811f19fc06481170d5a023a056c03d005627b4c24844b0eae012633f829f005e01241dd98472ddd004e01e802b05420a7c042803901120a7438e8159130a1154beb93fb01965dec38e95cf0352004c037403d80561d7c35a8c0105420a7c01c8089001900e601e801100721d7a044c2a102610216bf882e280df2e7c5cb879b173901ae2b580f680ab086c3ce84de80a702243cd8522805700ac1a08a4f053a5ce40ae402b80aa014c0e5834101de0a7414f95cf00d601a43b7881b0d2e1bac1648157005e160ccaf8121010a)))) (q (q (ReplayFast.packedGroup 6 0x2bc5b74033864e11f434883390f3212e41fe8093005a2fdc0198bc10af2081c25496df304900f63cc803f0e0a15b40108339047e11f412780b9007a2dbc46188eb283216fc137403f8ada2f8423e803d810607e2013d8f70d2e00b401e84b90042526c0388327004e2dba01ed95f003a528c03a837b0d165a1c07b855b005a160c043808109ee126c4c5864d2756119436c882c804302cc05d8021007e030c00780b30e5a07f43988b8f007a2e8c03b82df174900fe059803d174600843988b8f0186003c39681fd0a86011405f8077000220c41a5803f1759008603b8021174219d40598085171e0004061800f017e00f45d1809300ee1d641a586290c422e94191830f03fa0b7ca004021816203dc01080b2818702c407b95bb016502fe05980b1010603da01ec0bf016203dc05980c3007a081a061c0b101ee02cc05f8083007102fe058847d01ed02f60f2821681672ec405880f700ee1e64b438bb4816302cc5d880b101773e3c5da40b38f3e01da058c79b00ed009e0888026806708f433b8033107a23ac1b886c91185011e0238348809353143828049173e0a945f28493298a1c1405880c3318a172c60884c9181502c6a62872d0e6230445cf82a5318902be23e808300ae081a051d5cb010a3b7c42e80a317f500be082802f0391013e2b8804e80d7573c0354099ab9e0262056d5cf0ad50286ae791dc80a7573c0294055ab9e015204bd5cf08f10256ae784268123573c2344069ab9e01a2045d5cf036d0226ae78a5280bf573c02f4087ab9e304a040d5cf17f101e6ae78b7080ef573c5d94075ab9e303a036d5cf1db9018eae78eec80bb573c781405bab9e3c2202cd5cf1e0d0146ae78c84809b573c604404bab9e2f8a024c8e91185010e99483de80830cb403f4035832e00ea013c027185e00d4619804d16b900d6ae78035186e1e6461a403f8646506a01ac0272d0e30ba013d5cf186a1e7c3cd8027186d00563ba8593002a00b403482a504be0c0c087879b0eea03ec1418a52802b63dc01a879f0f361dd40428edf0ad60054ca48555036d005600a8c98806b63dc3cf879b0b26097c3ba8085006a38b41ed856b000601fc1a480090386001c9cd82eb0dd201f429e9625057900d612f808531ee1e7c3cd8c15010a1e7c3cd87750652000c049834914a606d400380ab27360bac38a873b03e201f478285e3057a04540c987eb0fde527447785fb2836183cb228efe804f3e3c61940238b9a1a24019401f97a22f543cc801dab9e2f4a00cc3c101e2007200bc05b2436487c25d9216801b005c005c07f00160064036875e8017072c00580f72d720ccc2b5400bad720c8c0e5802b038e65241968333029e002c013801e801700340e380070396053c0048a2706666524b5c802b0386008c90f922b217e4844529806904a60b5c901800b2419008e00681cb029e002419999492d7200ac011930925fe0b640344023801a071c00381cb029e00245138333065a6524b5c802b038600d4990910d14a6008c1298197258e0b0c22e4035897200d48908a5300d2094c16d92cf25e6002e0eb822d001500d616c8141052500360068027032e057c0e380070396053c0048a2706660cb4ca496b9064600ac0e181b50b2e166c0298a5300d208f4455883f0fda063408a8023005200d4065899b109a10ca01ad663007e563c1e740298502018c4ab40238046043a013c1970396053c199832d32925ae401581c3038e02243d2802381020a02006c1cb001a071c01583232d7265241968333029e007e12481350dfa01a4a098049072a321c52e8191161500360e5814f0012001c0d981c706660cb4ca496b900560e5401d854d1302010c02a879f0aae109a003c1cb005606540cd8027000e0a04006813700fe5ae443c8333029e043a00dd5cf021d00360e1800d015a021c0e1819b0056001c140819d004e006c02c80ad001a072ca6d81f7005202ea00dc01f0082006a00fc00d038602b404381cb033a065400f819b0056001c00681c701760ccc03a401f800e070c37086ef0dd2417c0d5400d8396001c0ca819d004600d400f8041030e003402e86e905d901060ce9630801b00340c38431279a010200fc035004604cc0e5800d033600ac0038281004e06540ce887903ee417c83186e90e76012c00f83d700a20c1c03b825480a31aa492b826922a1007e0ef80f30a7a4f341e383e707b6007c0f58051034601e419c855f1b3901e663989a51b8a393433c81d510b64f3a028c55d0ab626947328e6b1b5239bc6fb8c5f0ce61a34308876b047e61ac24e404b80a24f340258cf50ab6336a025c55d0abe334a01ac035058601fa01ac023000e066c0158281033a009c02c906303ee072c5278029866611a2011c19b0056001c1408027032a06740e581c3038e006c02c804502720434011871d00f202c4199805f10d9006e0ca81c30272042c38e81cb033600ac0038027033a006cac3879510f2024c00682810096272a00dc19510f2070c09c810d0396066c0158007004e06740e38333003656c403a401b8f2a0a0408740078056070c00380350e3a04e40568029059608b400d93fe806b01fc199819510f2070c0ce8007006a009c0cd81cb0056071c0a78081821e07ec00581f3012100d6a9195712d0600d2031c0630741001e003802b05ce01f4b9c82ca80fb) (q (ReplayFast.packedGroup 5 0x49cc0a1803101ae051cb6d8043252100fe01f808900660142021c39b103d00e607a818e801b003401c402b800252ea012c1cb017a003a00cc0670031000e345833f03ea22b445a93b50f6a23ca000c003000200bc0358003005602f4012401581220054029403f8112321a01ec4a704160af201cc00b001d009e0138348806b002403540338f32240a013c0010006009c035402fad720092013d6b900060096020800e8047002c010c1c7039600ac0ad802e803f232c01a401d80ba01643ce80628023074418a400f801e009c00f801101ee02140564011803e009c00e80a100422f945b994c5002223a4a9b401197ca021460a84f30396124ca62870516e621c40088bfb118612b4471835b111262d45ea85791e3a02d48f0826a802321c44278be5010a305427981cb0926531438282d116e619dc11e84b90ed615c481b8bc52b4a1f3c95d84b111d6238c6058ab7008a008c04780112d1601ec60880b70b9a1a340ea88c517aa0fb41f798a303d242e2011c571010a072c78e804f0b865f9c01297cb27a5007e013801d09ae00740138b73004e00840248be4803b009c00e80f7005a02b200ec02d00461c840138021003a1194243801f0d1e159c019879901a62dbc5e08327007a23e401c403d879200845b7823d0ed6203cc2d98910b9630346038093278100ce2b3868f0e42009c010876b00f20784416823d007219e41e488f910ca616cc48843b0b9601d41bc804d0d2a1ceca7d401d804e008c39080210ed6007400f868f0ace00cc03c882d047a19e41e4803911f2616cc4885cb00ea5a2c02640398042135455b804480671a3c3b5879901a62dbc5e08327047a00cc47595a517c100ce1e4985b3122172c606968b180d00763b587b9008a253c19c8691003a1e644a0893d16de2f44193867728b6071447a93b532360c341e9808d07a20aac15487a70fca05a200ec7b9008a0ce43908079003a021c2b3945b11f223dc43d803301021dc4c6f81190096010c0b584f3040a1a5403a40338ed60f4c12d804d03965a2c01c807509de0dec11940238e42009c010803300f208f401e80810ac61a6401681e1010e008c146829d008a0ce434884d511f223dc025941910f603041378497105a02e41bc8b0c804711f434c849b0ac61af40dd866d0cf620b402685cb0046223ca864023879a008c81c807503c6011201ec033007a15b401384b9039611f4350954d00e6015c4e196d503d207840ac84a6807b15b425c863716f2072cc14994307660614484812f008d00ce01980452a8200cc02287990042656c23e94790cf600b45b78bf71782301c193806480671e64010803d0066) (ReplayFast.packedGroup 3 0x1bac00c86bc801f63dc01f802f00c2014c00082d13292009c011808b000e070c0e3939b05d6289c374800f014e00a402a81970ab601bc021816301461e743cd806c801f009c00382eb03e24e6c39d87150dd200bc0e38a2700c26524045802300a60c9400082d1012200f400a807d022a007401883390066001c0d9805f001d00ce02d84f70d1a06d40af81970066156c2aa818d00aa572c3f59827006d00ce8c38265262100c61e785f30b2e13d427b84f90062029404d9309282a4c82017c03500fd00b604b80330c810096017802d00d60104012403b80020d22007c00b008200ec0074043a4ca47dc945809b21a2))) (q (ReplayFast.packedGroup 2 0xe82003c03b00320004007800d0016001c0e181c70116008403f8009003a19fc4c08485013a02a402a83970ab6005c125806900360b6416b8f810462483200ec07f001200640e38007144e00fc005802103860034000800f005a02ac2f9801b003e00a200cc69700021e5404f800900721e440e1867f106e) (q (ReplayFast.packedGroup 1 0x18402980050cfe2604ccc86bd00aa024400d80150d2a08fc04c8011000665fc04a99770115001603080190002001c00780390076008c002801b003e) (ReplayFast.packedGroup 0 0x2500fe004c03f832d0056006400080070d7e183c0f6800f00d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39164 : (runProg 6 (evenMask 217) (s39164,get4 s39164 0) p39164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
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
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h86 h90 h92 h95 h96 h106 h120
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39164 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z6440,(R u1 Z4 1)⟩,⟨Z948,Z4373,(R Z7211 u46 46),Z948⟩,⟨Z1952,(R Z4886 u78 78),Z1952,Z1952⟩,⟨Z2658,(R Z5669 u106 106),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z173 68),Z3725,Z6678,(R u68 Z173 68)⟩,⟨(R Z1176 u95 95),Z4534,(R Z7379 u46 46),(R Z1176 u95 95)⟩,⟨(R u120 Z2066 120),(R Z5173 u86 86),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u117 Z2784 117),(R Z5766 u106 106),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3890,(R Z6825 u46 46),(R u65 Z415 65)⟩,⟨(R (R Z1420 u26 26) u32 32),Z4648,(R Z7648 u46 46),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2273,Z5295,Z2273,Z2273⟩,⟨(R u57 Z2949 57),Z5862,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z658,(R Z4170 u86 86),(R Z7018 u46 46),Z658⟩,⟨Z1789,(R Z4776 u78 78),(R Z7823 u46 46),Z1789⟩,⟨(R u79 Z2440 79),Z5498,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R Z3208 u128 128),Z6188,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3545,(R Z6508 u92 92),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),Z4397,(R Z7248 u95 95),(R u4 Z980 4)⟩,⟨Z1975,(R Z5066 u86 86),Z1975,Z1975⟩,⟨(R u120 Z2697 120),Z5695,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z225,Z3775,(R Z6737 u92 92),Z225⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z4564 u106 106),(R Z7444 u95 95),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u121 Z2123 121),(R Z5212 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2845 117),Z5789,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z3996 u78 78),(R Z6853 u95 95),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1499 u95 95),Z4681,(R (R Z7702 u92 92) u95 95),(R Z1499 u95 95)⟩,⟨(R Z2319 u46 46),Z5423,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 Z3011 57),(R Z5994 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4209,(R Z7064 u46 46),(R u79 Z742 79)⟩,⟨(R u4 Z1827 4),(R Z4814 u78 78),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u64 Z2471 64),Z5535,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),Z6246,(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,(R Z6570 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4473 u106 106),Z7290,(R u117 Z1062 117)⟩,⟨Z2005,(R Z5110 u86 86),Z2005,Z2005⟩,⟨(R u53 Z2726 53),Z5717,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3806,Z6764,(R u79 Z316 79)⟩,⟨(R u90 Z1320 90),Z4589,Z7494,(R u90 Z1320 90)⟩,⟨Z2199,Z5232,Z2199,Z2199⟩,⟨(R (R u120 Z2911 120) u128 128),Z5810,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4039 u78 78),(R Z6897 u46 46),(R u4 Z554 4)⟩,⟨(R u96 Z1646 96),Z4708,(R (R Z7737 u46 46) u95 95),(R u96 Z1646 96)⟩,⟨Z2377,(R Z5454 u106 106),Z2377,Z2377⟩,⟨Z3052,Z6050,Z3052,Z3052⟩⟩,⟨⟨(R Z784 u32 32),Z4249,(R Z7109 u95 95),(R Z784 u32 32)⟩,⟨(R u68 Z1863 68),(R Z4846 u78 78),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2503 u128 128),Z5556,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3357,(R Z6314 u95 95),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3677,Z6618,(R u4 Z157 4)⟩,⟨Z1134,Z4508,Z7338,Z1134⟩,⟨Z2028,(R (R Z5150 u86 86) u106 106),Z2028,Z2028⟩,⟨(R u117 Z2747 117),Z5740,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3868,Z6787,(R u68 Z361 68)⟩,⟨Z1358,Z4614,(R Z7582 u92 92),Z1358⟩,⟨Z2234,(R Z5270 u106 106),Z2234,Z2234⟩,⟨(R u121 Z2933 121),Z5837,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z607,(R Z4141 u86 86),Z6961,Z607⟩,⟨Z1726,(R (R Z4756 u78 78) u86 86),(R Z7784 u95 95),Z1726⟩,⟨Z2412,Z5478,Z2412,Z2412⟩,⟨(R (R Z3104 u92 92) u128 128),Z6106,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z871,Z4338,Z7155,Z871⟩,⟨(R u117 Z1911 117),(R (R Z4865 u78 78) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2582,Z5576,Z2582,Z2582⟩,⟨Z3430,(R Z6358 u92 92),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,Z6462,(R u1 Z12 1)⟩,⟨Z956,Z4378,Z7221,Z956⟩,⟨Z1961,(R Z4892 u78 78),Z1961,Z1961⟩,⟨Z2662,Z5673,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z180 1),Z3733,(R Z6694 u46 46),(R u1 Z180 1)⟩,⟨(R Z1180 u95 95),Z4545,(R Z7388 u46 46),(R Z1180 u95 95)⟩,⟨(R u120 Z2072 120),(R Z5178 u86 86),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u53 Z2817 53),(R Z5771 u106 106),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3942,(R Z6834 u92 92),(R u65 Z424 65)⟩,⟨Z1453,Z4656,(R Z7657 u95 95),Z1453⟩,⟨Z2278,Z5300,Z2278,Z2278⟩,⟨(R u121 Z2973 121),Z5872,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z666,(R Z4181 u86 86),Z7038,Z666⟩,⟨Z1802,(R Z4781 u78 78),(R Z7833 u46 46),Z1802⟩,⟨Z2444,Z5506,Z2444,Z2444⟩,⟨(R u64 Z3221 64),(R Z6200 u95 95),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R (R Z6518 u46 46) u92 92),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z4404,(R (R Z7261 u46 46) u95 95),(R u4 Z987 4)⟩,⟨Z1981,(R Z5072 u86 86),Z1981,Z1981⟩,⟨(R u120 Z2703 120),Z5701,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z244,Z3783,Z6742,Z244⟩,⟨(R u57 Z1253 57),(R Z4570 u106 106),(R (R Z7457 u46 46) u95 95),(R u57 Z1253 57)⟩,⟨Z2145,Z5216,Z2145,Z2145⟩,⟨(R u120 Z2891 120),Z5795,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4008 u78 78),Z6858,(R Z515 u15 15)⟩,⟨Z1510,Z4686,(R Z7713 u92 92),Z1510⟩,⟨Z2323,Z5428,Z2323,Z2323⟩,⟨(R u57 Z3015 57),Z6010,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4221,(R Z7071 u92 92),(R (R u79 Z752 79) u95 95)⟩,⟨(R u4 Z1834 4),(R Z4818 u78 78),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2476 u46 46),Z5541,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3325,Z6270,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3620,(R Z6582 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),Z4481,(R Z7298 u95 95),(R u117 Z1069 117)⟩,⟨Z2012,(R Z5129 u86 86),Z2012,Z2012⟩,⟨(R u53 Z2732 53),Z5722,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z330,Z3830,(R Z6770 u95 95),Z330⟩,⟨(R (R u90 Z1337 90) u92 92),Z4594,Z7528,(R (R u90 Z1337 90) u92 92)⟩,⟨Z2212,Z5249,Z2212,Z2212⟩,⟨(R u57 Z2918 57),Z5817,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4044 u78 78),(R Z6913 u46 46),(R u4 Z561 4)⟩,⟨(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z4724,(R Z7755 u46 46),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5458,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u64 Z3069 64),(R Z6060 u92 92),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u79 Z793 79),Z4316,(R (R Z7119 u92 92) u95 95),(R u79 Z793 79)⟩,⟨(R u53 Z1874 53),(R Z4850 u78 78),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2507,Z5561,Z2507,Z2507⟩,⟨Z3382,Z6322,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3691,Z6634,(R u68 Z161 68)⟩,⟨Z1146,(R Z4513 u106 106),(R (R Z7344 u92 92) u95 95),Z1146⟩,⟨Z2034,(R (R Z5156 u86 86) u106 106),Z2034,Z2034⟩,⟨(R u117 Z2751 117),Z5745,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3876,Z6791,(R u68 Z371 68)⟩,⟨Z1387,Z4622,(R Z7593 u46 46),Z1387⟩,⟨Z2239,(R Z5275 u106 106),Z2239,Z2239⟩,⟨(R u121 Z2937 121),Z5842,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4150 u86 86) u106 106),(R Z6978 u46 46),(R Z621 u15 15)⟩,⟨Z1739,(R (R Z4760 u78 78) u86 86),(R (R Z7791 u46 46) u95 95),Z1739⟩,⟨(R Z2423 u15 15),Z5482,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6130,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u90 Z892 90),Z4345,(R Z7167 u46 46),(R u90 Z892 90)⟩,⟨Z1919,(R Z4869 u78 78),Z1919,Z1919⟩,⟨Z2602,Z5584,Z2602,Z2602⟩,⟨Z3454,Z6394,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3533,Z6474,(R u1 Z18 1)⟩,⟨Z966,Z4385,Z7235,Z966⟩,⟨Z1966,(R Z4897 u78 78),Z1966,Z1966⟩,⟨Z2668,Z5679,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3739,Z6719,(R u65 Z206 65)⟩,⟨Z1185,Z4550,Z7395,Z1185⟩,⟨Z2083,(R Z5184 u86 86),Z2083,Z2083⟩,⟨(R u53 Z2821 53),(R Z5777 u106 106),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3966,Z6840,(R u65 Z431 65)⟩,⟨Z1471,Z4666,Z7679,Z1471⟩,⟨(R Z2290 u106 106),Z5305,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u90 Z2979 90) 121),Z5962,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4186 u86 86),(R Z7049 u46 46),(R Z677 u46 46)⟩,⟨Z1813,(R Z4802 u78 78),(R Z7849 u46 46),Z1813⟩,⟨Z2448,Z5523,Z2448,Z2448⟩,⟨(R (R Z3259 u95 95) u128 128),Z6210,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3583,(R Z6534 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),Z4413,Z7273,(R u68 Z1006 68)⟩,⟨Z1987,(R Z5096 u86 86),Z1987,Z1987⟩,⟨(R u120 Z2709 120),(R Z5708 u106 106),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3789,Z6749,(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4580 u106 106),Z7474,(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2159 u46 46),Z5221,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u120 Z2898 120),Z5800,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4020 u78 78),(R Z6874 u46 46),(R u79 Z526 79)⟩,⟨(R u90 Z1533 90),Z4692,(R Z7724 u92 92),(R u90 Z1533 90)⟩,⟨Z2334,(R Z5444 u106 106),Z2334,Z2334⟩,⟨(R u121 Z3029 121),Z6018,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4230,Z7076,(R (R u79 Z756 79) u95 95)⟩,⟨(R u68 Z1848 68),(R Z4823 u78 78),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2485,(R Z5545 u106 106),Z2485,Z2485⟩,⟨Z3335,Z6284,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3642,(R Z6590 u95 95),(R u4 Z144 4)⟩,⟨Z1087,Z4488,Z7304,Z1087⟩,⟨Z2018,(R Z5136 u86 86),Z2018,Z2018⟩,⟨(R u117 Z2738 117),Z5729,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3839,Z6776,(R u4 Z340 4)⟩,⟨Z1341,Z4600,Z7541,Z1341⟩,⟨Z2219,(R Z5258 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2924 57),Z5822,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4048 u78 78),Z6920,(R u68 Z574 68)⟩,⟨(R u65 Z1692 65),Z4728,(R Z7769 u95 95),(R u65 Z1692 65)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5464 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3076,Z6076,Z3076,Z3076⟩⟩,⟨⟨Z811,Z4326,(R Z7128 u95 95),Z811⟩,⟨(R u53 Z1883 53),(R Z4856 u78 78),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5566,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3413,(R Z6334 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3710,Z6644,(R u68 Z165 68)⟩,⟨Z1154,Z4520,(R (R Z7349 u46 46) u92 92),Z1154⟩,⟨(R Z2056 u56 56),(R Z5163 u86 86),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u53 Z2759 53),Z5752,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3880,(R Z6802 u46 46),(R u68 Z378 68)⟩,⟨(R Z1391 u92 92),Z4628,(R (R Z7601 u46 46) u95 95),(R Z1391 u92 92)⟩,⟨Z2243,Z5282,Z2243,Z2243⟩,⟨(R u121 Z2941 121),Z5850,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4161 u86 86),(R Z6997 u46 46),(R u79 Z639 79)⟩,⟨Z1761,(R (R Z4766 u78 78) u86 86),(R Z7799 u46 46),Z1761⟩,⟨(R u79 Z2431 79),Z5488,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6154 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z917,Z4352,(R Z7179 u95 95),Z917⟩,⟨Z1937,(R Z4874 u78 78),Z1937,Z1937⟩,⟨Z2610,Z5656,Z2610,Z2610⟩,⟨Z3469,Z6418,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,Z6484,(R u65 Z23 65)⟩,⟨Z970,Z4392,(R Z7242 u92 92),Z970⟩,⟨Z1971,(R Z5058 u86 86),Z1971,Z1971⟩,⟨(R Z2691 u56 56),Z5686,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z213 65),Z3759,(R Z6727 u46 46),(R u65 Z213 65)⟩,⟨(R u120 Z1215 120),(R Z4557 u106 106),(R Z7419 u46 46),(R u120 Z1215 120)⟩,⟨(R u57 Z2093 57),(R Z5191 u86 86),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z5782 u106 106),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z453,(R Z3984 u78 78),(R Z6848 u95 95),Z453⟩,⟨(R Z1495 u95 95),Z4671,(R (R Z7697 u92 92) u95 95),(R Z1495 u95 95)⟩,⟨(R Z2294 u106 106),Z5312,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3001 57),Z5978,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4196,Z7058,(R u79 Z735 79)⟩,⟨Z1817,(R Z4808 u78 78),Z1817,Z1817⟩,⟨Z2461,Z5530,Z2461,Z2461⟩,⟨(R u64 Z3265 64),Z6222,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3591,(R Z6553 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4418,Z7280,Z1023⟩,⟨Z1995,(R Z5104 u86 86),Z1995,Z1995⟩,⟨(R u53 Z2722 53),(R Z5712 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3800,Z6758,Z281⟩,⟨(R u121 Z1277 121),(R Z4584 u106 106),Z7480,(R u121 Z1277 121)⟩,⟨Z2189,Z5227,Z2189,Z2189⟩,⟨(R (R u120 Z2907 120) u128 128),Z5805,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z543,(R Z4029 u78 78),Z6888,Z543⟩,⟨Z1568,Z4702,(R Z7733 u95 95),Z1568⟩,⟨Z2345,Z5449,Z2345,Z2345⟩,⟨(R u121 Z3039 121),Z6034,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4242,Z7080,(R (R Z779 u15 15) u32 32)⟩,⟨(R u68 Z1857 68),(R Z4840 u78 78),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2493,(R Z5550 u106 106),Z2493,Z2493⟩,⟨Z3351,(R Z6306 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3651,Z6606,(R u4 Z151 4)⟩,⟨Z1099,Z4502,(R Z7321 u92 92),Z1099⟩,⟨Z2024,(R Z5142 u86 86),Z2024,Z2024⟩,⟨(R u117 Z2742 117),Z5735,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3860,(R Z6782 u92 92),(R u4 Z347 4)⟩,⟨Z1347,Z4609,Z7568,Z1347⟩,⟨Z2224,Z5266,Z2224,Z2224⟩,⟨(R u57 Z2929 57),Z5830,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4130 u86 86),Z6934,(R u68 Z587 68)⟩,⟨Z1706,Z4732,(R (R Z7778 u46 46) u95 95),Z1706⟩,⟨Z2404,(R Z5472 u106 106),Z2404,Z2404⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6088 u46 46),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4333,(R Z7142 u95 95),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),(R (R Z4860 u78 78) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5571,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,Z6340,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3718,Z6662,(R u68 Z169 68)⟩,⟨Z1161,Z4528,(R Z7365 u95 95),Z1161⟩,⟨Z2061,(R Z5169 u86 86),Z2061,Z2061⟩,⟨(R u53 Z2763 53),(R Z5759 u106 106),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3884,Z6813,(R u1 Z392 1)⟩,⟨Z1404,Z4641,(R Z7619 u46 46),Z1404⟩,⟨Z2249,Z5289,Z2249,Z2249⟩,⟨(R u121 Z2945 121),Z5855,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z653,(R Z4166 u86 86),Z7009,Z653⟩,⟨Z1765,(R Z4772 u78 78),Z7809,Z1765⟩,⟨(R u79 Z2436 79),Z5493,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R Z3183 u46 46),Z6178,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z941,Z4362,Z7189,Z941⟩,⟨(R Z1948 u46 46),(R Z4881 u78 78),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2634,(R Z5663 u106 106),Z2634,Z2634⟩,⟨Z3475,Z6428,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,Z6442,(R u1 Z5 1)⟩,⟨Z950,Z4374,Z7212,Z950⟩,⟨Z1954,(R Z4887 u78 78),Z1954,Z1954⟩,⟨Z2659,(R Z5670 u106 106),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z174 68),Z3727,Z6682,(R u68 Z174 68)⟩,⟨(R Z1177 u95 95),Z4541,Z7380,(R Z1177 u95 95)⟩,⟨Z2067,(R Z5175 u86 86),Z2067,Z2067⟩,⟨(R u117 Z2785 117),(R Z5767 u106 106),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3892,(R Z6829 u92 92),(R u65 Z418 65)⟩,⟨Z1447,Z4650,Z7649,Z1447⟩,⟨Z2274,Z5296,Z2274,Z2274⟩,⟨(R u57 Z2951 57),Z5866,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z660,(R Z4177 u86 86),(R Z7023 u46 46),Z660⟩,⟨Z1796,(R Z4777 u78 78),Z7824,Z1796⟩,⟨Z2441,Z5500,Z2441,Z2441⟩,⟨Z3211,(R Z6190 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R Z6510 u92 92),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z4398,(R Z7253 u46 46),(R u4 Z982 4)⟩,⟨Z1976,(R Z5067 u86 86),Z1976,Z1976⟩,⟨(R u120 Z2698 120),Z5696,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z228,Z3778,Z6738,Z228⟩,⟨Z1235,(R Z4565 u106 106),(R Z7449 u46 46),Z1235⟩,⟨(R u121 Z2125 121),Z5213,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2846 117),Z5790,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z493,(R Z4001 u78 78),(R Z6854 u95 95),Z493⟩,⟨Z1500,Z4682,(R Z7706 u92 92),Z1500⟩,⟨(R Z2320 u46 46),Z5424,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z3012 57),Z5998,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4212,Z7065,(R u79 Z744 79)⟩,⟨(R u4 Z1828 4),(R Z4815 u78 78),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2472,Z5537,Z2472,Z2472⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6254,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3606,(R Z6578 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4474 u106 106),Z7294,(R u117 Z1064 117)⟩,⟨Z2007,(R Z5112 u86 86),Z2007,Z2007⟩,⟨(R u53 Z2728 53),Z5718,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3808,Z6766,(R u79 Z321 79)⟩,⟨(R u90 Z1331 90),Z4590,(R Z7508 u46 46),(R u90 Z1331 90)⟩,⟨Z2200,Z5233,Z2200,Z2200⟩,⟨(R u57 Z2914 57),Z5814,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4040 u78 78),Z6898,(R u4 Z555 4)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z4721,(R Z7738 u95 95),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩,⟨Z2382,Z5455,Z2382,Z2382⟩,⟨(R u64 Z3057 64),Z6052,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4250,Z7113,(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1864 68),(R Z4847 u78 78),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2504 u128 128),Z5557,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3359,(R Z6316 u95 95),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3683,Z6620,(R u4 Z158 4)⟩,⟨Z1135,Z4509,(R Z7339 u46 46),Z1135⟩,⟨Z2029,(R (R Z5151 u86 86) u106 106),Z2029,Z2029⟩,⟨(R u117 Z2748 117),Z5741,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3873,Z6788,(R u68 Z365 68)⟩,⟨Z1363,Z4616,(R Z7583 u92 92),Z1363⟩,⟨Z2236,(R Z5271 u106 106),Z2236,Z2236⟩,⟨(R u121 Z2934 121),Z5838,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z609,(R Z4143 u86 86),(R Z6967 u46 46),Z609⟩,⟨Z1729,(R (R Z4757 u78 78) u86 86),(R (R Z7787 u46 46) u95 95),Z1729⟩,⟨Z2413,Z5479,Z2413,Z2413⟩,⟨Z3105,Z6110,Z3105,Z3105⟩⟩,⟨⟨Z877,Z4340,(R Z7159 u46 46),Z877⟩,⟨(R u117 Z1913 117),(R (R Z4866 u78 78) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2583,Z5578,Z2583,Z2583⟩,⟨Z3445,Z6370,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3527,Z6466,(R u1 Z13 1)⟩,⟨Z958,Z4380,(R Z7223 u46 46),Z958⟩,⟨Z1962,(R Z4893 u78 78),Z1962,Z1962⟩,⟨Z2663,Z5675,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z186 1),Z3735,Z6702,(R u1 Z186 1)⟩,⟨(R Z1181 u95 95),Z4546,Z7389,(R Z1181 u95 95)⟩,⟨(R u120 Z2073 120),(R Z5180 u86 86),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u53 Z2818 53),(R Z5772 u106 106),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3950,(R (R Z6835 u46 46) u92 92),(R u65 Z427 65)⟩,⟨Z1458,Z4662,Z7662,Z1458⟩,⟨Z2285,Z5301,Z2285,Z2285⟩,⟨(R u121 Z2974 121),Z5923,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z669,(R Z4182 u86 86),Z7040,Z669⟩,⟨Z1803,(R Z4782 u78 78),Z7834,Z1803⟩,⟨(R u79 Z2445 79),Z5507,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3237,Z6202,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R (R Z6520 u46 46) u92 92),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z4409,(R Z7262 u95 95),(R u4 Z990 4)⟩,⟨Z1982,(R Z5088 u86 86),Z1982,Z1982⟩,⟨(R u120 Z2704 120),Z5705,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z248,Z3784,(R Z6744 u46 46),Z248⟩,⟨(R u57 Z1254 57),(R Z4577 u106 106),(R Z7458 u95 95),(R u57 Z1254 57)⟩,⟨Z2151,Z5217,Z2151,Z2151⟩,⟨(R u120 Z2892 120),Z5796,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z517,(R (R Z4009 u78 78) u106 106),(R Z6859 u46 46),Z517⟩,⟨Z1520,Z4688,(R Z7715 u92 92),Z1520⟩,⟨Z2325,Z5429,Z2325,Z2325⟩,⟨(R u121 Z3026 121),(R Z6013 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z753 79),Z4224,Z7072,(R u79 Z753 79)⟩,⟨(R u4 Z1836 4),(R Z4819 u78 78),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2481,(R Z5542 u106 106),Z2481,Z2481⟩,⟨Z3327,Z6274,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3635,(R (R Z6585 u46 46) u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1070 u86 86),Z4482,Z7301,(R Z1070 u86 86)⟩,⟨Z2013,(R Z5131 u86 86),Z2013,Z2013⟩,⟨(R u53 Z2735 53),Z5723,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z334,Z3833,Z6773,Z334⟩,⟨(R (R u90 Z1338 90) u92 92),Z4596,(R Z7534 u95 95),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2213,Z5255,Z2213,Z2213⟩,⟨(R u57 Z2920 57),Z5818,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4045 u78 78),Z6914,(R u4 Z563 4)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z4725,(R Z7759 u46 46),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5461,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u64 Z3070 64),(R Z6068 u95 95),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4322,(R Z7120 u92 92),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u53 Z1877 53),(R Z4851 u78 78),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5563,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,Z6326,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3692,(R Z6638 u46 46),(R u68 Z162 68)⟩,⟨Z1151,(R Z4514 u106 106),(R Z7345 u92 92),Z1151⟩,⟨Z2035,(R Z5158 u86 86),Z2035,Z2035⟩,⟨(R u117 Z2752 117),Z5746,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3877,Z6798,(R u68 Z372 68)⟩,⟨(R (R Z1388 u92 92) u95 95),Z4624,(R Z7598 u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2240,(R Z5276 u106 106),Z2240,Z2240⟩,⟨(R u121 Z2938 121),Z5844,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4153 u86 86),Z6979,(R Z625 u15 15)⟩,⟨Z1744,(R (R Z4761 u78 78) u86 86),(R (R Z7792 u46 46) u95 95),Z1744⟩,⟨Z2428,Z5485,Z2428,Z2428⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6134 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u90 Z899 90),Z4346,Z7173,(R u90 Z899 90)⟩,⟨Z1924,(R Z4870 u78 78),Z1924,Z1924⟩,⟨Z2607,Z5585,Z2607,Z2607⟩,⟨Z3455,(R Z6406 u92 92),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,(R Z6478 u46 46),(R u65 Z20 65)⟩,⟨Z967,Z4386,(R Z7238 u92 92),Z967⟩,⟨Z1968,(R Z4901 u78 78),Z1968,Z1968⟩,⟨Z2670,Z5680,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z207 65),Z3741,(R Z6722 u95 95),(R u65 Z207 65)⟩,⟨(R (R Z1207 u32 32) u56 56),Z4552,(R Z7407 u46 46),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u57 Z2086 57),(R Z5185 u86 86),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2822 53),(R Z5778 u106 106),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z436,Z3970,Z6842,Z436⟩,⟨Z1472,Z4668,(R Z7682 u46 46),Z1472⟩,⟨(R Z2291 u106 106),Z5306,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 (R u90 Z2981 90) 121),Z5966,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4188 u86 86),Z7053,(R Z678 u46 46)⟩,⟨Z1814,(R Z4804 u78 78),Z1814,Z1814⟩,⟨Z2454,Z5525,Z2454,Z2454⟩,⟨(R (R Z3260 u95 95) u128 128),Z6214,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3585,Z6538,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z4414,(R Z7274 u46 46),(R u68 Z1008 68)⟩,⟨Z1988,(R Z5099 u86 86),Z1988,Z1988⟩,⟨(R u120 Z2710 120),(R Z5709 u106 106),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R Z277 u86 86),Z3791,Z6750,(R Z277 u86 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4581 u106 106),(R Z7475 u46 46),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2160,Z5223,Z2160,Z2160⟩,⟨(R u120 Z2901 120),Z5801,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4024 u78 78),Z6875,(R u79 Z531 79)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z4697,(R (R Z7727 u46 46) u92 92),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2336,Z5445,Z2336,Z2336⟩,⟨(R u121 Z3036 121),Z6020,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4232,Z7077,(R (R u79 Z757 79) u95 95)⟩,⟨(R u68 Z1851 68),(R Z4824 u78 78),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2487,(R Z5546 u106 106),Z2487,Z2487⟩,⟨Z3337,Z6294,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3644,(R Z6592 u95 95),(R u4 Z148 4)⟩,⟨Z1088,Z4491,Z7305,Z1088⟩,⟨Z2021,(R Z5137 u86 86),Z2021,Z2021⟩,⟨(R u117 Z2739 117),Z5730,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3840,Z6777,(R u4 Z341 4)⟩,⟨Z1342,Z4601,(R Z7542 u46 46),Z1342⟩,⟨Z2220,Z5259,Z2220,Z2220⟩,⟨(R u57 Z2926 57),Z5825,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4121 u86 86),(R Z6923 u95 95),(R u68 Z577 68)⟩,⟨(R u65 Z1694 65),Z4729,(R (R Z7772 u46 46) u95 95),(R u65 Z1694 65)⟩,⟨Z2401,(R Z5466 u106 106),Z2401,Z2401⟩,⟨Z3086,Z6078,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z814 1),Z4328,(R Z7133 u46 46),(R u1 Z814 1)⟩,⟨(R u53 Z1885 53),(R Z4857 u78 78),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5567,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3415,(R Z6336 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3712,Z6646,(R u68 Z166 68)⟩,⟨Z1155,Z4521,(R Z7350 u92 92),Z1155⟩,⟨Z2058,(R Z5164 u86 86),Z2058,Z2058⟩,⟨(R u53 Z2760 53),(R Z5753 u106 106),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3881,Z6808,(R u68 Z379 68)⟩,⟨(R (R Z1392 u92 92) u95 95),Z4629,(R Z7602 u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2245,Z5283,Z2245,Z2245⟩,⟨(R u121 Z2942 121),Z5851,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4162 u86 86),(R Z7004 u95 95),(R u79 Z640 79)⟩,⟨(R Z1762 u106 106),(R (R Z4767 u78 78) u86 86),Z7800,(R Z1762 u106 106)⟩,⟨Z2432,Z5489,Z2432,Z2432⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6158,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z922,Z4358,Z7183,Z922⟩,⟨(R Z1945 u46 46),(R Z4875 u78 78),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2611,Z5660,Z2611,Z2611⟩,⟨Z3470,Z6422,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R (R Z6498 u92 92) u95 95),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4393,(R Z7243 u92 92),(R u4 Z973 4)⟩,⟨Z1972,(R Z5059 u86 86),Z1972,Z1972⟩,⟨(R Z2692 u56 56),Z5690,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z214 65),Z3760,Z6732,(R u65 Z214 65)⟩,⟨(R u96 Z1216 96),(R Z4558 u106 106),(R Z7430 u46 46),(R u96 Z1216 96)⟩,⟨(R u57 Z2095 57),(R Z5192 u86 86),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z5786 u106 106),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z461 u26 26),(R Z3990 u78 78),(R Z6849 u95 95),(R Z461 u26 26)⟩,⟨(R Z1496 u95 95),Z4672,(R (R Z7699 u92 92) u95 95),(R Z1496 u95 95)⟩,⟨Z2295,Z5419,Z2295,Z2295⟩,⟨(R u57 Z3002 57),Z5982,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4197,(R Z7059 u95 95),(R u79 Z736 79)⟩,⟨Z1818,(R Z4810 u78 78),Z1818,Z1818⟩,⟨(R u64 Z2462 64),Z5531,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R u64 Z3267 64),Z6224,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3593,(R Z6554 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z4420,(R Z7283 u46 46),(R u53 Z1027 53)⟩,⟨Z1998,(R Z5107 u86 86),Z1998,Z1998⟩,⟨(R u53 Z2723 53),(R Z5714 u106 106),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3801,Z6759,(R Z302 u15 15)⟩,⟨(R u121 Z1279 121),(R Z4585 u106 106),Z7481,(R u121 Z1279 121)⟩,⟨Z2194,Z5228,Z2194,Z2194⟩,⟨(R u120 Z2908 120),Z5806,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z546,(R Z4032 u78 78),(R Z6892 u95 95),Z546⟩,⟨Z1571,Z4704,(R Z7734 u95 95),Z1571⟩,⟨Z2346,Z5451,Z2346,Z2346⟩,⟨(R u121 Z3040 121),Z6036,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4245,(R Z7096 u92 92),(R (R Z781 u15 15) u32 32)⟩,⟨(R u68 Z1859 68),(R Z4842 u78 78),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2495,Z5551,Z2495,Z2495⟩,⟨Z3352,(R Z6308 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3671,Z6610,(R u4 Z152 4)⟩,⟨Z1100,Z4504,(R Z7323 u95 95),Z1100⟩,⟨Z2025,(R Z5145 u86 86),Z2025,Z2025⟩,⟨(R u117 Z2743 117),Z5736,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3861,Z6783,(R u4 Z351 4)⟩,⟨Z1349,Z4610,(R Z7574 u46 46),Z1349⟩,⟨Z2225,Z5267,Z2225,Z2225⟩,⟨(R u121 Z2930 121),Z5831,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4132 u86 86),Z6940,(R u68 Z590 68)⟩,⟨Z1712,(R (R Z4751 u78 78) u86 86),(R Z7779 u95 95),Z1712⟩,⟨Z2406,Z5473,Z2406,Z2406⟩,⟨(R (R Z3101 u92 92) u128 128),Z6090,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4334,(R Z7143 u95 95),(R u65 Z849 65)⟩,⟨(R u117 Z1905 117),(R (R Z4861 u78 78) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2560,Z5572,Z2560,Z2560⟩,⟨Z3425,Z6342,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3719,Z6666,(R u68 Z170 68)⟩,⟨Z1162,Z4529,(R (R Z7366 u46 46) u95 95),Z1162⟩,⟨(R u120 Z2062 120),(R Z5170 u86 86),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z5760 u106 106),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u1 Z395 1),Z3885,(R Z6814 u46 46),(R u1 Z395 1)⟩,⟨(R (R Z1415 u26 26) u32 32),Z4642,(R Z7627 u46 46),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2254,Z5290,Z2254,Z2254⟩,⟨Z2946,Z5856,Z2946,Z2946⟩⟩,⟨⟨Z654,(R Z4167 u86 86),Z7010,Z654⟩,⟨Z1782,(R Z4773 u78 78),Z7810,Z1782⟩,⟨(R u79 Z2437 79),Z5494,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R Z3205 u128 128),Z6182,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z944,Z4364,(R Z7191 u92 92),Z944⟩,⟨(R Z1949 u46 46),(R Z4882 u78 78),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2635,(R Z5665 u106 106),Z2635,Z2635⟩,⟨Z3488,Z6430,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,(R Z6450 u92 92),(R u1 Z7 1)⟩,⟨Z952,Z4376,Z7217,Z952⟩,⟨Z1957,(R Z4888 u78 78),Z1957,Z1957⟩,⟨Z2660,(R Z5671 u106 106),Z2660,Z2660⟩⟩,⟨⟨Z175,Z3729,(R Z6690 u46 46),Z175⟩,⟨Z1178,Z4542,Z7383,Z1178⟩,⟨(R u120 Z2068 120),(R Z5176 u86 86),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2787 117),(R Z5768 u106 106),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3930,(R (R Z6830 u92 92) u95 95),(R u65 Z421 65)⟩,⟨Z1448,Z4652,(R Z7655 u95 95),Z1448⟩,⟨Z2275,Z5297,Z2275,Z2275⟩,⟨(R u57 Z2952 57),Z5867,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z663,(R Z4178 u86 86),(R Z7027 u46 46),Z663⟩,⟨Z1797,(R Z4778 u78 78),(R Z7827 u46 46),Z1797⟩,⟨(R u79 Z2442 79),Z5501,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R u64 Z3216 64),(R Z6192 u92 92),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3548,(R Z6512 u92 92),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4400,(R Z7259 u95 95),(R u4 Z984 4)⟩,⟨Z1977,(R Z5070 u86 86),Z1977,Z1977⟩,⟨(R u120 Z2699 120),Z5697,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z242,Z3780,(R Z6739 u95 95),Z242⟩,⟨(R u57 Z1248 57),(R Z4566 u106 106),(R Z7455 u95 95),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z5214,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2847 117),Z5793,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z509,(R Z4004 u78 78),Z6856,Z509⟩,⟨Z1508,Z4684,(R Z7707 u92 92),Z1508⟩,⟨Z2321,Z5425,Z2321,Z2321⟩,⟨(R u57 Z3013 57),Z6002,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4213 u106 106),Z7066,(R u79 Z746 79)⟩,⟨(R u4 Z1831 4),(R (R Z4816 u78 78) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u64 Z2473 64),Z5539,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3317,(R Z6260 u95 95),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3611,(R Z6580 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),Z4477,(R Z7296 u92 92),(R u117 Z1065 117)⟩,⟨Z2008,(R Z5113 u86 86),Z2008,Z2008⟩,⟨(R u53 Z2729 53),Z5719,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3809,(R Z6768 u92 92),(R u79 Z322 79)⟩,⟨(R (R u90 Z1335 90) u92 92),Z4592,(R (R Z7518 u46 46) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2207,Z5234,Z2207,Z2207⟩,⟨(R u57 Z2916 57),Z5815,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4041 u78 78),Z6907,(R u4 Z557 4)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z4722,(R Z7739 u95 95),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128)⟩,⟨Z2388,Z5456,Z2388,Z2388⟩,⟨(R u64 Z3063 64),Z6054,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u79 Z791 79),Z4252,(R Z7114 u46 46),(R u79 Z791 79)⟩,⟨Z1865,(R Z4848 u78 78),Z1865,Z1865⟩,⟨(R Z2505 u128 128),Z5558,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3373,Z6318,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3684,Z6622,(R u68 Z159 68)⟩,⟨Z1137,Z4510,Z7340,Z1137⟩,⟨Z2030,(R (R Z5154 u86 86) u106 106),Z2030,Z2030⟩,⟨(R u117 Z2749 117),Z5742,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3874,(R Z6789 u46 46),(R u68 Z366 68)⟩,⟨Z1367,Z4618,(R (R Z7584 u46 46) u92 92),Z1367⟩,⟨Z2237,(R Z5272 u106 106),Z2237,Z2237⟩,⟨(R u121 Z2935 121),Z5840,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z618,(R Z4145 u86 86),Z6968,Z618⟩,⟨Z1734,(R (R (R Z4758 u78 78) u86 86) u106 106),(R Z7788 u95 95),Z1734⟩,⟨Z2415,Z5480,Z2415,Z2415⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6122,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z885 u26 26),Z4342,Z7160,(R Z885 u26 26)⟩,⟨(R u117 Z1914 117),(R (R Z4867 u78 78) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2584,Z5579,Z2584,Z2584⟩,⟨Z3446,Z6382,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3530,Z6468,(R u1 Z14 1)⟩,⟨Z961,(R Z4382 u106 106),Z7224,Z961⟩,⟨Z1963,(R Z4895 u78 78),Z1963,Z1963⟩,⟨Z2665,Z5677,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z193 1),Z3737,Z6716,(R u1 Z193 1)⟩,⟨Z1182,Z4548,(R Z7392 u46 46),Z1182⟩,⟨(R u120 Z2076 120),(R Z5181 u86 86),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u53 Z2819 53),(R Z5773 u106 106),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3954,(R Z6836 u92 92),(R u65 Z428 65)⟩,⟨Z1469,Z4664,(R Z7674 u46 46),Z1469⟩,⟨Z2287,Z5302,Z2287,Z2287⟩,⟨(R u121 (R u90 Z2976 90) 121),Z5954,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4184 u86 86),(R Z7042 u92 92),(R Z675 u46 46)⟩,⟨Z1805,(R Z4783 u78 78),(R Z7843 u46 46),Z1805⟩,⟨(R u79 Z2446 79),Z5508,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3254,Z6206,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,(R Z6524 u92 92),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z4410,(R Z7268 u46 46),(R u68 Z999 68)⟩,⟨Z1984,(R Z5091 u86 86),Z1984,Z1984⟩,⟨(R u120 Z2705 120),Z5706,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z249,Z3786,Z6745,Z249⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4578 u106 106),Z7463,(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2157 u46 46),Z5219,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u120 Z2895 120),Z5797,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4012 u78 78) u106 106),Z6860,(R Z518 u15 15)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z4689,(R (R Z7719 u46 46) u92 92),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2328,Z5430,Z2328,Z2328⟩,⟨(R u121 Z3027 121),(R Z6014 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4226,(R Z7073 u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1837 4),(R Z4820 u78 78),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2482,(R Z5543 u106 106),Z2482,Z2482⟩,⟨Z3331,(R Z6278 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3637,(R (R Z6586 u46 46) u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1081,Z4485,Z7302,Z1081⟩,⟨Z2014,(R Z5132 u86 86),Z2014,Z2014⟩,⟨(R u53 Z2736 53),Z5724,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3835,Z6774,(R u4 Z335 4)⟩,⟨(R u90 Z1339 90),Z4597,(R (R Z7535 u46 46) u95 95),(R u90 Z1339 90)⟩,⟨Z2215,Z5256,Z2215,Z2215⟩,⟨(R u57 Z2921 57),Z5820,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4046 u78 78),Z6917,(R u4 Z564 4)⟩,⟨(R u1 Z1663 1),Z4726,(R Z7763 u46 46),(R u1 Z1663 1)⟩,⟨(R Z2398 u78 78),Z5462,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 Z3071 64),Z6070,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4324,(R (R Z7124 u46 46) u92 92),(R u96 Z803 96)⟩,⟨(R u53 Z1879 53),(R Z4852 u78 78),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5564,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,Z6330,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3707,(R Z6640 u46 46),(R u68 Z163 68)⟩,⟨Z1152,Z4517,(R Z7347 u92 92),Z1152⟩,⟨(R Z2053 u56 56),(R Z5159 u86 86),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2753,Z5750,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),Z3878,Z6799,(R u68 Z373 68)⟩,⟨(R (R Z1389 u92 92) u95 95),Z4625,(R Z7599 u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2241,Z5277,Z2241,Z2241⟩,⟨(R u121 Z2939 121),Z5845,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4154 u86 86),(R (R Z6988 u46 46) u92 92),(R u79 Z637 79)⟩,⟨Z1750,(R (R Z4762 u78 78) u86 86),(R Z7794 u95 95),Z1750⟩,⟨Z2429,Z5486,Z2429,Z2429⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6138,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u90 Z905 90),Z4349,Z7175,(R u90 Z905 90)⟩,⟨Z1925,(R Z4871 u78 78),Z1925,Z1925⟩,⟨Z2608,Z5586,Z2608,Z2608⟩,⟨Z3456,(R Z6414 u95 95),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R Z6480 u46 46),(R u65 Z21 65)⟩,⟨Z968,Z4388,(R Z7240 u92 92),Z968⟩,⟨Z1969,(R Z4902 u78 78),Z1969,Z1969⟩,⟨Z2680,Z5684,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z208 65),Z3754,Z6725,(R u65 Z208 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4553 u106 106),(R Z7414 u95 95),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u57 Z2089 57),(R Z5186 u86 86),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z5780 u106 106),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z440,(R (R Z3978 u78 78) u86 86),(R Z6844 u46 46),Z440⟩,⟨Z1473,Z4669,(R (R Z7688 u92 92) u95 95),Z1473⟩,⟨(R Z2292 u106 106),Z5310,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z2999,Z5970,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z732 79),Z4193,Z7055,(R u79 Z732 79)⟩,⟨Z1815,(R Z4805 u78 78),Z1815,Z1815⟩,⟨Z2459,Z5527,Z2459,Z2459⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z6218 u46 46),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3586,Z6539,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z4416,Z7275,(R u68 Z1012 68)⟩,⟨Z1990,(R Z5100 u86 86),Z1990,Z1990⟩,⟨Z2716,(R Z5710 u106 106),Z2716,Z2716⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3792,Z6751,(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1274 121),(R Z4582 u106 106),Z7476,(R u121 Z1274 121)⟩,⟨(R Z2161 u46 46),Z5224,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u120 Z2904 120),Z5802,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4025 u78 78),(R Z6878 u46 46),(R u79 Z532 79)⟩,⟨Z1564,Z4698,(R (R Z7728 u46 46) u92 92),Z1564⟩,⟨Z2342,Z5446,Z2342,Z2342⟩,⟨(R u121 Z3037 121),Z6022,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z758,Z4233,(R Z7078 u46 46),Z758⟩,⟨(R u68 Z1853 68),(R Z4825 u78 78),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2489,(R Z5548 u106 106),Z2489,Z2489⟩,⟨Z3339,Z6298,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3647,(R Z6594 u95 95),(R u4 Z149 4)⟩,⟨Z1093,Z4493,(R Z7316 u46 46),Z1093⟩,⟨Z2022,(R (R Z5138 u86 86) u106 106),Z2022,Z2022⟩,⟨(R u117 Z2740 117),Z5731,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3854,Z6780,(R u4 Z345 4)⟩,⟨Z1344,Z4602,(R Z7561 u46 46),Z1344⟩,⟨Z2221,Z5261,Z2221,Z2221⟩,⟨(R u57 Z2927 57),Z5826,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4122 u86 86),Z6927,(R u68 Z581 68)⟩,⟨(R u65 Z1698 65),Z4730,(R Z7773 u95 95),(R u65 Z1698 65)⟩,⟨Z2402,(R Z5470 u106 106),Z2402,Z2402⟩,⟨Z3092,Z6082,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z819 1),(R Z4329 u106 106),(R Z7140 u95 95),(R u1 Z819 1)⟩,⟨(R u53 Z1887 53),(R Z4858 u78 78),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5569,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,Z6337,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3713,Z6654,(R u68 Z167 68)⟩,⟨Z1156,Z4522,Z7357,Z1156⟩,⟨(R u120 Z2059 120),(R Z5165 u86 86),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u53 Z2761 53),(R Z5754 u106 106),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,Z3882,(R Z6809 u95 95),Z387⟩,⟨(R Z1393 u95 95),Z4637,Z7613,(R Z1393 u95 95)⟩,⟨Z2247,Z5284,Z2247,Z2247⟩,⟨(R u121 Z2943 121),Z5852,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4164 u86 86),(R (R Z7005 u46 46) u95 95),(R u79 Z641 79)⟩,⟨(R Z1763 u106 106),(R Z4769 u78 78),Z7803,(R Z1763 u106 106)⟩,⟨Z2433,Z5491,Z2433,Z2433⟩,⟨Z3158,Z6174,Z3158,Z3158⟩⟩,⟨⟨Z935,Z4360,(R Z7184 u46 46),Z935⟩,⟨(R Z1946 u46 46),(R Z4876 u78 78),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2613,Z5661,Z2613,Z2613⟩,⟨Z3471,Z6424,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R (R Z6500 u92 92) u95 95),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4394,(R (R Z7244 u46 46) u92 92),(R u4 Z976 4)⟩,⟨Z1973,(R (R Z5063 u86 86) u106 106),Z1973,Z1973⟩,⟨(R u120 Z2693 120),Z5691,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3762,Z6733,(R u65 Z218 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4561 u106 106),(R Z7436 u92 92),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u57 Z2099 57),Z5210,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2843 117),(R Z5787 u106 106),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z464 u26 26),(R Z3992 u78 78),(R Z6851 u95 95),(R Z464 u26 26)⟩,⟨(R Z1497 u95 95),Z4673,(R (R Z7700 u92 92) u95 95),(R Z1497 u95 95)⟩,⟨(R Z2316 u46 46),Z5420,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 Z3003 57),Z5989,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4198,Z7060,(R u79 Z738 79)⟩,⟨(R u4 Z1822 4),(R Z4811 u78 78),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2463,Z5533,Z2463,Z2463⟩,⟨(R u64 Z3270 64),Z6226,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3594,(R Z6556 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z4469,(R Z7287 u46 46),(R u53 Z1032 53)⟩,⟨Z2003,(R Z5108 u86 86),Z2003,Z2003⟩,⟨(R u53 Z2724 53),(R Z5715 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3803,(R Z6760 u46 46),(R Z303 u15 15)⟩,⟨(R u121 Z1280 121),(R Z4586 u106 106),(R Z7483 u46 46),(R u121 Z1280 121)⟩,⟨Z2196,Z5229,Z2196,Z2196⟩,⟨(R (R u120 Z2909 120) u128 128),Z5808,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4037 u78 78),Z6893,(R u4 Z548 4)⟩,⟨(R (R Z1576 u15 15) u32 32),Z4705,(R Z7735 u95 95),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2347,Z5452,Z2347,Z2347⟩,⟨(R u121 Z3041 121),Z6042,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4246,(R Z7098 u95 95),(R (R Z782 u15 15) u32 32)⟩,⟨(R u68 Z1860 68),(R Z4843 u78 78),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2498,Z5552,Z2498,Z2498⟩,⟨Z3353,Z6309,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3674,(R Z6614 u46 46),(R u4 Z153 4)⟩,⟨Z1101,Z4505,(R Z7328 u46 46),Z1101⟩,⟨Z2026,(R Z5146 u86 86),Z2026,Z2026⟩,⟨(R u117 Z2744 117),Z5737,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3862,(R Z6784 u95 95),(R u4 Z352 4)⟩,⟨Z1353,Z4612,Z7575,Z1353⟩,⟨Z2226,(R Z5268 u106 106),Z2226,Z2226⟩,⟨(R u121 Z2931 121),Z5835,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4134 u86 86),(R Z6942 u46 46),(R Z595 u92 92)⟩,⟨Z1720,(R (R Z4753 u78 78) u86 86),(R Z7782 u95 95),Z1720⟩,⟨Z2407,Z5474,Z2407,Z2407⟩,⟨(R Z3102 u92 92),Z6092,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z859,Z4336,Z7149,Z859⟩,⟨(R u117 Z1907 117),(R (R Z4862 u78 78) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2576,Z5574,Z2576,Z2576⟩,⟨Z3427,Z6350,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3721,(R Z6673 u46 46),(R u68 Z171 68)⟩,⟨Z1167,Z4530,(R Z7367 u95 95),Z1167⟩,⟨(R u120 Z2064 120),(R Z5171 u86 86),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z5761 u106 106),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z396 1),Z3886,(R Z6820 u95 95),(R u1 Z396 1)⟩,⟨(R (R Z1417 u26 26) u32 32),Z4644,(R (R Z7639 u46 46) u92 92),(R (R Z1417 u26 26) u32 32)⟩,⟨Z2264,Z5291,Z2264,Z2264⟩,⟨(R u57 Z2947 57),Z5860,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z655,(R Z4168 u86 86),Z7011,Z655⟩,⟨Z1787,(R (R Z4774 u78 78) u106 106),(R Z7812 u46 46),Z1787⟩,⟨Z2438,Z5496,Z2438,Z2438⟩,⟨(R Z3206 u128 128),Z6184,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z945,Z4366,(R Z7193 u95 95),Z945⟩,⟨(R Z1950 u46 46),(R Z4883 u78 78),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2639,(R Z5666 u106 106),Z2639,Z2639⟩,⟨Z3489,(R Z6434 u46 46),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3503,(R Z6460 u95 95),(R u1 Z9 1)⟩,⟨Z954,Z4377,Z7220,Z954⟩,⟨Z1959,(R Z4891 u78 78),Z1959,Z1959⟩,⟨Z2661,Z5672,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),Z3732,(R Z6692 u46 46),(R u1 Z176 1)⟩,⟨(R Z1179 u95 95),Z4544,(R Z7384 u46 46),(R Z1179 u95 95)⟩,⟨(R u120 Z2070 120),(R Z5177 u86 86),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2806,(R Z5769 u106 106),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),(R Z3934 u106 106),(R Z6831 u92 92),(R u65 Z422 65)⟩,⟨Z1450,Z4653,(R (R Z7656 u46 46) u95 95),Z1450⟩,⟨Z2276,Z5298,Z2276,Z2276⟩,⟨(R u57 Z2954 57),Z5868,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z664,(R Z4180 u86 86),Z7028,Z664⟩,⟨Z1799,(R Z4779 u78 78),Z7830,Z1799⟩,⟨(R u79 Z2443 79),Z5502,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R u64 Z3219 64),(R Z6198 u95 95),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R Z6514 u92 92),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z4402,(R Z7260 u95 95),(R u4 Z986 4)⟩,⟨Z1979,(R Z5071 u86 86),Z1979,Z1979⟩,⟨Z2701,Z5700,Z2701,Z2701⟩⟩,⟨⟨Z243,Z3782,Z6740,Z243⟩,⟨(R u57 Z1250 57),(R Z4569 u106 106),(R Z7456 u95 95),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),Z5215,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2848 117),Z5794,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4005 u78 78),Z6857,(R Z514 u15 15)⟩,⟨Z1509,Z4685,(R (R Z7708 u46 46) u92 92),Z1509⟩,⟨Z2322,Z5426,Z2322,Z2322⟩,⟨(R u57 Z3014 57),Z6006,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4217,Z7069,(R u79 Z749 79)⟩,⟨(R u4 Z1833 4),(R Z4817 u78 78),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 Z2474 64),Z5540,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3323,Z6262,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,(R Z6581 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),Z4478,Z7297,(R u117 Z1067 117)⟩,⟨Z2010,(R Z5114 u86 86),Z2010,Z2010⟩,⟨(R u53 Z2731 53),Z5720,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3823,Z6769,(R u79 Z327 79)⟩,⟨(R (R u90 Z1336 90) u92 92),Z4593,(R Z7519 u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2210,(R Z5248 u106 106),Z2210,Z2210⟩,⟨(R u57 Z2917 57),Z5816,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4042 u78 78),Z6910,(R u4 Z560 4)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z4723,(R Z7744 u46 46),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R Z2395 u106 106),Z5457,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u64 Z3064 64),(R Z6058 u92 92),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4314,(R Z7118 u92 92),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1871,(R (R Z4849 u78 78) u106 106),Z1871,Z1871⟩,⟨(R Z2506 u128 128),Z5559,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3375,Z6321,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3690,Z6630,(R u68 Z160 68)⟩,⟨Z1140,Z4512,(R Z7343 u92 92),Z1140⟩,⟨Z2032,(R (R Z5155 u86 86) u106 106),Z2032,Z2032⟩,⟨(R u117 Z2750 117),Z5744,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3875,Z6790,(R u68 Z367 68)⟩,⟨Z1381,Z4620,(R Z7588 u95 95),Z1381⟩,⟨Z2238,(R Z5274 u106 106),Z2238,Z2238⟩,⟨(R u121 Z2936 121),Z5841,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z619,(R (R Z4149 u86 86) u106 106),Z6972,Z619⟩,⟨Z1736,(R (R Z4759 u78 78) u86 86),(R Z7789 u95 95),Z1736⟩,⟨Z2418,Z5481,Z2418,Z2418⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6129,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z888 u26 26),Z4344,Z7164,(R Z888 u26 26)⟩,⟨(R u117 Z1917 117),(R Z4868 u78 78),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2585,Z5580,Z2585,Z2585⟩,⟨Z3451,(R Z6386 u46 46),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3531,Z6470,(R u1 Z15 1)⟩,⟨Z964,(R Z4384 u106 106),(R Z7234 u46 46),Z964⟩,⟨Z1965,(R Z4896 u78 78),Z1965,Z1965⟩,⟨Z2666,Z5678,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3738,Z6718,(R u65 Z202 65)⟩,⟨Z1183,Z4549,(R Z7393 u46 46),Z1183⟩,⟨Z2078,(R Z5182 u86 86),Z2078,Z2078⟩,⟨(R u53 Z2820 53),(R Z5776 u106 106),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3962,(R Z6839 u95 95),(R u65 Z430 65)⟩,⟨Z1470,Z4665,(R Z7678 u46 46),Z1470⟩,⟨(R Z2289 u106 106),Z5304,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2977 121),Z5958,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4185 u86 86),(R Z7044 u95 95),(R Z676 u46 46)⟩,⟨Z1808,(R Z4799 u78 78),Z7846,Z1808⟩,⟨(R u79 Z2447 79),Z5521,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R Z3258 u128 128),Z6208,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,(R Z6526 u92 92),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),Z4412,Z7269,(R u68 Z1002 68)⟩,⟨Z1986,(R Z5095 u86 86),Z1986,Z1986⟩,⟨Z2707,Z5707,Z2707,Z2707⟩⟩,⟨⟨Z250,Z3787,Z6746,Z250⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4579 u106 106),Z7471,(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2158 u46 46),Z5220,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u120 Z2897 120),Z5799,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4016 u78 78),(R Z6870 u46 46),(R u79 Z525 79)⟩,⟨(R u96 Z1530 96),Z4690,(R (R Z7723 u46 46) u92 92),(R u96 Z1530 96)⟩,⟨Z2330,Z5443,Z2330,Z2330⟩,⟨(R u121 Z3028 121),(R Z6016 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4228,Z7074,(R (R u79 Z755 79) u95 95)⟩,⟨(R u4 Z1838 4),(R Z4821 u78 78),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2484,(R Z5544 u106 106),Z2484,Z2484⟩,⟨Z3333,(R Z6280 u46 46),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,(R (R Z6588 u46 46) u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1082,Z4486,(R Z7303 u46 46),Z1082⟩,⟨Z2016,(R Z5135 u86 86),Z2016,Z2016⟩,⟨(R u117 Z2737 117),Z5725,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3837,(R Z6775 u46 46),(R u4 Z339 4)⟩,⟨(R (R u90 Z1340 90) u92 92),Z4598,(R Z7536 u95 95),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2216,Z5257,Z2216,Z2216⟩,⟨(R u57 Z2922 57),Z5821,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4047 u78 78),Z6919,(R u4 Z566 4)⟩,⟨(R u65 Z1689 65),Z4727,(R Z7764 u46 46),(R u65 Z1689 65)⟩,⟨(R (R Z2399 u78 78) u106 106),Z5463,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3072,Z6074,Z3072,Z3072⟩⟩,⟨⟨(R u96 Z804 96),Z4325,(R Z7125 u92 92),(R u96 Z804 96)⟩,⟨(R u53 Z1881 53),(R Z4853 u78 78),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5565,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3388,(R Z6333 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3708,Z6642,(R u68 Z164 68)⟩,⟨Z1153,Z4518,(R Z7348 u92 92),Z1153⟩,⟨(R Z2055 u56 56),(R Z5162 u86 86),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u53 Z2758 53),Z5751,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3879,Z6801,(R u68 Z377 68)⟩,⟨(R (R Z1390 u92 92) u95 95),Z4626,(R Z7600 u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2242,Z5278,Z2242,Z2242⟩,⟨(R u121 Z2940 121),Z5846,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4158 u86 86),(R Z6992 u95 95),(R u79 Z638 79)⟩,⟨(R Z1760 u106 106),(R (R Z4765 u78 78) u86 86),Z7797,(R Z1760 u106 106)⟩,⟨Z2430,Z5487,Z2430,Z2430⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6150,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z913 u86 86),Z4350,(R Z7177 u92 92),(R Z913 u86 86)⟩,⟨Z1931,(R Z4873 u78 78),Z1931,Z1931⟩,⟨Z2609,Z5654,Z2609,Z2609⟩,⟨Z3458,(R Z6416 u95 95),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,Z6482,(R u65 Z22 65)⟩,⟨Z969,Z4390,(R Z7241 u92 92),Z969⟩,⟨Z1970,(R Z4903 u78 78),Z1970,Z1970⟩,⟨Z2681,Z5685,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z212 65),Z3756,Z6726,(R u65 Z212 65)⟩,⟨(R u96 Z1213 96),(R Z4554 u106 106),Z7416,(R u96 Z1213 96)⟩,⟨(R u57 Z2091 57),(R Z5190 u86 86),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z5781 u106 106),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z447,(R Z3982 u78 78),Z6845,Z447⟩,⟨Z1481,Z4670,(R (R Z7693 u46 46) u92 92),Z1481⟩,⟨Z2293,Z5311,Z2293,Z2293⟩,⟨(R u57 Z3000 57),Z5974,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4194,(R Z7057 u92 92),(R u79 Z733 79)⟩,⟨Z1816,(R Z4806 u78 78),Z1816,Z1816⟩,⟨(R u64 Z2460 64),Z5529,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R Z3263 u95 95),(R Z6220 u46 46),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3589,Z6549,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),Z4417,(R Z7279 u46 46),(R u68 Z1015 68)⟩,⟨Z1992,(R Z5101 u86 86),Z1992,Z1992⟩,⟨(R u53 Z2721 53),(R Z5711 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3799,(R Z6755 u95 95),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1276 121),(R Z4583 u106 106),(R Z7479 u46 46),(R u121 Z1276 121)⟩,⟨(R Z2162 u46 46),Z5226,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u120 Z2906 120) u128 128),Z5804,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4028 u78 78),Z6886,(R u79 Z538 79)⟩,⟨Z1566,Z4701,(R Z7730 u92 92),Z1566⟩,⟨Z2344,Z5447,Z2344,Z2344⟩,⟨(R u121 Z3038 121),Z6030,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z773,Z4241,Z7079,Z773⟩,⟨(R u68 Z1854 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2491,(R Z5549 u106 106),Z2491,Z2491⟩,⟨Z3341,Z6302,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3649,Z6602,(R u4 Z150 4)⟩,⟨Z1098,Z4501,Z7320,Z1098⟩,⟨Z2023,(R Z5141 u86 86),Z2023,Z2023⟩,⟨(R u117 Z2741 117),Z5732,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3858,Z6781,(R u4 Z346 4)⟩,⟨Z1346,Z4604,(R Z7562 u46 46),Z1346⟩,⟨Z2222,Z5265,Z2222,Z2222⟩,⟨(R u57 Z2928 57),Z5827,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4129 u86 86),(R Z6928 u46 46),(R u68 Z583 68)⟩,⟨(R u65 Z1700 65),Z4731,(R Z7777 u95 95),(R u65 Z1700 65)⟩,⟨Z2403,(R Z5471 u106 106),Z2403,Z2403⟩,⟨(R Z3099 u128 128),(R Z6086 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4330 u106 106),(R (R Z7141 u46 46) u95 95),(R u65 Z840 65)⟩,⟨(R u117 Z1900 117),(R (R Z4859 u78 78) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5570,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,Z6338,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3716,(R Z6658 u46 46),(R u68 Z168 68)⟩,⟨Z1158,Z4526,(R Z7358 u46 46),Z1158⟩,⟨Z2060,(R Z5166 u86 86),Z2060,Z2060⟩,⟨(R u53 Z2762 53),(R Z5758 u106 106),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3883,Z6810,(R u1 Z389 1)⟩,⟨Z1403,Z4639,Z7616,Z1403⟩,⟨Z2248,Z5285,Z2248,Z2248⟩,⟨(R u121 Z2944 121),Z5854,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4165 u86 86),(R Z7006 u95 95),(R Z650 u78 78)⟩,⟨(R Z1764 u106 106),(R Z4770 u78 78),Z7805,(R Z1764 u106 106)⟩,⟨(R u79 Z2434 79),Z5492,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u64 Z3169 64),Z6176,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z938,Z4361,Z7185,Z938⟩,⟨Z1947,(R Z4880 u78 78),Z1947,Z1947⟩,⟨Z2623,Z5662,Z2623,Z2623⟩,⟨Z3472,Z6426,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R Z6502 u92 92),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z4396,(R Z7245 u92 92),(R u4 Z978 4)⟩,⟨Z1974,(R Z5064 u86 86),Z1974,Z1974⟩,⟨Z2694,Z5692,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z219 65),Z3763,Z6735,(R u65 Z219 65)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4562 u106 106),(R (R Z7440 u46 46) u92 92),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u121 Z2121 121),Z5211,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2844 117),(R Z5788 u106 106),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z466 u26 26),(R Z3994 u78 78),(R (R Z6852 u46 46) u95 95),(R Z466 u26 26)⟩,⟨Z1498,Z4674,(R (R (R Z7701 u46 46) u92 92) u95 95),Z1498⟩,⟨(R Z2318 u46 46),Z5422,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 Z3010 57),Z5990,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z740 79),Z4200,Z7062,(R u79 Z740 79)⟩,⟨(R u4 Z1825 4),(R Z4812 u78 78),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 Z2464 64),Z5534,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R u64 Z3276 64),Z6234,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3595,Z6560,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),Z4470,(R Z7288 u46 46),(R u53 Z1038 53)⟩,⟨Z2004,(R Z5109 u86 86),Z2004,Z2004⟩,⟨(R u53 Z2725 53),(R Z5716 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3805,Z6761,(R u79 Z315 79)⟩,⟨(R u90 Z1319 90),(R Z4588 u106 106),(R Z7484 u46 46),(R u90 Z1319 90)⟩,⟨Z2198,Z5230,Z2198,Z2198⟩,⟨(R (R u120 Z2910 120) u128 128),Z5809,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4038 u78 78),Z6896,(R u4 Z551 4)⟩,⟨(R (R Z1578 u15 15) u32 32),Z4706,(R Z7736 u95 95),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2376,Z5453,Z2376,Z2376⟩,⟨Z3050,Z6046,Z3050,Z3050⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4248,(R Z7103 u46 46),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1862 68),(R Z4844 u78 78),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2501 u128 128),Z5554,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3355,Z6310,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,(R Z6616 u46 46),(R u4 Z154 4)⟩,⟨Z1129,Z4506,(R Z7334 u95 95),Z1129⟩,⟨Z2027,(R Z5147 u86 86),Z2027,Z2027⟩,⟨(R u117 Z2745 117),Z5738,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3866,Z6785,(R u4 Z353 4)⟩,⟨Z1355,Z4613,(R Z7578 u92 92),Z1355⟩,⟨Z2232,(R Z5269 u106 106),Z2232,Z2232⟩,⟨(R u121 Z2932 121),Z5836,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,(R Z4136 u86 86),Z6946,Z599⟩,⟨Z1724,(R (R Z4754 u78 78) u86 86),(R (R Z7783 u46 46) u95 95),Z1724⟩,⟨Z2409,Z5476,Z2409,Z2409⟩,⟨(R (R Z3103 u92 92) u128 128),Z6094,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z864,Z4337,Z7153,Z864⟩,⟨(R u117 Z1909 117),(R (R Z4863 u78 78) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2581,Z5575,Z2581,Z2581⟩,⟨Z3428,Z6354,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3722,(R Z6674 u46 46),(R u68 Z172 68)⟩,⟨Z1174,Z4533,(R Z7373 u46 46),Z1174⟩,⟨Z2065,(R Z5172 u86 86),Z2065,Z2065⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z5765 u106 106),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3887,Z6824,(R u1 Z398 1)⟩,⟨(R Z1419 u32 32),Z4646,(R Z7640 u92 92),(R Z1419 u32 32)⟩,⟨Z2267,Z5292,Z2267,Z2267⟩,⟨(R u57 Z2948 57),Z5861,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z657,(R Z4169 u86 86),Z7013,Z657⟩,⟨Z1788,(R Z4775 u78 78),(R Z7819 u46 46),Z1788⟩,⟨Z2439,Z5497,Z2439,Z2439⟩,⟨(R Z3207 u128 128),Z6186,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z947,Z4368,(R Z7198 u46 46),Z947⟩,⟨Z1951,(R Z4884 u78 78),Z1951,Z1951⟩,⟨Z2649,(R Z5667 u106 106),Z2649,Z2649⟩,⟨Z3491,(R Z6436 u46 46),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39164 ok39164)
