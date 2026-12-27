import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s17795 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 104460248924174) (lf 90117) (lf 90117)) (node (lf 94905178124558541550600218) (lf 6174670918) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 111830139851395718072385586) (lf 131952938975276)) (node (node (lf 7748434236364146507923) (lf 15234465860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 51132458688525) (lf 1007675) (lf 112162266251316)) (node (node (lf 56628540153895) (lf 855785088431357966) (lf 56628540153895) (lf 56628540153895)) (lf 12618104419557713788950) (lf 3424565) (lf 8855419042361449857082)) (node (node (lf 12550840499) (lf 82469546819606) (lf 12550840499) (lf 12550840499)) (lf 811051) (lf 3424615) (lf 9298113888429124780108))) (node (node (node (lf 122887) (lf 846759199962005526) (lf 122887) (lf 122887)) (lf 103916399665325) (lf 8121131109) (lf 12080021550)) (node (node (lf 5972893719) (lf 6789077436038792790028) (lf 5972893719) (lf 5972893719)) (lf 44535523106831) (lf 2089087) (lf 9150539922645040398388)) (node (node (lf 3154485291) (lf 675621314140225556) (lf 3154485291) (lf 3154485291)) (lf 104576584816600607743361050) (lf 3547567) (lf 14362001486)) (node (node (lf 103916265447589) (lf 792723700545093668) (lf 103916265447589) (lf 103916265447589)) (lf 8389533805) (lf 3252619) (lf 1080983764853276750))) (node (node (node (lf 9887652990688889487364) (lf 1022420480646676518) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 69823216672815) (lf 16443547861) (lf 16643981358)) (node (node (lf 1269909) (lf 828739303424589836) (lf 1269909) (lf 1269909)) (lf 6107586579) (lf 3293443) (lf 136351656640566)) (node (node (lf 90673421238059478307651620) (lf 855765297624760340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 811043) (lf 3457359) (lf 125358687682646)) (node (node (lf 93696104730989123407855654) (lf 96763197816880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16980484301) (lf 3441023) (lf 8855419057754612645974))) (node (node (node (lf 1204243) (lf 103360737361980) (lf 1204243) (lf 1204243)) (lf 47834057990211) (lf 16712130775) (lf 981902372551442478)) (node (node (lf 1288063580033433614) (lf 81370034634766) (lf 1288063580033433614) (lf 1288063580033433614)) (lf 51133264076821) (lf 3326229) (lf 131953878499386)) (node (node (lf 91277957943850287122169894) (lf 6936804516513626652694) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 16175128805) (lf 3211609) (lf 139653278580836)) (node (node (lf 9076653868811560468630) (lf 103360267599932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114718439) (lf 981879282806931500) (lf 9372081032898448162936)))) (node (node (node (node (lf 548875) (lf 6644531214) (lf 548875) (lf 548875)) (lf 103916399648923) (lf 2007251) (lf 918828887218683948)) (node (node (lf 10182981059645284720644) (lf 15234433104) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 51132727140365) (lf 2056379) (lf 119858847760436)) (node (node (lf 88859811120685952352403462) (lf 104458302767118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 135254360342678) (lf 3473719) (lf 9372062984415078187066)) (node (node (lf 12550824099) (lf 828747000005984282) (lf 12550824099) (lf 12550824099)) (lf 1941731) (lf 3391851) (lf 9298140910026889052236))) (node (node (node (lf 204817) (lf 124804636737558) (lf 204817) (lf 204817)) (lf 12685058221) (lf 8389566549) (lf 12482723886)) (node (node (lf 1269787) (lf 675616916093714444) (lf 1269787) (lf 1269787)) (lf 62127843434573) (lf 17114718399) (lf 9372026952319524274228)) (node (node (lf 3154468875) (lf 738671708118220820) (lf 3154468875) (lf 3154468875)) (lf 51133398294605) (lf 3260741) (lf 16107044942)) (node (node (lf 134702591025317) (lf 792724800056721446) (lf 134702591025317) (lf 134702591025317)) (lf 7315693645) (lf 3187075) (lf 1144052852273938510))) (node (node (node (lf 13758472331) (lf 124806381469744) (lf 13758472331) (lf 13758472331)) (lf 12819316918) (lf 2023543) (lf 954875276826345518)) (node (node (lf 12684845197) (lf 855760901188861964) (lf 12684845197) (lf 12684845197)) (lf 14295916691) (lf 3383707) (lf 9298113876334496874550)) (node (node (lf 103915728511141) (lf 81370035027988) (lf 103915728511141) (lf 103915728511141)) (lf 1859747) (lf 3244369) (lf 138552827412566)) (node (node (lf 101717107957927) (lf 96763197980720) (lf 101717107957927) (lf 101717107957927)) (lf 7584211047) (lf 3211649) (lf 9372062999808240975958))) (node (node (node (lf 5570207763) (lf 103360737509436) (lf 5570207763) (lf 5570207763)) (lf 5302231115) (lf 17114783927) (lf 1080983764853276718)) (node (node (lf 8338730055520019054755) (lf 846759197344448526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 102762974726248130400632852) (lf 3195173) (lf 9150503897146556252218)) (node (node (lf 62125695688749) (lf 828744800982728726) (lf 62125695688749) (lf 62125695688749)) (lf 2040039) (lf 3440987) (lf 139653412798566)) (node (node (lf 94300641405253634983526424) (lf 104458973904958) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 7583965233) (lf 8043591158634331406380) (lf 846753702403866636)))) (node (node (node (node (lf 1597579) (lf 1022420479438716948) (lf 1597579) (lf 1597579)) (lf 9224218816401005428890) (lf 2023603) (lf 9150503889449974857772)) (node (node (lf 1237015) (lf 675616911396028428) (lf 1237015) (lf 1237015)) (lf 100344827939109294114947084) (lf 8389501021) (lf 138550545711156)) (node (node (lf 15436529831) (lf 5906137102) (lf 15436529831) (lf 15436529831)) (lf 1549287205854937112) (lf 3359035) (lf 117661435084876)) (node (node (lf 33538930286613) (lf 855768596964950042) (lf 33538930286613) (lf 33538930286613)) (lf 1958091) (lf 3539307) (lf 9372026965513663807564))) (node (node (node (lf 1006739467) (lf 124804905173018) (lf 1006739467) (lf 1006739467)) (lf 1564735) (lf 7852433461) (lf 13690830894)) (node (node (lf 6107389979) (lf 738667309266403340) (lf 6107389979) (lf 6107389979)) (lf 1513271052884099088) (lf 8523817073) (lf 112162400469046)) (node (node (lf 12550758563) (lf 792714903646765076) (lf 12550758563) (lf 12550758563)) (lf 1794263) (lf 3227975) (lf 117661971955796)) (node (node (lf 9002857885867424759956) (lf 7010609521500759752752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7315497005) (lf 3416479) (lf 9150566961834990714964))) (node (node (node (lf 5301723147) (lf 124806381666352) (lf 5301723147) (lf 5301723147)) (lf 17047216310) (lf 8121147447) (lf 1135019264605519918)) (node (node (lf 103364428988556) (lf 76971183226892) (lf 103364428988556) (lf 103364428988556)) (lf 14698569923) (lf 3326217) (lf 9372080996614564446262)) (node (node (lf 6936768500368374268044) (lf 6789095455934860443670) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 107598678076771388835266596) (lf 3473749) (lf 131956025983066)) (node (node (lf 135802505339063) (lf 101160439021624) (lf 135802505339063) (lf 135802505339063)) (lf 8523735143) (lf 14227767303) (lf 9298239996915272777818))) (node (node (node (lf 10403094675) (lf 124807320993854) (lf 10403094675) (lf 10403094675)) (lf 13758980291) (lf 8121147481) (lf 1135043453861691438)) (node (node (lf 99517413499043) (lf 792718200033984526) (lf 99517413499043) (lf 99517413499043)) (lf 134154714497172) (lf 3440941) (lf 1135009369000886330)) (node (node (lf 1966257) (lf 855766397941694486) (lf 1966257) (lf 1966257)) (lf 136355549855972) (lf 3318163) (lf 138555109113976)) (node (node (lf 16644513974) (lf 104459510874174) (lf 16644513974) (lf 16644513974)) (lf 958515) (lf 7822257251347178405932) (lf 124803965648908)))) (node (node (node (node (lf 106501) (lf 124804502519828) (lf 106501) (lf 106501)) (lf 68723570860085) (lf 1728691) (lf 8043744281021662281772)) (node (node (lf 14362534034) (lf 76971988074508) (lf 14362534034) (lf 14362534034)) (lf 129756131049612) (lf 1139548161054703804) (lf 1144013269854961716)) (node (node (lf 3288670245) (lf 6174736398) (lf 3288670245) (lf 3288670245)) (lf 1794139) (lf 3506491) (lf 136353133035596)) (node (node (lf 93091568025198314593337364) (lf 84668569911322) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1663147) (lf 3391859) (lf 1135023662652096590))) (node (node (node (lf 11476885643) (lf 1022420480512458788) (lf 11476885643) (lf 11476885643)) (lf 4228341807) (lf 16712114357) (lf 14630469678)) (node (node (lf 12550627467) (lf 792710505600253964) (lf 12550627467) (lf 12550627467)) (lf 6107603027) (lf 211114689233008) (lf 119858981978166)) (node (node (lf 33538393350181) (lf 828743701471100948) (lf 33538393350181) (lf 33538393350181)) (lf 1859683) (lf 3490125) (lf 136353669906516)) (node (node (lf 34638441930791) (lf 846773492874969136) (lf 34638441930791) (lf 34638441930791)) (lf 16175177901) (lf 3539325) (lf 9150666041026793046100))) (node (node (node (lf 5435957263) (lf 124806918537272) (lf 5435957263) (lf 5435957263)) (lf 46734412128323) (lf 7986798679) (lf 138546787237934)) (node (node (lf 4228046863) (lf 81368424022030) (lf 4228046863) (lf 4228046863)) (lf 51133264076883) (lf 3326221) (lf 117660227125306)) (node (node (lf 8707709974640019669132) (lf 6789194535126662774806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 13208400242012121219110) (lf 3424599) (lf 126459138850916)) (node (node (lf 135801968320663) (lf 101161244491832) (lf 135801968320663) (lf 135801968320663)) (lf 8523735087) (lf 1144052852273938437) (lf 9372081021903331885156))) (node (node (node (lf 12013723795) (lf 15234285636) (lf 12013723795) (lf 12013723795)) (lf 14698504331) (lf 136905708437688) (lf 102266661453876)) (node (node (lf 125355869642914) (lf 846773490995822606) (lf 125355869642914) (lf 125355869642914)) (lf 1761367) (lf 3440943) (lf 8855401027962940342330)) (node (node (lf 3959857203) (lf 82469278220310) (lf 3959857203) (lf 3959857203)) (lf 909411) (lf 3457381) (lf 1117004865827618892)) (node (node (lf 33539064487963) (lf 6174588996) (lf 33539064487963) (lf 33539064487963)) (lf 974899) (lf 116559775957036) (lf 124805575901198))))) (node (node (node (node (node (lf 90119) (lf 15234269198) (lf 90119) (lf 90119)) (node (lf 94905178115550791936065562) (lf 6174736464) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 2023669) (lf 136350985551916)) (node (node (lf 1220629) (lf 8255144004) (lf 1220629) (lf 1220629)) (lf 51132727140421) (lf 2072827) (lf 12080234548)) (node (node (lf 56628540203047) (lf 101161244229646) (lf 56628540203047) (lf 56628540203047)) (lf 12618104419007622332438) (lf 3473717) (lf 9298140900131284402234)) (node (node (lf 12148170899) (lf 6936768489915630878746) (lf 12148170899) (lf 12148170899)) (lf 614443) (lf 3457383) (lf 9150548943038434689100))) (node (node (node (lf 188423) (lf 1022420479572934678) (lf 188423) (lf 188423)) (lf 12685107381) (lf 8121131093) (lf 1144013269854748718)) (node (node (lf 3825410069) (lf 6936651388628737638412) (lf 3825410069) (lf 3825410069)) (lf 12322920481182758551622) (lf 8523735103) (lf 9298113875234985246772)) (node (node (lf 3959791659) (lf 693635711039127572) (lf 3959791659) (lf 3959791659)) (lf 12765696388194831515674) (lf 3178821) (lf 14630469710)) (node (node (lf 103916265447573) (lf 90165322743844) (lf 103916265447573) (lf 103916265447573)) (lf 7584194637) (lf 3375481) (lf 1117012562409111630))) (node (node (node (lf 9887797105876965343236) (lf 124805710381094) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 8523341879) (lf 16443547829) (lf 16912449582)) (node (node (lf 1269901) (lf 846753700323491852) (lf 1269901) (lf 1269901)) (lf 14430150867) (lf 3416479) (lf 138550679928886)) (node (node (lf 90673421238057828838834188) (lf 855765298966937620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1876195) (lf 3490127) (lf 126458199326806)) (node (node (lf 93696104730989123407855638) (lf 96762929397808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16980484269) (lf 3473791) (lf 9298140915524447191126))) (node (node (node (lf 1543675923) (lf 124807186792508) (lf 1543675923) (lf 1543675923)) (lf 56630687948871) (lf 16712130743) (lf 1080981565829988398)) (node (node (lf 2617548835) (lf 747680004065902606) (lf 2617548835) (lf 2617548835)) (lf 48933972254741) (lf 3408159) (lf 136351925076026)) (node (node (lf 91277957943850287122169870) (lf 7010591492808599076886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16711999717) (lf 3277145) (lf 131956831289446)) (node (node (lf 1515577) (lf 103359999246396) (lf 1515577) (lf 1515577)) (lf 139654084813030) (lf 1080958476085477420) (lf 138001326563388)))) (node (node (node (node (lf 548883) (lf 15234465806) (lf 548883) (lf 548883)) (lf 9224227824150620029098) (lf 2007219) (lf 7822338316140471222316)) (node (node (lf 12147925139) (lf 15234465872) (lf 12147925139) (lf 12147925139)) (lf 51132458639373) (lf 2072701) (lf 125356405981236)) (node (node (lf 12215181474) (lf 104458973855758) (lf 12215181474) (lf 12215181474)) (lf 66526426882133) (lf 3506487) (lf 9372080998813587701818)) (node (node (lf 12550824083) (lf 7010609509406131847194) (lf 12550824083) (lf 12550824083)) (lf 1941707) (lf 3441003) (lf 9298185946023162839116))) (node (node (node (lf 335889) (lf 846761398985261082) (lf 335889) (lf 335889)) (lf 16980091061) (lf 8389566517) (lf 102259816349742)) (node (node (lf 3959644179) (lf 693631312992616460) (lf 3959644179) (lf 3959644179)) (lf 44535523155985) (lf 1148555360443678910) (lf 102266795671606)) (node (node (lf 3959775267) (lf 747678908178284564) (lf 3959775267) (lf 3959775267)) (lf 68725718605909) (lf 3293509) (lf 16643981390)) (node (node (lf 134702591025301) (lf 828753597075750950) (lf 134702591025301) (lf 134702591025301)) (lf 7315693613) (lf 3219847) (lf 8855401042256591503444))) (node (node (node (lf 112711552835723) (lf 124806381568048) (lf 112711552835723) (lf 112711552835723)) (lf 139650796044470) (lf 8523817079) (lf 981896874993221678)) (node (node (lf 1220749) (lf 76970512121868) (lf 1220749) (lf 1220749)) (lf 14698602707) (lf 3211529) (lf 9150548930943806783542)) (node (node (lf 97318390243469) (lf 81369766690836) (lf 97318390243469) (lf 97318390243469)) (lf 1876069) (lf 3260753) (lf 139652339056726)) (node (node (lf 101717107957911) (lf 7010609525898806263864) (lf 101717107957911) (lf 101717107957911)) (lf 8523751535) (lf 3244417) (lf 9372081014206750490710))) (node (node (node (lf 1812127763) (lf 124807186939964) (lf 1812127763) (lf 1812127763)) (lf 6107537483) (lf 16577781943) (lf 1080990361923141678)) (node (node (lf 1351717) (lf 855766396733407246) (lf 1351717) (lf 1351717)) (lf 102762974726246480931749908) (lf 3211559) (lf 9298077849736501100602)) (node (node (lf 1450156) (lf 7010609507207108591638) (lf 1450156) (lf 1450156)) (lf 16712081637) (lf 3473755) (lf 136355548954736)) (node (node (lf 136901614297269) (lf 104459510775870) (lf 136901614297269) (lf 136901614297269)) (lf 132507124990128) (lf 100067101294636) (lf 1022420478901846028)))) (node (node (node (node (lf 1335443) (lf 855765299705135124) (lf 1335443) (lf 1335443)) (lf 9224227823600260169882) (lf 2056419) (lf 963864884029276204)) (node (node (lf 5838659603) (lf 792710503452491788) (lf 5838659603) (lf 5838659603)) (lf 100344827939107644646129676) (lf 8389369917) (lf 139650057355316)) (node (node (lf 2751782949) (lf 6174572558) (lf 2751782949) (lf 2751782949)) (lf 12691900403601495457816) (lf 3391803) (lf 119860458373196)) (node (node (lf 31339638464533) (lf 855768597770256410) (lf 31339638464533) (lf 31339638464533)) (lf 1958059) (lf 3285391) (lf 9298276018015710412876))) (node (node (node (lf 1812045835) (lf 124804905271322) (lf 1812045835) (lf 1812045835)) (lf 34638576148527) (lf 16980582645) (lf 639022)) (node (node (lf 50031738707979) (lf 738667310877016076) (lf 50031738707979) (lf 50031738707979)) (lf 1513271052884082704) (lf 8389599345) (lf 12214452278)) (node (node (lf 12550758539) (lf 792714904452071444) (lf 12550758539) (lf 12550758539)) (lf 2089179) (lf 3342663) (lf 119860995244116)) (node (node (lf 9002857884217955877012) (lf 846773491532791856) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16175177957) (lf 3441021) (lf 9298140914424935563348))) (node (node (node (lf 5301985295) (lf 846777891659677752) (lf 5301985295) (lf 5301985295)) (lf 139650796044470) (lf 8523800679) (lf 116553870327854)) (node (node (lf 1812127759) (lf 76971988533260) (lf 1812127759) (lf 1812127759)) (lf 14698569875) (lf 3195149) (lf 112162668904506)) (node (node (lf 8707709976289488486564) (lf 693636811356061718) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16443547813) (lf 3490133) (lf 136354072559706)) (node (node (lf 101717107859607) (lf 101160975892536) (lf 101717107859607) (lf 101717107859607)) (lf 7449927759) (lf 16912449541) (lf 9298276025712291807322))) (node (node (node (lf 12013707411) (lf 104460249071678) (lf 12013707411) (lf 12013707411)) (lf 14698520779) (lf 8121131065) (lf 1144052852273938478)) (node (node (lf 125905692565667) (lf 84667764260878) (lf 125905692565667) (lf 125905692565667)) (lf 134154714497172) (lf 3457325) (lf 7896161328929044070458)) (node (node (lf 16107577516) (lf 855766398478565398) (lf 16107577516) (lf 16107577516)) (lf 893027) (lf 3514795) (lf 139654620758136)) (node (node (lf 16644513972) (lf 104459779309630) (lf 16644513972) (lf 16644513972)) (lf 1007735) (lf 7896044227642150830124) (lf 124803965747212)))) (node (node (node (node (lf 172037) (lf 124804502585364) (lf 172037) (lf 172037)) (lf 68723570860077) (lf 9224480056518695862450) (lf 9298122878036193493036)) (node (node (lf 14362787991) (lf 666609715228344332) (lf 14362787991) (lf 14362787991)) (lf 129756131049612) (lf 139105000128700) (lf 7896161325630509187124)) (node (node (lf 3825541157) (lf 6789077440436839301140) (lf 3825541157) (lf 3825541157)) (lf 12765696388745191374922) (lf 3522875) (lf 138552156323916)) (node (node (lf 93091568025196665124454420) (lf 84668301574170) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 9224444023323630321834) (lf 3424627) (lf 981902372551442510))) (node (node (node (lf 13624369291) (lf 124805576163364) (lf 13624369291) (lf 13624369291)) (lf 69823216705583) (lf 16980549861) (lf 15301640238)) (node (node (lf 14698111115) (lf 792710506405560332) (lf 14698111115) (lf 14698111115)) (lf 6107619411) (lf 3162371) (lf 125356540198966)) (node (node (lf 26941055082509) (lf 846758098370002964) (lf 26941055082509) (lf 26941055082509)) (lf 827491) (lf 3359055) (lf 138552693194836)) (node (node (lf 34638441930775) (lf 846773493143404592) (lf 34638441930775) (lf 34638441930775)) (lf 16980484325) (lf 3359103) (lf 9372026969911710318676))) (node (node (node (lf 3288473613) (lf 855787289937690684) (lf 3288473613) (lf 3288473613)) (lf 55531042086981) (lf 7986798647) (lf 139646433083438)) (node (node (lf 157234323734550) (lf 81368558239758) (lf 157234323734550) (lf 157234323734550)) (lf 48933972369429) (lf 3178773) (lf 119859250413626)) (node (node (lf 8707709976289488437388) (lf 6936768487716607623190) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 108203214782563297027211302) (lf 3473751) (lf 131956697071716)) (node (node (lf 9076653869361651925158) (lf 103359462277180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449731119) (lf 1144052852273938439) (lf 9298240003512342544486))) (node (node (node (lf 14161207443) (lf 6644432964) (lf 14161207443) (lf 14161207443)) (lf 981896882577490058) (lf 1024123) (lf 7822257255745224917044)) (node (node (lf 125356406513826) (lf 855780690384781326) (lf 125356406513826) (lf 125356406513826)) (lf 48934106587159) (lf 3457327) (lf 9150548933142830039098)) (node (node (lf 3959873587) (lf 82469546655766) (lf 3959873587) (lf 3959873587)) (lf 909387) (lf 3506533) (lf 1135019264605536332)) (node (node (lf 33539064422427) (lf 5906235460) (lf 33539064422427) (lf 33539064422427)) (lf 811091) (lf 117659287601196) (lf 96763667415054))))) (node (node (node (node (node (lf 548871) (lf 15234285582) (lf 548871) (lf 548871)) (lf 94905178124557991190806554) (lf 2056437) (lf 138550008840236)) (node (node (lf 10182836929063844724740) (lf 15234367558) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 44535388872717) (lf 2089211) (lf 116560312827956)) (node (node (lf 88858040197222780681601030) (lf 855787287454646286) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14430134423) (lf 3408183) (lf 9298239979323086733370)) (node (node (lf 12550856883) (lf 7010555466210603302938) (lf 12550856883) (lf 12550856883)) (lf 109412288176133264657432618) (lf 3506535) (lf 8486484170782192386124))) (node (node (node (lf 319495) (lf 855766399216762902) (lf 319495) (lf 319495)) (lf 12685107373) (lf 8121131061) (lf 12214255662)) (node (node (lf 5972893717) (lf 675616914483101708) (lf 5972893717) (lf 5972893717)) (lf 12322920481182758551566) (lf 14093884496544902529086) (lf 8855464075059188760628)) (node (node (lf 3154468899) (lf 693635712381304852) (lf 3154468899) (lf 3154468899)) (lf 14698569883) (lf 3195205) (lf 15301640270)) (node (node (lf 134702859493557) (lf 90166128050212) (lf 134702859493557) (lf 134702859493557)) (lf 7584194605) (lf 3424633) (lf 1135039055815114830))) (node (node (node (lf 9887797121270329483268) (lf 846773493613166640) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8523341871) (lf 16443416757) (lf 17046683694)) (node (node (lf 1548443) (lf 846753701665669132) (lf 1548443) (lf 1548443)) (lf 14698586323) (lf 3514795) (lf 139650191573046)) (node (node (lf 90673421238059478307602444) (lf 855765299235373076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1892579) (lf 3539279) (lf 131955757547606)) (node (node (lf 93696104730988573316399126) (lf 96763197833264) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15906480301) (lf 3506559) (lf 8855464093750886432854))) (node (node (node (lf 1812111379) (lf 103360737443900) (lf 1812111379) (lf 1812111379)) (lf 12027736550504384708614) (lf 17114783975) (lf 1117010363385823278)) (node (node (lf 11208532131) (lf 792716001010696206) (lf 11208532131) (lf 11208532131)) (lf 51132995510293) (lf 3473695) (lf 138550948364346)) (node (node (lf 91277957943849737030778894) (lf 828744800177422358) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 16712081639) (lf 3359067) (lf 136354877866086)) (node (node (lf 31339772813353) (lf 103360267681852) (lf 31339772813353) (lf 31339772813353)) (lf 1974385) (lf 98967589650476) (lf 124803965108236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1022413882368851988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 9224227824150620029082) (lf 2023651) (lf 8043699245025388494892)) (node (node (lf 14295670933) (lf 15234465880) (lf 14295670933) (lf 14295670933)) (lf 59929625468941) (lf 8389566557) (lf 131953475846196)) (node (node (lf 15436406946) (lf 104459779162126) (lf 15436406946) (lf 15436406946)) (lf 66526426882073) (lf 3522871) (lf 13690847308)) (node (node (lf 1482805) (lf 846761397039104026) (lf 1482805) (lf 1482805)) (lf 1941675) (lf 3457387) (lf 9371972922318135263308))) (node (node (node (lf 335897) (lf 1022421579353014298) (lf 335897) (lf 335897)) (lf 16980091053) (lf 7852564565) (lf 1080966172666970158)) (node (node (lf 6107127827) (lf 693631313797922828) (lf 6107127827) (lf 6107127827)) (lf 62127843418129) (lf 8523849849) (lf 9150422830154240180278)) (node (node (lf 3959775243) (lf 6936768486617095995412) (lf 3959775243) (lf 3959775243)) (lf 68725718605901) (lf 3342661) (lf 16912449614)) (node (node (lf 6936804533563976614036) (lf 855775194840023078) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8389501005) (lf 3375485) (lf 9150548947436481200212))) (node (node (node (lf 13758734477) (lf 124806381633584) (lf 13758734477) (lf 13758734477)) (lf 139650796044470) (lf 8121147495) (lf 1035940071326973998)) (node (node (lf 1548437) (lf 76971183210508) (lf 1548437) (lf 1548437)) (lf 14430134467) (lf 3227913) (lf 9298122883533751631926)) (node (node (lf 130304007577765) (lf 81370035126292) (lf 130304007577765) (lf 130304007577765)) (lf 13134604257418382426180) (lf 3391829) (lf 125358956118106)) (node (node (lf 105015777091751) (lf 855785090176237624) (lf 105015777091751) (lf 105015777091751)) (lf 7584211023) (lf 3277185) (lf 8855473103149164445786))) (node (node (node (lf 5570224147) (lf 103360737542204) (lf 5570224147) (lf 5570224147)) (lf 6107553867) (lf 16577650871) (lf 1135033558256893998)) (node (node (lf 55528894341157) (lf 82467935666190) (lf 55528894341157) (lf 55528894341157)) (lf 16376307922) (lf 3309863) (lf 954865381221711930)) (node (node (lf 16107577516) (lf 846759198686937110) (lf 16107577516) (lf 16107577516)) (lf 1974501) (lf 3490139) (lf 138554572243056)) (node (node (lf 12416630964) (lf 104459779211326) (lf 12416630964) (lf 12416630964)) (lf 958563) (lf 102266124582956) (lf 76972458278924)))) (node (node (node (node (lf 1597603) (lf 1022421578950361108) (lf 1597603) (lf 1597603)) (lf 1548349) (lf 1859795) (lf 7896161321232462676012)) (node (node (lf 5838921751) (lf 76970377461772) (lf 5838921751) (lf 5838921751)) (lf 15839371466) (lf 114852565098911132447113276) (lf 9371864822732938641460)) (node (node (lf 3288670247) (lf 5906235406) (lf 3288670247) (lf 3288670247)) (lf 1549304248486510616) (lf 3440955) (lf 125358016593996)) (node (node (lf 33538661720085) (lf 84667764604954) (lf 33538661720085) (lf 33538661720085)) (lf 1859787) (lf 3482023) (lf 9372081008709192351820))) (node (node (node (lf 1812062219) (lf 1022413883442593828) (lf 1812062219) (lf 1812062219)) (lf 4228341815) (lf 16712114405) (lf 14227767342)) (node (node (lf 12550627475) (lf 792710504794947596) (lf 12550627475) (lf 12550627475)) (lf 1728595) (lf 1729451534465302640) (lf 116560447045686)) (node (node (lf 1417261) (lf 828743699860488212) (lf 1417261) (lf 1417261)) (lf 2089175) (lf 3440973) (lf 125358553464916)) (node (node (lf 9002857885867424645268) (lf 846773491667009584) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16980517101) (lf 3473789) (lf 9150611997831264501844))) (node (node (node (lf 1140973581) (lf 855785090914435128) (lf 1140973581) (lf 1140973581)) (lf 4765294659) (lf 8523800663) (lf 131948912164910)) (node (node (lf 4228079639) (lf 76971720179724) (lf 4228079639) (lf 4228079639)) (lf 8043744303020015894674) (lf 3244301) (lf 12482887738)) (node (node (lf 8707655931444491223180) (lf 7010510428015306260502) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1099008066820260004) (lf 3359063) (lf 138553095848026)) (node (node (lf 135802102669463) (lf 101161244327992) (lf 135802102669463) (lf 135802102669463)) (lf 7449927727) (lf 16912449543) (lf 9372081016405773746266))) (node (node (node (lf 14161191059) (lf 124807321157694) (lf 14161191059) (lf 14161191059)) (lf 13758980235) (lf 8120901689) (lf 100067638165556)) (node (node (lf 125906229436579) (lf 84668569567246) (lf 125906229436579) (lf 125906229436579)) (lf 134154714497172) (lf 3522861) (lf 8043735281518988918842)) (node (node (lf 1466419) (lf 855766398747000854) (lf 1466419) (lf 1466419)) (lf 893003) (lf 3375461) (lf 139654889193596)) (node (node (lf 1531963) (lf 104459779375166) (lf 1531963) (lf 1531963)) (lf 974947) (lf 112161729380396) (lf 124804502028302)))) (node (node (node (node (lf 303109) (lf 124804502618132) (lf 303109) (lf 303109)) (lf 68723570810925) (lf 2007157) (lf 8855419034664868462636)) (node (node (lf 117659959222418) (lf 666609716033650700) (lf 117659959222418) (lf 117659959222418)) (lf 129756131049612) (lf 139105000063164) (lf 8043735278220454035508)) (node (node (lf 3825606697) (lf 675621312529612820) (lf 3825606697) (lf 3825606697)) (lf 12765696388745191374874) (lf 3309885) (lf 139651667968076)) (node (node (lf 93091568025198314593222676) (lf 84668570009626) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1941613) (lf 3473779) (lf 1117010363385823310))) (node (node (node (lf 909820593553113227) (lf 124805576261668) (lf 909820593553113227) (lf 909820593553113227)) (lf 8523341883) (lf 16980549845) (lf 15435874350)) (node (node (lf 14698373275) (lf 828739301813977100) (lf 14698373275) (lf 14698373275)) (lf 5839151171) (lf 3227907) (lf 126456051843126)) (node (node (lf 33538124849165) (lf 846758099712180244) (lf 33538124849165) (lf 33538124849165)) (lf 843875) (lf 3408207) (lf 139652204838996)) (node (node (lf 31339772698647) (lf 96761721421872) (lf 31339772698647) (lf 31339772698647)) (lf 15906676941) (lf 3383707) (lf 9298276022413756923988))) (node (node (node (lf 5435957261) (lf 103360737345596) (lf 5435957261) (lf 5435957261)) (lf 11953868503918561476612) (lf 7986667575) (lf 1080980466318344238)) (node (node (lf 157234323734542) (lf 81369229328398) (lf 157234323734542) (lf 157234323734542)) (lf 51133264076869) (lf 3195157) (lf 125356808634426)) (node (node (lf 26941189316623) (lf 7010555464011580047382) (lf 26941189316623) (lf 26941189316623)) (lf 16040911015) (lf 3490135) (lf 136354743648356)) (node (node (lf 9076653869361651925142) (lf 103359999148092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16175194343) (lf 11543101484) (lf 9298276037806919712880))) (node (node (node (lf 12013756563) (lf 15234367556) (lf 12013756563) (lf 12013756563)) (lf 51132458688581) (lf 1040507) (lf 8855274923874838855732)) (node (node (lf 125356406571173) (lf 96762929217550) (lf 125356406571173) (lf 125356406571173)) (lf 48934106488855) (lf 3522863) (lf 9298122885732774887482)) (node (node (lf 3691405331) (lf 82469278318614) (lf 3691405331) (lf 3691405331)) (lf 909355) (lf 3539301) (lf 7896161338824648720460)) (node (node (lf 94905178124558541550665770) (lf 6174670916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 811059) (lf 119858310889516) (lf 103360737280014))))) (node (node (node (node (node (lf 155659) (lf 15234433038) (lf 155659) (lf 155659)) (lf 105016045559963) (lf 2007267) (lf 139649520484396)) (node (node (lf 10182981044251920580612) (lf 15234465862) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 59929625501773) (lf 2056411) (lf 117659824472116)) (node (node (lf 88859811120682653817520134) (lf 103358791122958) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16577650839) (lf 3424567) (lf 9372026955618059157562)) (node (node (lf 12282388627) (lf 6936804518712649908250) (lf 12282388627) (lf 12282388627)) (lf 1958125) (lf 3359083) (lf 9150566957436944203852))) (node (node (node (lf 581639) (lf 124804636639254) (lf 581639) (lf 581639)) (lf 16980091067) (lf 8389566565) (lf 1116992771199516718)) (node (node (lf 5973155865) (lf 675616915288408076) (lf 5973155865) (lf 5973155865)) (lf 12322920480632667160590) (lf 17114783935) (lf 9150611980239078457396)) (node (node (lf 3959808043) (lf 693635712649740308) (lf 3959808043) (lf 3959808043)) (lf 1126020317460381850) (lf 3227973) (lf 15435874382)) (node (node (lf 101716973625493) (lf 90166128148516) (lf 101716973625493) (lf 101716973625493)) (lf 8389501029) (lf 3449251) (lf 1135043453861691470))) (node (node (node (lf 11610988683) (lf 1022420481317765168) (lf 11610988683) (lf 11610988683)) (lf 140200551866551) (lf 9298276040562678857908) (lf 112155421147182)) (node (node (lf 12684845205) (lf 846753701934104588) (lf 12684845205) (lf 12684845205)) (lf 14295916739) (lf 3547567) (lf 1116992771199713334)) (node (node (lf 97318390292645) (lf 81369229721620) (lf 97318390292645) (lf 97318390292645)) (lf 1859779) (lf 3211601) (lf 136353804124246)) (node (node (lf 105015777091763) (lf 96763197915184) (lf 105015777091763) (lf 105015777091763)) (lf 1957999) (lf 3539327) (lf 9298239994716249522262))) (node (node (node (lf 3422724115) (lf 124807186874428) (lf 3422724115) (lf 3422724115)) (lf 1663051) (lf 17114783959) (lf 1135024762163740718)) (node (node (lf 12013838499) (lf 828744798566531086) (lf 12013838499) (lf 12013838499)) (lf 102762974726248130400632900) (lf 3522847) (lf 139650460008506)) (node (node (lf 1450033) (lf 828744800714293270) (lf 1450033) (lf 1450033)) (lf 1974503) (lf 3391835) (lf 138553901154406)) (node (node (lf 66524279136309) (lf 103360267747388) (lf 66524279136309) (lf 66524279136309)) (lf 7584210993) (lf 7527082324569524437036) (lf 1022407284762116108)))) (node (node (node (node (lf 1335435) (lf 846758100450377748) (lf 1335435) (lf 1335435)) (lf 9224227824150619963546) (lf 2023635) (lf 8855355984270085161004)) (node (node (lf 116560313360530) (lf 666609712007069708) (lf 116560313360530) (lf 116560313360530)) (lf 100344827939109294114947140) (lf 8389566525) (lf 136351522422836)) (node (node (lf 126456052375714) (lf 4698177550) (lf 126456052375714) (lf 126456052375714)) (lf 66526426865689) (lf 3277113) (lf 116561923440716)) (node (node (lf 33538930286643) (lf 846761398515499034) (lf 33538930286643) (lf 33538930286643)) (lf 1958115) (lf 3506539) (lf 9298194953222417596492))) (node (node (node (lf 9740061028098951397380) (lf 124804905074714) (lf 9740061028098951397380) (lf 9740061028098951397380)) (lf 1135011022429913260) (lf 7852564533) (lf 1116994970222805038)) (node (node (lf 3959644171) (lf 693631314603229196) (lf 3959644171) (lf 3959644171)) (lf 1513254010252525584) (lf 8523849841) (lf 9371783759039157452854)) (node (node (lf 12550774955) (lf 792714902975676436) (lf 12550774955) (lf 12550774955)) (lf 68725718556749) (lf 3211591) (lf 17046683726)) (node (node (lf 9002857885867424759972) (lf 828759094633889840) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8389500973) (lf 3391869) (lf 9298122900026426048596))) (node (node (node (lf 5301739535) (lf 96763667775536) (lf 5301739535) (lf 5301739535)) (lf 17047216314) (lf 8121147479) (lf 1080976068271767598)) (node (node (lf 1548429) (lf 76971720081420) (lf 1548429) (lf 1548429)) (lf 14430134419) (lf 3260681) (lf 9371909859828724056118)) (node (node (lf 103915728511117) (lf 6493947550754970746902) (lf 103915728511117) (lf 103915728511117)) (lf 13134604257418382426148) (lf 3424597) (lf 126458467762266)) (node (node (lf 105015777091735) (lf 855785090444673080) (lf 105015777091735) (lf 105015777091735)) (lf 7584210991) (lf 14227767301) (lf 9150666044325327929434))) (node (node (node (lf 10134659219) (lf 124807186972732) (lf 10134659219) (lf 10134659219)) (lf 6107521035) (lf 2039929) (lf 1135039055815114798)) (node (node (lf 88253503491431971867082756) (lf 82468740972558) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14295908500) (lf 3391789) (lf 1080966172667134010)) (node (node (lf 16107577516) (lf 846759199492243478) (lf 16107577516) (lf 16107577516)) (lf 2040049) (lf 3539291) (lf 139654083887216)) (node (node (lf 136351858475188) (lf 104459779227710) (lf 136351858475188) (lf 136351858475188)) (lf 958547) (lf 7527109346167288709164) (lf 124803965550604)))) (node (node (node (node (lf 106663500726410) (lf 124804502421524) (lf 106663500726410) (lf 106663500726410)) (lf 33539064504365) (lf 1859763) (lf 8855392013067104190508)) (node (node (lf 12215050386) (lf 76971719639052) (lf 12215050386) (lf 12215050386)) (lf 13758972044) (lf 139105000128748) (lf 1080962874132250676)) (node (node (lf 3825541159) (lf 6174670862) (lf 3825541159) (lf 3825541159)) (lf 1549304248486494232) (lf 3473723) (lf 131955086458956)) (node (node (lf 93091568025198314593337380) (lf 84668301475866) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1859755) (lf 3359091) (lf 1117009263874179150))) (node (node (node (lf 10403029131) (lf 846766896543399972) (lf 10403029131) (lf 10403029131)) (lf 69823216705591) (lf 16712114389) (lf 14362001454)) (node (node (lf 14698111123) (lf 792710504929165324) (lf 14698111123) (lf 14698111123)) (lf 5839167571) (lf 211114689265776) (lf 117659958689846)) (node (node (lf 24741897609229) (lf 828743701202665492) (lf 24741897609229) (lf 24741897609229)) (lf 17047437526) (lf 3457357) (lf 131955623329876)) (node (node (lf 1499191) (lf 846773492338098224) (lf 1499191) (lf 1499191)) (lf 16175177933) (lf 3506557) (lf 9298194957620464107604))) (node (node (node (lf 3288473615) (lf 124806918340664) (lf 3288473615) (lf 3288473615)) (lf 14161633475) (lf 8523800631) (lf 136347495546926)) (node (node (lf 4228079631) (lf 675621309442588686) (lf 4228079631) (lf 4228079631)) (lf 1744981) (lf 3260685) (lf 116560715481146)) (node (node (lf 8707709976289488486540) (lf 747680007689912342) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 13208400242012121219142) (lf 3408215) (lf 139652607492186)) (node (node (lf 100617327796375) (lf 101161244426296) (lf 100617327796375) (lf 100617327796375)) (lf 8523735119) (lf 17046683655) (lf 9372026978707803340900))) (node (node (node (lf 10403111059) (lf 104460249169982) (lf 10403111059) (lf 10403111059)) (lf 14698504387) (lf 13872496543863466033208) (lf 9371765743541136310324)) (node (node (lf 125906229502117) (lf 855775192826560526) (lf 125906229502117) (lf 125906229502117)) (lf 16376307860) (lf 3408175) (lf 9150539925943575281722)) (node (node (lf 3691421747) (lf 82468741349398) (lf 3691421747) (lf 3691421747)) (lf 892971) (lf 3424613) (lf 1080976068271784012)) (node (node (lf 33539064487979) (lf 5369282628) (lf 33539064487979) (lf 33539064487979)) (lf 974931) (lf 11543363628) (lf 124804636262414)))) (node (node (node (node (lf 565253) (lf 828744801452490774) (lf 565253) (lf 565253)) (lf 1423171021246464044) (lf 8389599349) (lf 9150566939844758159404)) (node (node (lf 1677910037) (lf 666609716838957068) (lf 1677910037) (lf 1677910037)) (lf 15839371404) (lf 1139548161054703804) (lf 8412670159695316156468)) (node (node (lf 1400875) (lf 675621313871790100) (lf 1400875) (lf 1400875)) (lf 12765696388745191309338) (lf 3350935) (lf 14227767374)) (node (node (lf 101716973740197) (lf 84668570075162) (lf 101716973740197) (lf 101716973740197)) (lf 7584194661) (lf 3506547) (lf 1135024762163740750))) (node (node (node (lf 1155085) (lf 846767996055027750) (lf 1155085) (lf 1155085)) (lf 4228309039) (lf 16980549813) (lf 16107044910)) (node (node (lf 981886983751221386) (lf 828739302619283468) (lf 981886983751221386) (lf 981886983751221386)) (lf 6107586627) (lf 3260675) (lf 131953610063926)) (node (node (lf 90671650296583557193433100) (lf 846758099980615700) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 811075) (lf 3440975) (lf 119861129461846)) (node (node (lf 34638307581975) (lf 96762392510512) (lf 34638307581975) (lf 34638307581975)) (lf 15906676909) (lf 3408255) (lf 9372081013107238862932))) (node (node (node (lf 5436219409) (lf 124807186776124) (lf 5436219409) (lf 5436219409)) (lf 11953940565910645915652) (lf 17114800375) (lf 1117009263874179118)) (node (node (lf 157234323701774) (lf 81369766199310) (lf 157234323701774) (lf 157234323701774)) (lf 64327672078421) (lf 3277077) (lf 126456320278586)) (node (node (lf 34637770711055) (lf 792716003963699222) (lf 34637770711055) (lf 34637770711055)) (lf 1108016365720846502) (lf 3539287) (lf 138553766936676)) (node (node (lf 9076626847213796245654) (lf 103360267583548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17114734831) (lf 918828887084220460) (lf 9372081028500401651824))) (node (node (node (lf 14161240211) (lf 15234433092) (lf 14161240211) (lf 14161240211)) (lf 42336231399437) (lf 1007707) (lf 9371783757939645825076)) (node (node (lf 1368103) (lf 846777889042399246) (lf 1368103) (lf 1368103)) (lf 12618104419557713788998) (lf 3375413) (lf 9371909862027747311674)) (node (node (lf 12282405043) (lf 82469546754070) (lf 12282405043) (lf 12282405043)) (lf 811083) (lf 3408231) (lf 9150539935839179931724)) (node (node (lf 94905178124558541550665754) (lf 6174736452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 679987) (lf 125355869110316) (lf 124807186710542))))))
set_option maxRecDepth 524288 in
private def p17795 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15041524a2b877610ec24b4a1985722856136831a94230b9c2a785688b7b096c1a645b1874e12522d5c127040916a6090857686af09ac1ab45a7885e2ab22d2c48114fd162613485888b4308e4508459f88f628aa2cec123151d165e19e8a488b2b11645334593890228622c8c485154916362408a148b1711f4551457389022a0227ec3cf149909e61e2827886af11fc27e4201890208021a6c33b0699021600d808481df0cf41ab401d803a03ba12ec01f04b9097e00f825e8083006402040438032010a022c0190089041e0128106820b00940824109804a0422044c01b0111021e00d808684cb009c1324359867a0d62277c5b109dd15362d8854c8aab16f42c5454b8b7a1552006c593001914a62c9852889af164c26b45318b26152a25ec5a10979149e2d085268a431684298450d8a42143227ac52109e9139e29084e68abb15cc2ae45538ae6154a29cc5730a7115de2ca858c8ae3169c2d245018b4e14022a7c5a70a9d14b62d385768a3f147c29645338a3e14ca28ec5710a3913b62b884ec8a4b16ac29244bb8b5212ea200c59f0801163e2ce84008b17165c20043858b220e12268c58f0709132e2c58384805f134401744bf899600ba006c4bf00191306260800c897b12f4006451b8a36148455ec5c709492aee11e80b103fe0ffc23e820107060fe41be84a5157316fc2b3c5b10ace0c8a0fec48103f90816240820483ff12040ff42038902080a24ac47b0929129623e84a4863f11fc18f432388fe0c8a18dc47f06350c7623f831c864311fc190434f86760d3a1a8c33b06a12aae2428aaa8b0312142c0420f8912083a24fc483093d29662418a589437120c50d4a3d891228f2255c4850955084e2448212864f121c193449b8906126a074c34901d10d7e1a2835e84171224105420d89120832108c48904211276241849c8933120c24c44978906125a381c47b0e0529a62438a68951f086c05883ef141112ee25d800c859f1db432181690c090b3616682cf002d00f61cb803c940f0294547403d872a00f4529454388fa0f5c15284a5140e150a381c47f09021c0a55bc3ab01da0502230c461156b10dc23c4ab3886e0bca558c76704c61d22557c33d07aa116c0818358955b0cec2ba834e9557117c2c04aa98a2a1174283c0950b4e141c0e145038a0613ce2ca84f2954f09b45054a15824e2852552c2470b012a8e15d831c8a8316542a04aa18902049c11981fc953f065c2bcc5790b2a140a54ec5770b4e13c254dc39307d52a6627d8516945328a4200458187be12aa29fc5810b4e14fa54bc5950af12a5611e82430d5513362d084cd005d2a0e0178a8301dd2a4e2bb85a70b6516662d8859908012a4654885ed04321792548c21b043a19e2547c01f05c60c5c0438a8d8ac213762d584dc95171dd411d86429513169c2834a87885e166e2d3859b0801292622c82ff14920d5a542c54709a716ac2694a8389d2132a267c02f099e158a540c1230436080253fc20114f20c8a53ec1e105ef01dc04c42ef85de102417b420f844a083a53dc18b031209c253cc51b0a4215ba53bc48508ca0f8425541c588ba0712521c487148529d62418a428ab3169c2ac4589879a0aa41c28589054529ce2b9854294e3148428d4a6f8a12160e2ca8582948b120411b8a4494db12040bd823503f929ae51385ac8a7716f429d4a4b867a292a534c395082a0c9a0e2c0950389299e131835694cb089c244849c94c702544ba4a61830a0942502c48902660844502818914bf062c13a4a238912126c24e840b14450b46267802e826712241cc813102660b422c4c5890b6214f22d7c2bb060116362c683848987130c2d74a5d87720a6a2c3c5870ab1296e1e2804d02ad15962de856494b310f424d4a57844e122450d4a5580ee0272163c2c70592005a2c3c5a70b810d6e19e835a8adb0d141a4810c899313242c38384898b13142b64279809a056213bc5b10acd09d613c8277002d09c613a8271002d2896512856694a70d1c1a480168a6f165429b4a51878a28e227ec2b906520c6a263c4c709f913e627c8a4f8b4e1602526c12102d20582506ca0d0709292e131835a9493160c2ca855a948f0e142b585950b1929160bd81fc948710f424b4a418aca16f42d644fb8b2a13ea51fc06f011d133e2c984ce86bb0d7408641b581ca03ea0d6c1cf03d901d60d6840b036901ce03a8073083528f60c0820a83bb05fc0ee4a3b81ca03e251cc489025e0e6a000c00900020b8c12e4a3780120004172825c946b053c0b94a3383e207b421c81b28a23032c06781b289d316ac27443f188f60fbc18f81ff0aca0fc426485ad09290fbe23d85110a32132426285ad0ada0c7418f83ef06ea1252518c23900a60372517c483077610ec24c4a2d88fa115c12184a4945728ac24a85ad099214442cb81fd07021002515c37306ee10040fe8a298b36169c28a4a278b7a1442512c4c30b7d284e19d842f0756284a511c38d041528860c081b2943f11b420d4a1d890e09cc1934a1b8782127250cc0b104090d561a18354942f16fc289c5b10a2528560bc81fc942703b41a8420f825e083a508c0b1024e0c741ff8204941f0e142df8a0d8b621622505c47f05720cac18d4a0988fe02c410045bb8b7a16ea24fc43d093d281e26285c4940b0c9c20c821085a30c9c16882d3002d) (ReplayFast.packedGroup 6 0x27525d9c2b90641095e12b82d484131064104832686b70f4c1318a7306b5004600882d49763160c1ad4baf939224cc17189c0975b13ec2844bab94522ba25d4c0eb074e109c1a74ba78772013413c829b01e209c2528c27314a12e9600a8b70974706045624ba1809a0a5a581c26d16062bba5bcc48116f1185e1da83c30c2d2e7e0908ab6973b2c8c1c98b6e9737117c2554b99893a126c1c3840309552e5e1d483ab0c152e5627d83cf00a6059407f835e96b305e410b8b58972710bc28b8a97069d2c161ed8b04899b06142664313814a0c4a560c44f15812bee22e8afa86f311f41bc4589874616222d0c4810b412cbe22e8b2e971f05ec5c74b7187c22dc20a2c0a302890076089801c963308ac58c4b6d873e2db25a2c38916892cfe0f58b3e8b2b0f4c2ca460f8742183a2c8c4690b212e46072810a971f048c11b81fc96e311945b84b6f848e2d9253dc27114f602d41084087814a021a5b3c22d093903de22180f716dd2d2e53c8202968f2894252446b88d60d7a5a1c5990a0a0702266cac502d5097605384cc800b007c29384cd000a097256ec3870726054a01cc03b00720e6a188c2dd05060c4412e4a3989122b724ddc37d0b0603ba4dccac5147226de05c80b514a50a3e134828e936b10cc53349b3876a29d20b1c3cf02c50fce1fa83f30709260e24d8433087e1a3a4adc05311f524b618282f7064d165e1318596813f027c5a3407d80fe01f247cc28902b700c40ad4529877a2d9a0adc055008501c6294806f12b601c44c180d311f105460a8838d02b514a649689b50a5226ca4dac92d137201844d989b5136e2e3c5a549b9814a26e2294c2e513750c46294831086270c4c5a18560971f0a0c4dd4b8d80ba0a140214b8b8066010a5c4c2c5064d2e1e23484aa83a30a7c04c41c780de02620d4c1d1038e106a0cfc1a9033e106a5c2c00b000e0a2c26c804286a70a2c021414580ca064c042413f827e0ddc0a241b586a606d2043c087151a0c42182c30500f602625c1c01f05a12b7e1e1840715bd2d161cb8b44970307ac5ba4b4596ea056200ec19500392a0e0718a828113022425f44dd899a12fc26a84dd1689022626e808896ff006c00f881696fb069c5ba4b7b80ca281a5bcc5770a2e080a41ac3e9106913fe51384fe96ef0e0c1904b7586860d2407d4a818752096c5404563880e125a05dc56f14e207fa05bc0bb016e005a267c4cf062114a6294856296e710f45334b7182160d7a5b7c3bd06a92db6210834c96d70aec1914b5f84b62d7a57cca4d065a2be22cac33d0b292da620c83250266084a5b3c44106a9060e0c1807303652d960c2820a96c715dc2c74b61952e15aa5afc34d051e14e42bd4b5d8a820a8a5adc17f08352d6609181fc96af060c04581b096ab0b145674b53811a0bba0eec46303d60772082c15f02090a7e03d807908350a5e14f838b052d2d460c4813104212d2e12a808716960972000c00100852d3e0d3808e89b3097428f84d8969b0e1c1c8829a9697147c2704b3f82fe2cfa5a4c5830b1d01f603e841a968f018c04340e781ce03ea5a2c085000e01020e5c1d50396106a596cb2d010d2d0e26e8086968304bc56282250302062407d8158967f118c0ed4a9195221a4430282170dc92cf608a81068d4310b421784210d412cee514858c8d9b114422786cc9673068c0f9401d81c600720a5c14b01f12cde0318a06943f12240c28a1e966b0914599c3d909492cc61c6821095fb10a457e4b2f856e2bea547c429151d2c860c2824716422c8a1a8c3a906a12cb626b84de965709ac1494b1588c62c52594c17703852c9e0908aee964b04bc112820a964711a412384aa96430e4c1094b1588722c5258fc0ed085e0d3a58ec1770b350fe61fc84a4963708642c64b19887e126228ec51d09812c5e11c81270b252c560f58478962715bc5388592962305fc0f581ae961f02c4101460f875a183a586c2b906390d4612d835095e709445794b0b844628f2579c22315e52c2613683db054d2c1e1f0835e960b014c13481651607131c1c24b0186fe0c6a57ac42b075e2bd257fc3d714592bf61d6849495f70254180c30b06012be61d68a4086f3115c2b484c50b3617141bc8a2c8c1f0ebc3074af788b629be0818aaf14de070257ac21d09292bce0c0820c8b530f6c2d44af184da09ac3bb4a6d8246086c5364aef80a60f6c0b14acd959a0c022d7c0950b5d1eae15d82b90f552bb604a845d0b5d2bae136805307b60a92574c17b03fd2b3e2228ace95cf06040d84ac5844a2b1217fc2b705fd2b961398ad695c7048c0bc820295c30f0c56fc22d09312b760c0841a95b704bc51e4ad98152084a56bc3c5009a0a6a56ac4310b35161e2c3830095a72a5c1a64ad1858a0bb2502c0bd14092b3e04682f4959b15742004a1188420aec1858a1095970ff42c94ac9816207fa563c25d0a3e00ba17fc30b05fd284612d8a10958b04bc1084ac384460842539c26d057615fc2c2827714e6157419182a701a60c0a560c2bb0616282c17f85590ad1146e11e851b15752afe0bc81fe8b4f03b42d34aad85860bb22dec3a90b7928461948a1106ad2a962df8aa384ee0d5a520ca4109292a3e1d7849495030d3417385530af50eee1dd8a74949309b45248a0a94ff15042b54a678782125a526c2bb065a09ac18d4a498ad6)) (q (ReplayFast.packedGroup 6 0x3094607cbf3186230dc2118451066630e46078ba10bf930e615b8aa0986f2fcc61b8bf105f208d404a81f5036e1d54169824912e930c65f982b71872108c0068c310eae2b94607860698732fc417c800d03ea06dc61b87d505a608d404a824d12e930de15b8c31884611445504c25801a1a4a5f9cbf3182f108c00684510e960ccc39085d30e7d303e1d78c3897e70cd41988423001a11443ab82b915412f7e3ab832b06521dd45f8871c971f014c4864b778a2a080a574c68d0c4205a42f24aa583ce1882550c23516ed17560bd8aa085cf1d84173871c8ba70ae461b42c18a2609dc16045c787ae274a2c9c3ad17bd136e24083d9024e15da1bdc42102f6079c0768b59042e0afe6188514857b120409183a50aed003600684ad057a08dc228817b057d0b0619183830b250afe3aa80b30b7e144c58b8642857b12b40068237094207d40db824d057a1cec162846f036e0cc43a4809b159e025434881ef03ce258a15ec4ad001a1cb457f85c10ab22cbc62041c1954a1292036cbf302990036258800d046e28bc24e849b087e0e741da83c30d1a1d6c6078600801b01b4006419785862b3a096ca710b8e146426282bb094a0dec19140b3829a1cb2036c4ad184a08540368b8f04521812036c4ad184a29c42e38c44801b12b46128c17042a114434881e7084a1cb42ea85d3046e05ec036800d0ea901b62ea85d3046e05ec57f85c10b7e1404544851317ca06640cb81c303822914036809f01c604b426d833109760af43a4400d829a17042df85011512144c5f28199032e070c0e08ae905820afc04f80e301660032612c4b1182e310c116818d182e08dc61289b3145617e460987349887310c624c22b0d19310e4d9822b0d09305e60b8423095a11446218c230ea9310e60b8423095a11446214c4795a6163a621c215046e310c2df8c4595fe1cb2621c17b17ca0adc620c3310e91305e1158c17045a3096258868d042a18045c78c3f14561d6a60bc22b045a0ed410a8a2b0846114460b8c43171e31042118451184a1a24615874c988717f461285f6982f0cc460b4c418e4a30fc3414c179456108c228817b18822e3c52285fb06fa0adc60b4c4194e2171c57f87250d0617dc61fc0ed07562e4a0a6c3d70949051e0a3814d07352d2619e8b49155d30f62c18aae85cf0cec12d82e6964f05a45934c3b877a09c414a4bcf80a62c22594c1e716512a8e2d78aa30aad16be228830b0b5d2dde0bd847f0162307c5e78b7680f301e404e4c27824e309a535ca6b03f930e610d8a6d14d729ac24a4c37983e2f4a61ac40918670e2c19342d3813a29541694c318a02065a174c42305d1309e1d6833d184d30be0298904985b100c2c04c2b846e304a612c23702f63092560c26d15812c062d985ad0b3615945804c29853e02725d8cbb10ab5309e0818b0496ef2ddc10249d384d2274a612c2b907ae12942df8be5042a1272611c23502f6120415c80b1183e0c8c610c38306fe28a42c94c1f846a05ec0588bb4983b08e42c64a3b9476077a60dc39f02d22c7c55bca9d156d15e60768b1f0af2066a27fc179024603b410184ff0335306611e8b58982f08f45f285bf094930565528b348733089c1cc4c138756303a608c5690635303e5ac80ed172530361da8b1898170ed424e4c09887e08ac24d4bcd8162120458b8bb50a2a2f341914c0782ce0faa602c3db04d213222b9c21b0ae62a3a601cbdd0ad516e6058832b1412146453884c50b72300a5eec26d17b9300e24a8375176530061c981569583098c5604bff873e15da587ca27161d2ff605e8ba297f70ed424b457394d615ca5fcc17b17ef2cbc15b8bf597ca155a1ccc49b0812102c05e821107320c9a5f2c4810a262f925f9ca2514292fc61e08b1897df101c24c4be597ca16625dccbb915dd2fb61148181025e26e413c80f114f529ce0588a7297970ae45e542d385a62872174c2b705d12fae15b830085370edc139829a801b003426f4be984a22c922cfc17b0852167a5f3c42908f60adc5e44be587020ff40fe459f856e167a586c32b16192ece1958bb2958706045614be388120c9a5f0c25b051d2f7e134857697bb0f6c2bb459f88ba167a5edc39902a90a46135829089fb040c27e4bd9844a28121acc3c9089a0d625ebc22314092f5600d801f05d52f4e0588bb697930cf45e444c189da13025e8c2a9051d2c4621c8b108803160c2ca42e785ce154c20042cb8596106a595c32916552db619088bf8706080245ec8bf050622f21a6c39f0572108c135825b069a2db4054857b0a72154c14982eb007e020c0684b4b969629ca5e7c51506422f361bf859a97972ed45394bc988b2166a0b0c16109f20d625e3c52d09952f160268b4c85d30c2c1744bc395322bba5dac4810ad215bc2cd8a7107020812539c329176924e605885a4926f098c5398594926b24dc49a8938977b1204058832904d62ef25e0c38b07320562008c011017d0c0622783008f170e8c1cf878a80fb01f405f48c193ae0a144604b1d88a22c725dfc26905252ef65238bb497770c2c3e54bb984ee13da4e9c3b10aed24de49c82e105ca274a49ac93505ba24da56dc22115b52ede15c826d0645250e1728942976b0ae41358320869b0ca4216839f0572096c135834d16c20c82106c2510419276601d8037053524e64ec893905c6) (ReplayFast.packedGroup 6 0x1eb2272c33308721d4c19a834d0cbe0e9c19d8439088a139415d86e30e5602c413683230ade139c518864089cb1e7437d86650162139451846f7976a0c8a272c4e304ee139423d8aa717ba049c37b47a780a60254576855f09ce037a3d1c45d18451e5e15c825b06520baa1fcc47d07ae09a42bb85170b860fe40fe477f939a0d5a338cbb10605196e23e817b14522912147c65f051e10e42eac4af0ed50a3e21c872b0efe10e4371865b051e197c338834d074e11ec19d8439088a1ce41998753154e09b42b585a90baa180a3bfc439088a1ce41a6865f0ce2049c1d3847b06761dfc3c9cc03154d1dfe32d843906661d4a338c4390c81197e21c843f0ee11686240817b012a1174566453588b224da147c439087e0a3c338843f08720a3c3ee865b087e10e422287bd0f261e9c154850b06661f4a285c50b06ad0a3e32d8439088a0a3c3bf853506661ec229ac44508721ee4196826b0f2e0f34154865f069a0e9c23d833b0872111420e840b15d614f413b85130986283418f85a1092a047c05486f7042a0842147ca0b0cb610e4147832f06661e1a147c7cf14160d341d3843914de1e8c3c382a904b60a3c29a852d0b7929be199865a8f9f282c32d843906661f3a505c34d0872282c2b58a9714bb16f438c4a0b88722a9c39549cd8ad61e6e54b85bc8cb710e43b9458b865e16f45498494888710042b5434d8872110c3ae834d088a110c39a434d869a12b42c545d5878a17522c5c40308860d3432d858a8e832ee4553465b89661d843ad83e114ee0cd419982310c761c943a0874d07b62a9c029856b0ad213ec2ac835f0b5e03fc35d81650b22049c36e458b869a110c2c584ad0ec117565e28bec8b170d34221875906661d3419a872515821d02285ca7f15d5141e5a3858a869b110c21f875e85eb0f341e7865a85cf03b403e4137826e0a4a03ec35716c20d4201cc03900f909e60bb84310b31092e2a082a68413044c5414199876a065e219849681cf039c3ba800d0dce089c517876107321d5c52b8a59093a1c7439e83b506520d343b740e7801a1b9c0738757017a11bc0db8af303de1e6c104872e81cf1cbc23781b701ce07bc3cd820881cf039c38e872f001a1b9c0db8197030209a41d6847b0c8a2fa430385a90966092c3b7419781ce1c74196872f0ad6285415d82b90e96065c39e40e7801a1b9c23d872f01ce181c1d784b30ede06dc0cc8757049609b41db864502420f6c506857f155e1da41ee816b07d5092e19d833d14161d82104c1b70c8a0944029823f120106665028273017a082409982510425039e00686e7044a04bc13c804d036e039c0798a7b14ba0662073c199009a0f145a080b5044a04bc13c8ba701ce2fa20ccc4b30edd01a615d8a14801b003417a8693084a142c3ba84b30ede01a43b08a9f0c8a0b9c5054069801a0bd434984250a161dd419d8a9f0f3606dc23781ef038605ec24081f508a2092c32281270466163428385150a022c740cc8069010e273217ac1c3001a1cf40bd848108a211140468b010eea12cc20f876f14de181c10d86450baa0b9c3b483610ec20cec28a859b056a0bd258fc3b707d5141e0bd850703f929be0e1800d0e7a0234222822914de078c0d88419159d29be00681c30e7a2c043ba84b30ede1914119817b08a229bc1b387688a0f141c28a4b018456296257dc26b0aed2a7e10c869290ab11540a64351885a0d422dec42d0b791e2e1d0878a8cc30eac58f450b838600340bd873d06f62964515821504561d843cd86930c0e127e1d58b1f01da2a7a1bdc22d0786127a173c5d5187a145a0e1c2e706660b9c1bd81c3090207d40db824914ee303c38986390e462154613874e85cf0dec25981c308460034228817b09021c743b7832f0a161d2c15b830b05ce0034228817b09021982505c3610ed1142e006850b06621d5a285c37b001a070c38e84b30ede108c228817b09020ae428587610cc319141b08b490ed10dee1bd8c0f0eaa0ccc006877506f7303c1808c090cc228ac199823506f52156119863886f70dec344479b83ce1a4a330c00d18121a4c515830110a9142e211833b04b60ea46234373866a1c42180c3c316cd070e2858afb0432070c211845102f6120418083df076e0cd41f5833302ce0dcc11a8bdf0f3619840938bc316350dce15c832b160212541b983750b3615a450543018a1612cc0e1842308a20c044e5c3330ea10dee3a6837b0bf9142e60781c30a16174e19987548a17286c10a81c306660cd45ef873e86030ae41958aa08387070c57d82190916079c0c6800d08de07d40db81ef049a08d44e5822f15ca273c195875683872bec0f3800d02f6174c5d587d5046a114419887cb056e02540e1850b0aba0c025d5cafb143628ac1168855846a00343b0837b0c0d174e2e981b703ea09342378afb031a07bc15c81e7084611440bd84811436085411a80b110aa2eaa5c7c493171d2fce2b4856f0b3629c41c0820295f72fcc57d8333181e1a225f9cc2515f72bec5f94bdf846a108c2288bf895f7108c228817b17ea124c5ef8335182e0adc57d4bdf97ea124c211800d08a205ec5ef823506622fdc60b4bf597e22fd41998755181f108c2288c2297eb2fc400687748ba7003421184510ba61ea25f9cc31181e2fcc15b842308a20ccc550868895f708d45fa8afa9863))) (q (q (ReplayFast.packedGroup 6 0x121c16540b387a60cf42658a4f0b2901d607386c480cf02cc03a806681c324f417289dc80cf019c21f85d2816701d403380e10166087c15b813706160d3421f82db07be1dfc17f82e9080a10fc1ee878e85ff10fc03a872c85b71cb415b830b05d21d9c1f082db164615ac5e986e485d30f4c2cb42db84da11fc1f08b230eda0cec1cf83cd0aee190c09386e480eb038409b84b305fe0d341d380670166107403a87290c7e1e7416d8215173a1b8203ac34d026e038425982ff0166087c3bf832b00ce100c20e85810b2208c403a870d0daa16745d085f680eb0cac1d3844f06162a9c3ce856b0ad2085454b854f0ae20ba4041807508ed0bfe17f834d074e11ec03384030166087c15b813706160cec1fb83df0666160436d86390e4608c409383db0b2e1d3c23580ff160a0c3c202c351163d0fde4e5806685ff019c2c889ca81c3019c09b840508f612cc17f83f701c210e6199872281c3019c22289cb00ce100c10f80b3026e02545f5855f09ce156c2c184fb069a0cec1ef83330b0218e4118805307b62abc07080a9174610e42fe4445816604dc0e1806706661b6a21cc12113a62bbc21c830e87ef1014059832b026e0bfc1a683a7043e10742d7855b0aae152c54b854d0986168c1748495010608541fb807583c62ea403a43f7826e087c22780b30616107423b42ff826e1014259834d074e019c059833b0d7e0f7c19983f70d661ae4312877f05fe1ac409083b717da17aa1fbc067080604dc20284b307ee1afa202c0670166087c09b830b087e1cb436185c7047e0ccc3d3875487ef09242c0430f80ce13943c2421f887e087c3a4806701660d3419d830f043e0e9c39083330e7e0bfc3bf81210e222e842fd430f861e019a104c02504110c3e19a863685b70e9c19d8128843f0cd403341298902087a092c2bb01620c8a059c2db069a02cc1d381250676111436b81290e6618d423d821e85b7111438f426185b60c8a10fc0b104da1ec428b856b02fb2c5c1ff8322828302c41368a3109c609dc289832307fe16aa092c12502530ccc0334125824a02cc09b844509661cda092c34d01660e9c111806703ea04dc19d8445031a107419a8591013611ec39985cf0ba218d439886b50e3e113c15d809507b609b402988e9092628542b585690a8215dc0a0859b054e0494094821f02fa098428e42db8ade139c07040b3887e111439d4067888a02cc39e830f05b60cbc03380b30e5d0c3e05982db083a0d3438e830f042a0a5c1d3840901921cbc50e879d0ead0c3e05982db069a0e9c19d830f0c0e0fdc3228bd70e5e048417f875687ef0b6c059830f0c0e1b9c10d824f0c8a1cbc11c8c2e861f02cc5d0871c85ff11ec3c942eb8436181a16dc0b3087e1dd2149c273052906ae22782fe834b0edc14a419f8e16070c3684067883a0d3409b806707ee11c45404067869a096c20483a90b7a15ec29c8be1110609a4149805d0aa615d409b833b031a10742038405080606ac54082eb061e11d44ea81a5033e277c4d2813d0aaa019c04284df09ae01040188912835727fc09b847505b627540d5894887bb0f74272c62f0c56197c27286d3069a0e9c23d833b01622c342b5870d0f6218c232fc43f0e3513961ee8a77066a091c317862b09ca04dc38886b10c620c2c3d3870c8c5f0ccc389462b888a1c3a272c23114ee0f76059871c828304845ee873280b7050c02d814086a32e840b540b3826e10fc1a884b10eda0d44059843f0dca04dc1a8844b087e0f742e18b350c850f761a8843f0c860d4409b843f0e5a1394225834d080e2cd42e085bf0ab209dc315871b0c5e18145d180a9176e1d54620833107ba2942317c71b08962cd42e08559048a13ec23e833b075604845ee8aef0eaa059c6208331163e0f7617f83dd156118ae54b85bd0699189e1eb83d90c55171e21f8642816704dc256823d087e0d3409b84e50b8e189c225847d067618141d581230c5e15d42de871b076e0a54133872d01660f5c507462f8b7602ca313c4b10ed9171e1a8813709ca112c1a6843f047a2e8438d872d07ae12943cd85c289cb111421f83510e7510e60b38b1e86a312b409bc43909ca1dcc3dc813706a210e43954351869a197c1d3847b067610e4222835110aa1ce4301874706621d4c1368aa70ad616a43204351887209143204137974210e422287390f7204dc2b584390c821c6432f832f0e5628643a9824510aa0a3e1988746826f1ee409b42378c4e08dc31741378dd21de454b834d06a203ac12d85370cbe0e9c23d828f067610e439583d704d204dc2c982930c06047c01f83b902b2190411084db0dc504de29b8269026e171a3bcc4390e311ba632f84390f5a0cbc3c38bd70ef21ba411e885506621e0a3dcc5bf04ee197c21c87cf09261f4c5d087b90c06086c3718bd70ea6286439547d38872111439c85c3152e0d3421c8a5c8f9f130c289834d0cbe0e9c21c841d092a1eb43e787b9065e1c623e7cba108721024301875317ae287437180a9024608f410047b98872111439c47b1824e2f723d6c4450872197c19587388f3b2a9c1958a4089cb0a3c201858104620ccc19a843909ca16443a98223069a197c1d3833b08721114205872b04da1e740548211023e1ce423d8aa70ad62f74320479d8f3a15bc27380dd01b6014c33280950c4d1e7655383230576) (ReplayFast.packedGroup 6 0x198410b8ab681cf11b4033817f01cd041612d8a1281c71914043c23d0c5102165e3866080af0ea45af4017802e1fdc00b80591051012634884ad0d1d005e04280cb010a00741ca8415072e105c1a18349068e101c17980570296030c04080cf0b2e14441938211010e201c3fa880b0ffe1fe417181950cf61a74351801704360cb402380490c15021e04280c300b2034c4184057810e015c40382fd1009015e02c80571095021e07180570fea018c403801d05c6021a071c84d101a16740318086810b103420a8309010a01741ca8389053220a4442888905fa222400e8415080e222c17680a385160b743be40858fe201643f24061885e15e202ac2fd099d0116579824c803b220400e8817072a10541cb84170712032c06080cd064e0a74417885f0af6084419c84930f1202c43754041839a12aa00ec041003a215c041811d023621240d1883a808321f400e88570146006c02084df00aa200c01084bf09a6038c41d8193028a02144178061008a0d241a3813681c721f402a801b003a215c0518803004212fc269804109be0d241a38b75031a02140308065002e20bc01b80458fde04540ad404181c6007442b80a300360b44012856d108500ae0188040803b0074424802b01c621f4269838f071201143f78597019e217c44083eb07d2124c3b64045807e041408a8044820b0d0c1a48135027603e441d401d805613a42b6884301c6134c401801d0fde00c402081350b8e041441d401d803a053c0b5401d86920d0c0a5883b0ada210c01584e910be007409a816a822b0ce44404105820a217c09e801c820b1fbc01580e309a60314417888106722e2a071c87d00ab0164401402b8ada01543f7802b10050156082884901c607c4041841706860d240a58a3306de28d2015c843004a006c02a802a820b041402b8802820b210c08a8843004a006c08284be805721fc052802b097d038e421820901c60416052887e81c7006c01581cf10e206dc01284eb029220ec0718105100505261a1834910fa12fc02e805f0fde052c424402b86860d240158113022a20ec42481490296076c3f74209904e200c0418395082a0e2420380d3105e0314061856310be0a6444082f110fe0b8419c84930f01076e0ed8547007e08240f98b45055b0dbc0b9420990fa0d0c1a281eb06e20f9443c82b10542200a0edc56103e211bc43c887f062a0be417e809b104d068e20b8407029206c45ba419f8e9a03b42fe410183b601d408085708273067c3df410f8aa61dba03ac0750ee504060ed85d503da068c08081a7021e08241cb83890b7a05640b984dd02720b7442482ad10f9137642682ad111104e61cb838902b205cc26e883d109604e430344dd90a20ab61f4876e8413076c0f681a3021e21ac42f82dd10dd043e20a8acf0e7904062e881a303b617540f6818d06860d141a4810f082a105c5198ab301f21cf409a8343069213742ce814b072a0e2414c8b7f03b60d0c1a286c50ec21da42eb876f0e3a096c43e887f1086205c3f782ad0202082226ec76f07d2174a104c0a509b9068e0ed85d503da06341a183450ba20d240878395082a0e2410a81a303422acc3158173146a04d456f82990e7a15343c582090b16168c3ca454d8fae1f7c3c8842d0a9908261a1878b0b161f643ca825b10fe082443e458b88521d842c5871c84132dfc1a187d90f2a0ab412d8843102e0294104462b8ba210540ed81ed03462acc31585d307d2167439e45d3911221f42e988188b3b1674426462b8baa1dba2d7c397082e16ba2eac36f0ba1174e171873c84671b9c11986c48ba3076c0f845cf89ea050a2e3c343069203e22d1c83d0fce0a1441d43398fde0a2443e41db8ac60e5420a83430712101c0ed87610eea0e9c2138339042a168c59c82f30e7a162c14a871c86731cbc2e3834303b61dd43b083a7081a10541cb83390b9e1d2c1848331039e1d5c5b286e7025219122e7c3450ed2098c24988868b8f219c431872f05421ffa2dec417080e14422a6c3a70b15076e1a28349021a1534206838f072a105c1c481db049e26e40b545af936e08422a6c54d071e0e241f545a386de153201ec0cb018200f22bdc38917dd02de1a48347016d158e1c485628a9b15ec3b783890b4607ac58c854c8b471dbc2d18adf0eea0d0c3b08693085e0e7c1ca8415080e16bc373821915ae1c742c582ed0e7916be3b785a3071e0e5420b83891371168e3498b7506861d8430380ed02e620d441e459d901a0b8c42445978712101c06784988af70d141a183710ae310342038478816f02dc53445538c8a05a4303414986860d240a480f88a9b1dcc25987748a73048460d451d8eea1dbc259877289cb12b42ea44e384d609b438644d78c7205a42fe4477858611da265c6e10dca12cc3714477886e287a238c23d166a285c2d5446b80de025a1f8c1c5175a05921bec9df127e0b8c4f342c1917e0fc2153c56507f62852102c26d00d229fc153412d857604b416082050b7e0df4252444582f210ac535443f88aa1292165c45905950fde10a821713050f7622984a4869b2d6450b8854863f0ae456a430f86762ffa17fc12715de2a645044291875a0cb414842e9952e198215fc32d092906260bc8b1b043210ac15f4131831204c410942db80ce07c40d842cb87a6292a10fc26d063d04de01b801681cf)) (q (ReplayFast.packedGroup 6 0x22f4144828b13a10d561cf83a50bfd0c96079835480230c9400842d5974a0b5202fc05d00be016444941c5847e071206cc56d12a623cc06c89908adb17142b688ee8b8b035c06989708b6f0aec1d4457b8d021c543698c130be915de2c4873b0e360ca43aa436b934e0dac4a64145857605122b6c0d5121514d614488a28a6319e4342867503861a3a285c389072a0a52040c417082a0202284c389072e0562283c387180108b6116863a857b02c415e44d9843a17aa25ac38b17b5109e1d0839f0ebd0fc631981690bed0dae0c989d6801f003c1b541c9839215b420d41bf837606fc4d5436b802602fa040c08114a5009601180250042238a1b2c2bb15410226044898501b2253a044c0d701a6257200dc01b01110ac61f2816e855f1d243968767099e1d5209dc3e502750a8631c86370c7a133c31941a18c0605a4320413b8a3a1394258877080ab008c02a40a3895e1b9204bca950c89018e22a8534808309ac49c400b8866299c03183350866125c1c4848308be11e404b83c3070e126c5fd833306d604ec0d0846f00820d7c283822705de0ac4150800b1222243c47682fd0e21002e00588e111b6237c46b82fd0145002e00388fd12320d941574007940e0b8c003800b09b10ac644a888f11222cdc44b42a185120a1448941a188de1284245806307e20fa425a85cd0a6210cc5fd836b034201642bc82b10542109c28589f8884f0a2414188ca87e30dac09d806305020fc438682a113850fc6031813b06d60a04219849b00b211bc38682a1019a26f44e288b7125e0b745c28a068343018c2198bfb092e28ac1e185ff066604ec1b585070af60bbc14083e90c2e1dfc30e406386d6117c219847900c6125c515849b0786068407e436b8866033c24d40638276018a020c43308be11e424b8c09070e01040f6413b88662fec24b83c302e5018e219845f08f211bc241849709360e241e180cd012e0314031894d128e24c4494889d11ba0a2c09d857a80c70fc42138a0700c60daa283c0cd0935109e4fe89f712ee0b8418943f193362454069897c86d701944a943658e2215e428385ef028218320e2c10304c6071218dc09512a9092e19584ad04960c6c26285b70b8a109c1e883650aee1d941b5875886cb12bc1b284e506c61d6a1b2c36506c21d7218dc24b095e0ae419584ad0852286418d8375092a16b42dd83d10e521cac1b287268497091425686410496091419583f10b5a159450c82450c650fc6213863a849712bc122836b0c7d071602983db038a0fc4284838304950abe141805d055e15242a3852709a628dc1a945d788161064176431385fa018c18945d589f62c9a2e9c9bb0165169e0bc85550b4d17460bc817b0ced173e521838b1711171e22a8b348b7b0aec15c86148b73014c2a145b384c608122d8c6af02ee19fa18fc31f0ad1168e5ae856a8b3b126c24e840b1661165e0bc81488b271a8435384310f6916262c487330b170cb4387458986560cbc3894587867a098c2c4422d8b0e0ccc31c834b0b1618c41cf847f0c6609b41e68bf10c42286c19d8a57045a18a42ee81230109162e31d839f08fe0cec135858b06520cb431a864316020dec52c82270c4217743148661024615d426483cd0c65162e2c584b30c85162e31d877f0c6a29d41e185dd087a09ac17682b5063615ac54b8b010cc218822c3c4b10c8913665c6828509b115ee2ef80530c110af609182bd0a2e08022bcc71702d218c22bbc4af0ec515c60bf81ae8ac708ec599427984f216fa1eec3ff03fd0f461e883dc8ac305a408a455188fe2bea0e5c1cb052d153621b853f88be11e229ac0950b0e28b2281c17715ed066e0cd85030285006600c801f177d1446214832b05722f542a885370032007c1d68b2a8a17280414288d280ab028402a42818a160a044e3828513810a0614582808a1722ec45c82831169141e3268647099e192a27fc285115109ee2088478846f08dc120823b0d5900ee01d827a884f109c2d8431f88fe0c7a13ec47b04f90976013825c888b0864222412d88aa04b217fc23905fd050611c814089d3115428340618756018219cc2a90671021e1228086822b048c08a44df87220d7a26ec42d0f2d133e1e985348307085c0c142f587960bd225fc06715cd127e0338a388933019c5ab41af80ce06ba0d9c067036506c603381b0888f019c223442f88fe2c0a1d4c23917990c2621485b88593019c28842c788f6164a138c42f093d060e21784fe8013019c0c1400587462f42001c285000a1354021800300120c220dac0670369012e16482c704e2012c14e438585760c0c58485410ab50e061c1838108fe0ae418f8c10860f267c48c80d313010aae219849885470b0c559404f84d20aac02782a4853f229414489768397032c1774097860a072c04b809b060e0a7a077c0ef0a7e0a8a1a3c9ef121a0a844f9433984d20f34151431588520cac5208bb28613007c1428ac685e705a45cf42d18552142a14cc43309350a0614489be84ff019c510427d843a0eb419d80ed0502284c13e8af50b6a13cc13f857684fb09f414585cf07090a0610e83ad0aea15f429684c909ea16cc0a1828115e909fe13f8142841310a43ce41db84762c6a0d1c1770291056e22b81230cb5053e1eb8b6282930cec5434145816204f605d831c826f235414589fa822b) (ReplayFast.packedGroup 6 0x8fc18d422b958a2984107415b8e2208ac15b815b08aa11f438c842309621c5c6058a2b18120c0411387150d0217d4369833b02f20ba42c7422b8e1e26cc38b877902b71c4411586b102b61c3c1388a2b0e2909c65a9868106f617d414c822718561b4a0adc6b108660adc14c8a2b15c2085411387150bea056c369422b8e2211e411581990e2d08ae369846304561c3c1bd8b530bea1a0410b817914562ad438a81e304e108ae369845508fa0adc219829914562b84115871506aa17d4340833b085a169a23cc227053111de16181ac86b3040c1ac84f909f9106e3218645095e18fa0e1c1c30c69105e20b82eb85d61b9a20bc4ad0cee086c30144158f761c1c1c186a8806300c400b441388c6019c0eec1d103b902de05b86b2881b0864344440787a62d8a0d7c0f903e206ba1ffc2190d550e6e2568738872f2a7c37341c38c5218940e1864081c7085c07142ab85562baa1cac223097d0e3e3d186b282c7014c27d854115d60fa40b1438988a22ca21c1c0b1085205e410c8495062a16b41c18b0e86f30b4439743718daa0aa4370434982ee0de21a2c44b16690d0e0938b1707fa154218bc3db058d0b2604a86c281df116407742b3848a16e2155ca7f00d10006000863a84f7000431541d1800207420a3c001028d039e00080e684b7000423b4039800200e20e4c001093d06a600081a8801300040044073800201ca0d9c001073506b6000841a832f08fc362417383ce140a0abc263179d054e22b8aff166a195a0a5c317151a027a08cc4af0ead001e1ff80068203240447b81bd11d502de35b86b9099e1af2006c7710d860034372408b824e2e52040c4590ba501c635385fa80cb1f845dd87be80bb102c13d40558e76011e2578736807b1c7400ec71b095e1c5a003c4590ce1000631880010a1602dc0038343068a101c1b88bfb0aed005e142805d171a2a141594001803a22340038343068a0dc41f2888b002e1fcc142805d056615242a3852709a6000200bc007068a0d0c1b8801d111a0e3c20b83890692032c061881d1066019450383eb002e052c16481f2800300045c6881d006603044194017911a11d442c4007881a101c23c836f0a16065c1c482ab0c62005c0b9803d0a122df400387ad0926096c2e68780807b065c2d7841706860d240a580cb0186011c1648100802f065c2d7838905560e5c1a183490102055c07c8153002e022c01e40178c62007400f808f152228fc038886b10c6208c41c886f002e046416e805482a7105c0d980068103065c2d7836f07120aac1a183490196030c0a98b8101f206b40238335013602020a9c0cb0a16104c318840d082a0e5c20b8389080e054c1648a3315220724433884710821ffc070815d0c9106ce0d98a9084b7096c00e4197872a10541c48407018a033406782ed052a29a40cb85770f59096e16e82e51035001e237801d10d6219c3f58007102106b65c087a682031054559838f0102096c0d68b9b0201096e00e8343010206b41b7879d047a028c12d47ad88de0074446888b103a001c3f947a78492021c3ce47998f661e643db84cf0f5d1e76237801d10ea20545bd882c8f3730b45fd449797c6125a06cc403081e30cc24b408981120fa406c431f86760c7a3c9c79300e91e5e32986808a3b1dc434881e70d8504ee28e84e5027506fe1c68a9a837306fc0dc89688f27112c22b86c0834306843b547919406253417189fc8f1f189455286408cbb1b8c0f386aa8ca71c640f386b087230e4439546498c92197415486528f170b1417841a3834615a23c3c0ed0756050a18fc31f14311e1639782630ed11e0e0c9889e8efb135c3a8477989621c623acc2bb05721cc2386c6850e72079c35a46eb8e460aa4389416982d218d2374c6890d72079c3a9469d88aa1a720d1c45d03451b463a884b30ea5174e13185d28483190c12086c28b530ebc2d4469d88ae1a72350c3cb0d411b3e35c873303861d4a365c22d0c7d1a9e0b48636845b08b432045e38246049c2f146a188aa070234ec44b0d9519fe25787448cf712b43a9440188021d3a218c48102f210c459d4677895a1b8a32fc4ad0e31196e256872a827704ec3b6464d86c61d32325c4af0ea1012e1e2804a87bb0f745b644438576110c50a464784da291c034410d821a0782077c26301dd04b60bc812c8b1b05e4212848117e5158e22e817b0b3508ee11d85630b19056e19d842d02b518ee033862b18510c9e04681ec80ff2da4193401180fe0042318c407082a0bb2317c7490db20864343460d8c1a1cea1dfc17f03610df611e86d281c303841be4325877e0c92070c0e105ba0b8449d462d928627aa315c06716b5187636781c30f9116c61d785b0827304e43f045978902165a30bc17f03d62c442318a3a8c1b17e410d86d68c1710dc5684609886e0bb22efc26d157205322e8c76b0d7e079c34645cd803a0a2c14187f087231acc0f3868284b71cdc3ad825b0e2d0c26118830887170e2c1c883ea8b8b08f43724233846608ec31f4563942e158a2d8c3a70bfd08ce122862c81c70f5c1d8812316b20fe453883f51579022604480e2812f2a54119809684ab0954132400380ba000a25ac5d10b610d6e22c835a885f0f6c21740ef87a603ba071c8fb11ca0354478408781c6021c11c86e683770f1425a829c837306ec0dc89568adb)))) (q (q (q (ReplayFast.packedGroup 6 0x2a45b8801316a2089404e82cf04f705bc472427987ca1b443aa423582f608d415d8c21024a0aec60f427596a61a22132c7530dc604a4395425f84da098c2d18b6a84af1d24321872d15620e143aa41e9844603040ecc18105b5075e1f28170832f09140cb41d382460cec23e8084839f00fc3c341c580a61bba0dec0b116950586090816083730b243a440e98912023c0c08211147a09ec07480b9059906d60bb8b4283630f041398c0b0536032424b41ad80a619020d4c1a900a61914256864283531cbc256872c830f19cc02987a882db1cbc32d872c805b00b43ab415982b21ca20aec93312560574470415f8656162a0acc72d095e1cba08cc75502321d420a3c32f065a1cca0a1c4850a690476281871a822f0c0438b819918162fec4d98c0d14560854113840302360cd408b411b86421e3208bc7110e1e0ae418c83370b0208c408b86110bde179c22780b10b19045e340856f14e22d64369411394061e444bf8a0106262532084c93f13ce25bc4f080e10625035646480d5115d041e4ce80d513e503e61dc815881cb11f422b82791459016e0d8809a8087016c0218142814f11d457640a18c861cb423480a70b0208c419a80a10dca0f7c3a48129073a049c05882bb180e0c6a053c33501421c6c13580a701ca1e9432c86f107460f3c092856b0ade29c41a140e58c860cd438d80a10eda0e8c09486e4814f1f1c3cf86670dfa0e8c09440a18e3609ac2348b210b222c8c1238185015229f41f080ff014215ac5b587488143150439680a70f8e028433340a78b06150416587db0cda028602982a4813f14b4330407b914e235417e88d080ef019c0d483be80df12042b1406b877a0a4a02cc0710e8901560db85d0805f015439e402d8cf61d52014c4230b25009e0c3801300ee0432011c47f0c8d007e0dc89ad037225d40de89ce80072174434833b067e009c291801f000621a41718023101d000e28f84e100062084014809f101d00a6291801f0047000c410802306820cfc06580c10fd220ac019806b0975000e00180290006217419e809b05f200b4297825510c100b642e8525005a21a2014c46b101d000e42e802f039e216c001883f036e0d0419f833d067601ec407806f0052044c41b8b4f05ae016412f407b90d200bc0e7885b000620fc0db8341067a00b402cc52b09da04240af87fc805f214c001883f022e2174014c1b706820cf4001883f020e13ac2928869067e0cec013c25f05ba21b2001c7e303ae07640138003036a06b416181d08007074c429802705ae00bc42e8837023600a406587e900062192017c2ef004d00b619f833b05c6097a013c86510c2009c02c87fc804f00b40e9885310ba21a401381b700520cfc19e833b003e2e0c017850f0a66147c132825f06160b8c0f4880f031a28fa016c1d310a61f8c016811b023a01ec41b884501ca0d7442e80a7014203e41b6816c814f21a4014833f05f22194188886c8143051c13a8256805b1f8c08b811b107e20dc0eb81d909f100a6014880f014a21a2014c02908d620840508868805300a40168341067a06dc43480a50142029c407882110a603040e9882b107e041c27584d3019621b43f4803306a62172003c1c5012a098c00340e3847a038a094c23904da02c409483fb07da0fd41fe86f6852b0d2c190810f076e0a540b5838a821f043c1a5cba10641043e1908383136a1a4c303873d02de043c1a5832b0ee90d2e076834b01fa26821c1c13b07060c841e08a650dcd0e0e34981790706181c10b8123161e15d43304383860207d439e83830e7a1f7c1d3832b08290e0e180833b073e0e0c33981290f510e0e1cf833b06560e0c31181290d3116be195838286431cf43bf871c83070ae409181790306080c28b8519152e131450982e5064110e621c872e8b5302544ac45a78ef21c720d7cb5103022e8c0d745678ace089c60587368acf0c040eac1d514561cd20eac73318120e7c19d847f0bf218d41e781210d0a159c29c8575042a132450d81d482d305a42fc45678bf21984342442388461094210869e8a9f30243474549847a1b8a2a3c1f5010d09ee0e6857083ab09ac38741b182fe019c0e381d103aa06c2047c46d04f501ce039808e817702c40bc821901762daa2a1c3df163d14d61ef81b2818f031c3c54527842e048c0bc8c3f0405142e2ea85c28a13098c02989088203014c11f81008a07197c38e44dd895a1d721cdc39b0e79136e34386b703ce1d1a25fc3d9087d0e5e1998397049e136a1cbc4bf06660e5a152c3cd04d20aa415244bf897e086436a84a1049e137226dc6e515162a4427e872d066218bc42a84550b862b9426d44dd810e12fc26e84fd872e1dd226eca9115ca0cc426e862f10aa115426d85c289bb08645c7862889b71b9438d864304d2014c486854310020a1c26d44bf86ca1a2425f84dd06de012227cc1b50359137634683650d121a4425784bf86661a4a1b2c6790d060504310413d81620aec0bd823506ca123c09e445b909e15421bfc23115b106461bf8b6a83172cb447c401b8322045c00d40b5831602d45624195865e2bf203ec3570ad2153c03e819509b9058622d8160893f1b7c37986f5099e1bb2216c96d0a6a25ba0b0c3d5020605821bdc09507110d9622e836486372bbc136856709ed05f6058826d02f90ba623d85a884e3) (ReplayFast.packedGroup 6 0x2c3b580e3070e29943a8849d042a29d41f0827b0192043c57481050cf9043e090847f0eb61b8439b87290ec60eac0bc82b904da046a071c0c700f60ccc3a8807b00160ccc071822714b20cd451580c714ae1674054856716461afc3b584a115e21eac191811715461dfc3e240e380f60cd4063800b0ed6302419980c901c61b82082c2ff0d2d038e3468751021e1d12064c00b14561b2a063c0d70017002c03dc0e30192302403d8a2b0602031c113810502b617e439a86850e1e2e5c36b826b1826128c0e9415b94560c0403d8c090192031c0828227042a056c1ab856f14e22aec3bf86dc82b71b4c38a86810bea0df46094105818e033c14b40c7818e035c071807b1456286c60581050e6d038e52c822714ea0f0c52c821516e610f44d980c9018e01ec06b860101c61c5c37082f104d6048c15a81d48193031c604807b145603644d980c882370cf42268406820b035c38b877f0eb5031e06382ef01c7033452c40c7945626d403d8c0901c6046c3408715060211e42fa80c70da5038e604807b08fe0c64515826b01b2038c2b386850e6a1b5c18081990bf21cdc09183cb04c1038e515807b1812038c3458301053211e42ff82150dba048c0bc81bc81c71dfc03d40d9852a1d8203dc07b01b21d4c071875709621d441da8a65049d038e071830100f628ac3ab86db047a30242fe80fd8e9a304c34440e3844e288a06cc07b145611e460483010eae1d3434486db0bfa031e61f8c1880f701ec0638331020a056c0d883011456302c0cc8c09018a033406780fd03e60a4c06c836b01c60a144a481931349038e3c188b281b3036414182891136064c45840d981b20a2c4d18193128d036645688d5113a233423a8b7a80f7031c198810502b60e6418081b100f6031414c82ae80f704140ad8399060206c406c8217019a033c16182af08de0ab4140829d07d2044c071807b051627ec14f82fd13ed038e39086d901c617ea161c48303a210cc157c0d7053b180437080e30e510a4e2b688c113a906c61808105181228ac34085e50d160ec419d83990cf208f409182930d1a302c10a81b0852730241cc867902460cec1d884b107ee06c61fc8682820b06c41cc830114360cc44da810501ae180437087290e8a08cc1a6410581ae3122064c0d70edd031e6048a2b06020e64063873d01921a4c37386070ec210e4082848102460eac19d8575180a191210bc49b186a1272064ca2b0ec23024063873d042e1a5450d83c104e60322063ca59087a031c2e7421787320c0438e86e70c0e26d41e0833104e605e409182170ee61d2c24b82b7089e02a42cb8b7684f7108421286a484cb09b4341422d87361cea019c033002d028e05186e683ab08f449c412d847a02c4096419f848a142c25f4191824602ca0c1c177084a11fc228809505760e242828277032216620bec123057a0fec2d2410f889e043a0b1c2390a11045611c8162821f10940bc85b681af05f40c1810f04ca035c08a83010666067c515822714b2075411682d10efe1c920cfc10f02fa060c13280d7022a09ac18083a3145608b413c819f0aea09ec14985ed0cc21b72149c129047217dc609872484f719e40948682833f0f3c23f84c907da067a13cc121024e17b20cfc3cf08fe132419d83fb07ea0ff41d486dc822b0c0419983a307ca17f434484251456067c3a6834f0aea152c08a86db0ac21b2a08ac333044e29645ce8733066a1ae4597873e81af060c258817d01ae0c0430340d784ca060c2588693021e05f451587610cc215d429d81150eae0e6437385271826035c152872e822b0cec34983a308fe09ac14a8a59044e1b9c091811507ce1322132cc0902f9043e0be8c0902fa0c040c184b107ca28ac13285a70d26181c3b08a6716e6295c08784090dce1d5c50e80a90a4d099618083e504ca089c52b8b9d0b3a17d419a81ef0f2e1ac42bc816f14aa16a43884265860228ac1aa827b04ca09e410a8a1b173208c42bd426586661a0c34482650cf109ee19987250e9a099436e427994560f943658333060228ac1aa85390bee17f409485ec84cb04a4116418382fa060c1808602830705f42a7817d04ca1d4c395826d03061c6413c86e3044e28bc52c875d05ce1ce213cc17d04ca1d4c395826d03061c6423f83cd0162048c10b817904c22d2c3ae83bb0e71060e5338b7314ae2fc450d843b0e721b8c34782150eba02c40c142658e560f340be83990dc63024515848102461a3c3ae826104ce09a438c83c11436032624b80c90539098619d83a50109095e0908640837304940d0ca25087d05f60be84b30e560f9409d833502fa0f9409d81a106661b420d0c17d09661d1c12b86c1012a11740dc83e502760aec13682650eca29dc118864100a609840548b7100262d44112809d034209ea132c26d05760e8423d82630102156c1814257837205f425983e502760cd42348247164206143958747066629dc53e82790eca03fc1ad41b982fa0e8425983e5027619041998264827b117423d813d091a08d20bec3e502760cd40dc416382c6145c2b5817c83730f943a4813b04ae29dc118833304f21cb413681b9099604942b5864302c7049c0b141b987ca04ec199827914ee091c0dc425787ca04ec19982ae83731cb43b886430d8608fc1f2874905761b340dc83190276014c136825704c2)) (q (ReplayFast.packedGroup 6 0x1ad438f87310c6a014c04a88e4800f0da405b82a1047e001c3a181610bf5001e02e832b0d721c8c3a780070c7101764e2895f05fa272202ac3a108f601c43be83f102d22a9c136856b07d215040408aeb06d218f2012cb5303da2ad200dc00901ae002419a8055174205c423780b5013a089419980c1018605445c88369003607b45a9832702260a841f4815d175e257c4e480a50295006e012846f0a9a0c9c084811305420fa402f815d175e26bc4e489a9014a006a02acac517460172004c33502e60ccc0048055048e06145908a7d01fe1d14394875106b61d8a02ac009004706bc3a2400980f20ccc1f08b230012015435f806317421d1431f87290ea21a3439b87170b1211741ed805302ee0e041d688090045018e39b863f0e521d4434686010656045a02ac00907c22c8c35f809b14ee01e419982d701ba081c0c1854d0ed601540318095019a033c4b3895111ce25944b488a112361b4418680ad0315060e1b481ee81bb0f840b9835f00120f8459186bf14ee08c403c833303da153406e8b51021503763b580a90da2018c0c1868c80130f8459181730666121411181c906be2e44004827f011a0b5203cc335056a01e40df80a906660b2c17c823102b6014c15d826d01ba0c8a0dfc07904620dac0df833304162b140b782cf041e084c39082eb05e2075402983a502421fec217421386d204fa107c6bf054e0ab414e809500a6026c472420b86d606fc0c0805c80f30dac0b98a7709560cd413883930416084c107807902de0222105c36b037e05cc255839316160314105805d83da01721b5cb9d018a2c82138c271055906fe06b827a82e7129c081413982d606fa081c13908d2119422f8411020605cc06b81ae82e7084c1c9838d02e60faa138c6bf053a0a9c003822e827f0b9c17f813f0595040e081845f08d207a40f741038666119c2348a550272119405b8111054209c408081030e4d0d6611f809512e623ac4b1805308ea1caa0d7c6bf0c7e1d8c003872882e72c940b5413f800e0be209cc4a70272119c2fd8411164904e6234846508be119c35b87430e8e18dc11f83590e8a04e411181e906da06ba09cc7470d6e05cc343400782060f54003411b92fe13fc4bd411985120a2c4ed40e585fe136433a40e3940a0d5a04bc2831185018e06b8744801b0634199833105ae003404b8139096a038c03180e50d5e2cbc04a855f0a1a0e22072c2d70235018e16b8139027e1c22006c33304a60cc40318333095a0032031c09700c60dac00640638d3a11f431486ad0df6189c59a8177012a0adc2e0806301ca21dc412846b02310dae34e8219047604fc332411985c20b7c16c88130b35002e0058118805b002c01640a38016028a0b6c00b02d905660058158807b002c01e411d801604720c3c00b030d028600580a086bb002c27e435780160e5a1aac00b0a390906005824086a7002c20d434f80161712032c00b00c900be005802e801b002c006434b80161e6200ec00b003904e600581388687002c5484327801615da190c00b084d012600580488277002c09d42cf80160b3a18dc00b0e050c4e005875e8623002c2ed430b80161762181c00b0c090c06005871a85ff002c36142f98016190a178c00b0ccd0bae00587c285cf002c3b342db80161b92165c00b0e590b2600586728587002c3e542b580161d22157c00b0e150ab600587c6854f002c3d2429d801619ba14cc00b0ee90a5600587a88503002c3ca427b80161db2137c00b0e09099600587d4846f002c3e8422f80161f6a116c00b045d089e0058690842f002c3bd41ff801619420eec00b0f110756005861a83a7002c3de41c380161b220dec00b0e7506c600587ae835b002c35141a98016111a0ccc199035227b4170894083530b8c16e8944833318b44fa4131826604c403f8a5f0425064e4f189e7051223120b3c00b01461b820adc00b0ea9054e0058770827f10a409f800b0d821e8c016413f8d8205ec17c8087049a1b0404a81530d82021c0ad8493027e01d20adc4170b3d054e0058ae5023a026c1978974827f08dc22a8429056e2f942df885502a61b1a08dc4ad00ea0ccc2278429056e1b3c1d481c2822f09b457a85b50b5a0a9c174410f801606a40d640dd8ade139c06e41058016183207ec00b05d61dd2073c00b0459038e30e86fe81931e143a540c7864e118203dc463090e019c07381dc808705e411e81fe808311b423b400b80f60ccc1808c091456002c06489b318160cd43cd8215046201043998043018e17fc30c861f0bd20cec15b844f08621782063c043008201ec064879b046228ac604833301f9010e03d8333019201041da8a650db5010602080e3019201ec6058215076a29941ef83351366002c51580430dc61b5c36e86d9142203b43698297163e00fc0b3813f153a1982021c04101920ed45328c090cf1010607180c900f61e6c1188c0b042a0cd44d980c714563024250848b020a048c504851709e602c425b87590b9201042d284d306ea09b4137804301da1c92082c0b10246041413285a4820b0ae415d869a81c7302418085e500f628ac18080c90f3608c46058215001626cc1da8a650c060cd42ff83df01c617cc2f88a110bde05ac58f40e382f22b242de85150a32165c262844f0c2a2f4c30940c9818e0c04300807b06660c046048a2b018e) (ReplayFast.packedGroup 6 0x7206fc38b0035037658f801a81b30fac00d40c786c2006a05fc36d003502de1b3801a816b0f7c00d40b38772006a056c3b30035029e1b7801a813b0f941f1400d87221e3c1998251032e02740068357014d0036386800d0a61029e0298905019a0bba04ec33304a2012a037c21501c5018e20f8062806f136c01b80490cea01bc03a80950abe0004273878f04620e4402980de806f136c06b801b06aa10ac57c8653013a00041ef878f04620e4401b81cb0e19027618c833680330d5424984db05760064037855704ee28541c8401986aa123c15d806d17421e5c526801900ea12b41a486c080db0d5410e860303ce039200cc355065a12841d680010462009c003833507221e3c26d83db149a014c2b58569040a14dc2a08019009e01b41aa855909b60aec1f2831908f601bc0c7809d09721b042e581e504ba2bb204eca89089e0dec0a486bb06c202da037c68f014e19d2036c35515f211cc031c42b0d1d01561aa83650432197200dc09d003601b418c827b00020cd4118806f08be1534056836b03d6073402a8b0700c6010c10c8364808702c40214055803602b41b5827b00da12440e58054815b006c19a874500da09ec35f813d015a006a03ec23d0371004e1ab8012803f088400f406b87a6097a021c3ef04020ddc160401b8ede006c250806b04f600bc272804300fa096c33f85c706a501f6021827b09ca08cc1e883690ec5010e13d84e50036128458a868d00da16fc289807d02ce02c410c804280fb09ec272801b00d61284017806d0632096c19b404781ea30ea00dc04704f601f400d84e480fb1afc121806d094209ec0e5809b0e8a1c5c04a832d04a225d202cc17b00b101b6036807d066604ea04ec06b0e6d01f64e5806d00d6182c017406d9396002a023c06b008e09ea035c27b01661dbc03580b5056e115403e86bf0486192c195806d0e5101f603580b30ede09ec32580b304f601f43b780b508aa092c346821d0c022e8431f8c15003901f658a806f816602743b7406b8c7e02cc0ac80bf01661dbc03580b504f6091425f85bf0a262c6c2e184fb0b820adc09383d900fa10a4029816501fe07d413d824f0d1a031c35f82d3012a209403740c7967e139205fc0b30ede01ac0fa80b504f6091425f85c3024e0f641278729003a0cbc43b82c6816b02cc3b7807d0cfe09ea035c0b30ede01f413d867f016601ac05e816680d702cc3b78245097e16fc26185c10a02170c27d8a9707b2121c03e827b085202d400e8a1d0812106420780bf17ae28145ec8131042a09443008121151e1ca4346805303a2059407f81df03c601ac3ad80ed14260b940ce40bf8166059a05ac27b032a085450286e08167272c056863f02821ca2052c0b10b5e08640bc837706ea080c53c8bb280fb01f4198875080fb029434683350ede09ec125821d095a18043b5863f17421c5c60a807d08a61d6c1b18762814b0cd43b780a5066a09ec35f83310ea21dbc19582b90486115c0368158815b001c37040a584f612b458a876a80ff02f403f409d89ca09ea04cc123075e020c29480eb085605e40cd803f052d025e11880008123112c22a8746811f079c0bb837b012a141440f8598811304a417c407981b21d5a038c119012d017e02f811a80c71b7c377870108861be202fc29f05160a0c453405d85b619dc373405988ba163a025c0bd026100de1048377073a301c3a0402784920002012c1e915e5007e0978489011e03a407882cc8037031c151401386ca1a22007c24505f10026220832500960bb2000ca77066a000400f84690b020ccc00482a7055a0a74117823704da014c22c826306b6055c1c280ff0a7a02440f08277030a04941374009803e0ccc2348581000229dc19a8009001e0162004c01f08d216040008008801f007c2348a7700be009c2c08333170e000405f8037001e12445a68054801f017c00f833308d229dc01380bf066a003c2c08b87078e004c000805d070e0bdc01289d9021a006c30785e302fe0d1c222869680bf007c234858106662e1c1e3800114ee0cd4590805900be0174058801b1325017e19a8a770002007c5c384690b020ccc59080590926124402a8b4d00be18a436f81c50dde1be413180cf120d017e02a8b4d0162017c33586550cc6033c131898c80bf02c411c80551316033c5a6405d8c521b7c0e286ef0b661be202cc7010f8219a43d081630f990156196864f0da604a43bb402381622de200fc33514ee00040118aab03e229dc08883350136160408184490666007a009c00114ee0cd4009805500b22aac2c08333089207c404d8111003f0c6c02e813f016e007c1ac848d0c5208d431c405d8c6e1adc080872080b30cd402a8a770002008a02ac4690b0205c200dc63f04721b82009c1730b020022000c3e5000e035c5cd8393070e0ccc22f83e5066a12140b8801b004a02240e88099060a000421a801301f62b740678154804b030c062850680370cd453b801b004a0b2c17c805311f608e416d40258742009431b873f0e4204a436c402581ae009436a86330bee1c8c11c813d043626c43598b150459009618d80250db618e411c895a804b0e8413680250c5217740c8863c804b09b41d08279025202cc36f401b80b2135c1f884cf0dbe045431e400786d6002419a8173066601e400d816f0136035c0128055000e))) (q (q (ReplayFast.packedGroup 6 0xce15982f8805f00bc01983cf059100ce017803306620994157801d05920e8c0948294806700bc00e803d055e094c019403d805e0b0c157848106160c4400e83a3036e00f411882c9024e011414a818704d20a9429e85450a262834263833f06820ff457781650b562cf405780ab0981011609384810b0e0a5201ec02f055e00cc00e403595961542019c4810592049c11c83a3052a061c13482a9054a14f44398a0c80630ccc012402f866600741d1802585b60b2c044815a803b00740128281066600440ee80070da600c40ff4025803a1c7401786d3004a004c340817900661c4c19a80010e2208c4050814480670074199871c804b00cc06b8b53004a2c5435840258e1e06dc01a80250e2500d63588429003a1c7401786d30f460dca019c01d00221c72017c01d005e1c7200ec4a1003a029c08e4031822a085a017c007002100a6053800c802f2d5400b4025804a030400b8333007a040401782a90051009600b8333007a040401782a9004a0334014c7910052252c17289fa80530b8416e8946804b035c1988333140a00944ed89e305ba2792012c48706ae021c58a805b008a25c408389e905ba27c200bc029002e281406680a706620ccc073811d004a037c01884cd0135009608e80e7019a24b40184017814e0ccc073802501960cc40e38029014e0ccc066803300ba05b408e848104d2005c197803505060a2414387ed1156233c0fd81f905b20b7c0328091029d00d609b832f04d2120416c82df05ba01944ca887b119a02441eb81fb03f20a345b1401780be005c1278106802f017c01a8999002e244a01ac285049e0352019c11d032600d44c789e5118e00cc4ef403580e20b744ed40258666093c012403180f2015414182dd05ca252a014c0bd0182029c19980e700da00960438198803701340dd4019816205f2008c01106d60cd405a809b014e006c00681090062018c00c81ef005200d4012406384460762014c333066a004400080a706d602d400d80bf001a0424018809b003207bc0148035818600d2014c1ef04620bbc0148063021e124c49a8733018a06c40d681c308fe0aec227808e80c7033c01ac935015900c60b98485019a03045618211081610641768072804b25a448180d31311004600880cb018200c40128335066600d438882b5065a1cfa01ac011019600d40468335019a071c0008249014e00041188333017e01dc18d806301421d4c38986db0e9a18e42068689089e064c216817916360cec17d8a2881430cb427186d301761a0201ac333052e0c9a018c335038e00c400b8913122e00cc44c4017806a034c4bf88a9002e25ea018c999115e23d4018899c80230cd40008333016a121400884a7014e02fc05b82d70352074405080b9016605aa05cc03900a9028600084a7090a0cd405380b5017e0ccc0088027016e0b5c0d481d10036028205bc01b01b202dc17780b881b3029c0b580bf016602dc17781a90e66127c01c80b105421c7c02988f4818b1c3c0a381d2815b0bbc149870e80230bbc05a80dd06660c9c00840a181420384062807905ca0b7446f891f01a62492050c49300ef02840ad4011814e02d40008231066a0ccc24284a701b202b405980b7004e0bbc0d481d101e20154062801101c201dc1a140f18e66041424f80430695015602a807881731ccc0af834a80270864009407980f202e4170897b1332034c48940b992f22444069899680f3236448e80d31245015618382e3124223840698926807711941af402586a203c200fc0bd064d005616582a9060100360068ba3044a04bc00a8b6f03d100560068ba301722ff4012801f066d003600a822b01820bbc06b8225025e005411580c301ea2f645d0811d001a00ec079802d01ce0ae4194811100f100ee05f80fa801b005411580c303e62e8408e800d0525005606b8173025e08945b781ef001a02cc07c8bd917420cd400a8ac516a2102c20c810b09be02fc5a082ed019624d4399834b02be015200ac12f044a035c05980f917b22e8401d8015018602fc07d80f48223061456280a9063a289406b8111030a2c9411883d1095a02dc3b2411185f20d140a9410f92c2261c06988fe80db0ccc12740598db60cac36b404783d6088c1ca85710932071c023861680330cd40008231001a078c2a68019000e14fc20e843506660c6c036873302b60e8436d874d0d721cfc206833b056e167c2d0805905ba2b4a036c00d03c614fc20e800700da0bfc0de82b50f460b6a036c00d000e078c29f8435083a08c41d0806d021e1a1434387a30cf1043e0bb8075014a0cac36c86dd0daa117418f40758e3e1cc436b826d017501b635a867507fe0824359405588fe1c7c39887590d0a1ad439a81a300d10066053800d801a0d5402a801900ea1e4c25680490d82090c087849300da0e440a685bf04ee087c054822a821f006403a8355095a1b04121879300c60e44136814d0b8616fc261810d023a2e843c7810f04a2180c40082e8821b0eb415f4019866a006202ac019066a015403a879300ba146c1eb8390806f08ec3204019803200da006c00d0dd1001e1f280068037101400d41098272006a081c1a50035002e1f2800a82030f940ac403d87ca00f207cc143003503d607c801a81e3150c00d40e98536006a072c3e506a5038e1f28370805f0f94017401d87ca) (ReplayFast.packedGroup 6 0x40084003805200060018001000e00140058009140a0854139807f046212bc349800d0c0e02f409984890c8a035c3978b2709ee13bc179876106c60ef404e81b280170004003800e80070004003800317ae002a006cba10009000600484af002a0004006801901fa035c043824f0562154c03d822d136100660028ae50029003600a8001000a00345728606801b00540008087049a001419882d30e961b1404a800912ea124c4b5848d104a1174006817b08f604d4536822d0a2a2d4c2cd82b70e790056000800f8006002a000c00d00060014004833301ae000411883350e7e003c39980190bfa005400986890036307431c401b8006001406b8009000208c419a873f001e1ccc00c85fd002a1a240bc872308be145c28a8be70e9e0f840458638803300643448067162a14fc35c81e302f62aa4536401982f22d6460985150e9a2f9c1b1874e801f000c19a873f0e4609d400785fd16b2304c28b864d0801003e2a681e3000609d400280090c72075c0c480eb0035003600186db0666028a001c00908f6000c00c800d001e1b9c00f8b530cf2035c19a86d90576000411886d50a9a078c26784a90dbe00ec1b180ff039a1b74355833b08ba06d200fc0030032001400786e70daa09b41e6831900120e8423d86d700b2035c19a86d900d208242b5821501021b7c1b186dd061e047c0138b1503ae296c1a14019800e001400483a1001e1cbc5d0860700321a4c10e820903961cf200cc005000e003c5d0872f04da00245a9873d06562a9c262801e801b0024214842b0dae2d4c33c400380320084006800908f6000c3418001085605e411880b1014a2afc38f80d70a2a0cd42a68721057604f45e484a90d661c9c0e6803a80070064010800d03ea0f341368023026a08b4001800104620af2011c26d00120e840948019004600340048001066a08c405d8636804700145d085e480330084006800907422d4c0118025003208242fc4019801200340108b530046009413683cd012e0062012c5f70e3e048c18480008047003418c80d7000a00561148014804300340fa8319000a002410a801301ae0054006800903ea004c5a980d7091e086c2fc83350bf62c543d185ea802b0f14026845f00ce12140fa8bc515ae00e429f8bc1034e0342006c00517420bd400481f50742003c30380fd0e5e09b400682090e7900360918005001211ec5a9869304c21d8404c82ee800b002400e800d000e00145a98015065a008400980010462010a010c01d00120054196800d000e18a419a86d90daa038c1554015802a1bac0028b53001a000419a873f01ae117c2a6803103da0734583874e800b00340038023000208c400a8009005e035c00287330e6201d43428b15027a1ad2002c009002a00bc06b8025064e007421480050e461bac3a7826906c6015c3a64005801210a40068015000e008c01780d7004a00041188327003a0e8413580b1062a004c58a8005071e1c82002ca730ade29c4273856b0a8214dc1d080b10ae614441e682a9000a013c5248339006a0a4412c802100a200ac09584d50a4212f412a809301b500be0068007002a007431486d70db60b4436a40258046005400e80250e7e1c8439882d10c6d009601783c9067a00340008231003a00241d08459006202c4012806b0e3d00c600a801d0e4609a40774025885209ac0588025177900be1e4833d001a001c01180010462005400e800907420aa407186eb0e3e1c84058826b08522ef422c8025862a07dc5e54023866a003600484af003a00543ab80230e7a0034004832d0c0e2d4c3498af50b6a00241968607074219141588553079e048422d400d8046005400e80090742003400787570e7a1b9c1968b5300261a4c21584950b5a159451386e70162021c1ee400d801a12240118015001e1cf421b8025030a010419b4025801e008c39e85d717d1007e00484af003e0392011c0150016002400e80e5095e0de200fc3cf00120e8423d82b10c0e154c090884f09a10056004801d003e12bc199833100121d2c39e832f002a08540378a0501ae2c543628087049a026c531401580121cbc0ca85b50a82005200fc2c50c12035a00ac2a500a61912007c4af0013007c0ad82cb00120a6400782b508aa008c1818ae5003a00541348032803f002414c800f056a11541e580d7005e2d4c0de801f004a1224018801d038208c420982408063088c0c082b505760a6422a80470482083405485df0595007e0178b53037a003c15a800905320f2c00f82db069e01f4350826715ae007200fcba315b62e84054801f046213a2017c00f056a002414c83cb044e04b416d802f174200741358031030a090435085d7037900c65628b25015208c40d08b6a805f0c0c011c0090532003c15a82cb033e0be2007c33102b6003c0118303074a002414c83cb059609b401784fb098e170c17c84a502420fca017cb2705f1003e004800f0531008e011833102b5008e5d08022804b0b2c16d811505f1008e011801d05960b4417c402381ae06f421b8aac8013001c0048303074a00c2004c009044e0ccc2508007005e03dc19080248013001c16d8179001206f4199815b000200c4165823106ee2c4c5e940098942001c017802300120c840184023800e0b6c5a9822702f20ccc0ad8303045a0d0c1d2812300060b2c1e6826d0045)) (q (ReplayFast.packedGroup 4 0xf5c053833102a600a4225851a800700040048003001a0b6c0bc800f02b6029c0a9844b016211c417c400f8012003400182db031a0cc403782b508aa08ec17c400d8006000400685ad144e002405384ad000a076c320400d801200bc256800d08aa06340028013006d0036000842b17420074006810d014e0a3c014400d800208640538004801300040c68011002a05e400f8009017e001c00a80210056008c28b800d074e0cec00a800f003600cc016401b8252006a019c00d15ca007418b801a8047008c0fe402b824e006a00fc011002a05e40c68021001a04d41d78123045a006400380ed013e01845c984f101062b8c3c380a9007e034200cc001017d0046000800d08f6003c0c68033005a0cc40378bd9017a004400483af005e006400d83db024200d400380c7003e00ac19e85950afe1614506855d04ce06ac5c48026806b0004330827d0afa007427a81cf01d100ce000800d000600241d7800f04da11ec05f801b000e0f6c090833b010900c606382e6805f00040534005800a0172016c0050ead00ae00280c8805300140164027800a039a012c00502d9008e0028546804300141ae401f800a1da200dc0050c8900660028772802b00143734011800a1d2a007c0050e5d00360028298801700143494009800a181a003c761000b) (q (ReplayFast.packedGroup 3 0x14014804b0a910016330857506760f5c23e826d001e132409180048023000400680030b620024256847d014e0cc401287530c0613741eb826d067619842ba8257099100360008003001211f4165830307ae003415a80a7066200a4136801906260cec33083ab0aea132409082f8801b0004006800905960f5c001830308aa00440ad804b046212942e18a970b0619842ca8031062500460008009059600340018303005e054c212800f017e0c4a007c2bb04da11541eb847d067619841d585750aca16ec264855516d6215408f817506fd00360018303059600240c682db0686003415a834f0699003600082db0596) (ReplayFast.packedGroup 2 0x80a70002000c05f8b530002000c0028017003a009c014877f000e1374189400580020a5c081804d02d6037a001c0030002002c05380488007000405f8001014e004400680030b620024256842b004a1d1c30184dd0cc215d42dd88550462))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17795 : (runProg 6 (evenMask 217) (s17795,get4 s17795 0) p17795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6605 := (m.poolC false [33, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h100 h103 h110 h112 h116
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u100 (R u68 Z1854 68) 100) 116)
  have u98 := (R u116 (R u100 (R u68 Z1860 68) 100) 116)
  have u104 := (R u116 (R u100 (R u68 Z1863 68) 100) 116)
  have u108 := (R u116 (R u100 (R u68 Z1864 68) 100) 116)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u71 := (R (R (R (R (R Z332 u67 67) u72 72) u79 79) u87 87) u103 103)
  have u111 := (R (R u112 (R (R (R Z2501 u104 104) u108 108) u110 110) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2506 u104 104) u108 108) u110 110) 112) u128 128)
  have u16 := (R u80 Z758 80)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s17795 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6065 u71 71),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1471,(R (R (R Z7819 u99 99) u104 104) u110 110),Z1471,Z1471⟩,(R u57 Z2929 57),(R (R Z5123 u32 32) u96 96)⟩,⟨⟨Z436,(R (R Z6614 u98 98) u110 110),Z436,Z436⟩,Z1933,(R u57 (R u53 Z3123 53) 57),(R (R Z5340 u32 32) u96 96)⟩,⟨⟨Z926,(R Z6983 u71 71),Z926,Z926⟩,(R Z2212 u47 47),Z3566,Z5562⟩,⟨⟨(R u121 Z1268 121),(R (R Z7283 u108 108) u110 110),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u53 Z2732 53),Z3787,Z5670⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6193,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1531,(R u57 Z2948 57),(R (R (R Z5195 u32 32) u87 87) u96 96)⟩,⟨⟨(R u4 Z555 4),Z6753,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1984,Z3211,Z5379⟩,⟨⟨(R u53 Z1027 53),(R Z7049 u110 110),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2320,Z3620,(R (R (R Z5599 u32 32) u96 96) u103 103)⟩,⟨⟨Z1325,(R Z7508 u110 110),Z1325,Z1325⟩,(R u53 Z2755 53),Z3854,(R Z5728 u103 103)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z6410,(R Z249 u14 14),(R Z249 u14 14)⟩,Z1571,(R u121 Z2980 121),(R (R (R Z5244 u32 32) u87 87) u96 96)⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z6835 u110 110),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,(R u57 Z2102 57),Z3325,(R (R Z5440 u32 32) u96 96)⟩,⟨⟨Z1098,(R Z7137 u98 98),Z1098,Z1098⟩,(R u57 (R u53 Z2525 53) 57),Z3684,(R (R Z5619 u32 32) u96 96)⟩,⟨⟨Z1363,(R (R Z7663 u98 98) u110 110),Z1363,Z1363⟩,(R u117 Z2787 117),Z3883,Z5792⟩⟩,⟨⟨⟨Z387,(R Z6541 u99 99),Z387,Z387⟩,Z1776,(R u121 Z3028 121),(R Z5277 u87 87)⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z6897 u71 71) u110 110),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,Z2149,Z3420,(R (R Z5517 u32 32) u96 96)⟩,⟨⟨Z1151,Z7238,Z1151,Z1151⟩,(R u116 Z2693 116),Z3726,(R (R Z5642 u32 32) u96 96)⟩,⟨⟨Z1393,(R (R Z7750 u99 99) u110 110),Z1393,Z1393⟩,(R u117 Z2843 117),(R Z5065 u87 87),Z5872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6085 u71 71) u110 110),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1479,(R u121 Z2933 121),(R Z5127 u103 103)⟩,⟨⟨(R Z466 u14 14),(R (R Z6654 u104 104) u108 108),(R Z466 u14 14),(R Z466 u14 14)⟩,Z1939,(R u121 (R u117 Z3149 117) 121),(R (R Z5344 u32 32) u96 96)⟩,⟨⟨Z943,(R (R Z7002 u71 71) u99 99),Z943,Z943⟩,(R (R Z2239 u99 99) u108 108),Z3577,Z5585⟩,⟨⟨(R u121 Z1279 121),(R Z7349 u110 110),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u117 Z2738 117),Z3803,Z5685⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z6210 u104 104),(R u4 Z152 4),(R u4 Z152 4)⟩,(R u78 Z1543 78),(R u57 Z2952 57),(R (R (R Z5222 u32 32) u87 87) u96 96)⟩,⟨⟨Z599,(R Z6760 u110 110),Z599,Z599⟩,Z2033,(R u111 Z3257 111),Z5414⟩,⟨⟨(R u53 Z1039 53),(R Z7089 u104 104),(R u53 Z1039 53),(R u53 Z1039 53)⟩,Z2353,Z3637,(R (R (R Z5604 u32 32) u96 96) u103 103)⟩,⟨⟨Z1329,(R Z7574 u110 110),Z1329,Z1329⟩,(R u53 Z2759 53),Z3866,(R Z5752 u103 103)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z6462 u98 98),(R u78 Z263 78),(R u78 Z263 78)⟩,(R (R (R Z1600 u79 79) u87 87) u96 96),Z2999,(R Z5248 u87 87)⟩,⟨⟨(R u78 Z686 78),(R Z6852 u110 110),(R u78 Z686 78),(R u78 Z686 78)⟩,(R u121 Z2119 121),Z3341,Z5471⟩,⟨⟨Z1113,(R (R Z7148 u98 98) u110 110),Z1113,Z1113⟩,(R u121 (R u117 Z2551 117) 121),Z3691,(R (R Z5623 u32 32) u96 96)⟩,⟨⟨Z1369,(R (R Z7678 u108 108) u110 110),Z1369,Z1369⟩,(R u53 Z2807 53),Z3888,Z5815⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z6549 u108 108),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u53 Z1874 53),(R u121 Z3038 121),(R Z5288 u87 87)⟩,⟨⟨Z859,(R Z6907 u71 71),Z859,Z859⟩,Z2159,Z3489,Z5529⟩,⟨⟨Z1186,(R Z7244 u110 110),Z1186,Z1186⟩,(R u116 (R u100 Z2700 100) 116),Z3737,(R (R Z5646 u32 32) u96 96)⟩,⟨⟨Z1418,(R (R Z7770 u98 98) u104 104),Z1418,Z1418⟩,(R u64 Z2879 64),Z5080,Z5989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6130,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1498,(R u121 Z2938 121),Z5135⟩,⟨⟨Z493,(R Z6714 u71 71),Z493,Z493⟩,Z1948,(R u64 Z3172 64),(R (R Z5350 u32 32) u96 96)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z7011 u71 71) u98 98) u108 108),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R (R Z2264 u36 36) u48 48),Z3589,(R (R Z5589 u32 32) u96 96)⟩,⟨⟨Z1300,(R Z7364 u104 104),Z1300,Z1300⟩,(R u117 Z2744 117),Z3809,Z5704⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6270 u104 104),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1553,(R u57 Z2956 57),(R (R (R Z5235 u32 32) u87 87) u96 96)⟩,⟨⟨(R u15 Z615 15),(R Z6798 u98 98),(R u15 Z615 15),(R u15 Z615 15)⟩,(R (R Z2055 u36 36) u48 48),(R u64 Z3269 64),(R (R Z5431 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),(R Z7112 u104 104),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u112 (R u111 Z2428 111) 112),Z3645,(R (R Z5608 u32 32) u96 96)⟩,⟨⟨Z1337,Z7643,Z1337,Z1337⟩,(R u53 Z2763 53),Z3875,Z5765⟩⟩,⟨⟨⟨(R u15 Z296 15),(R Z6478 u110 110),(R u15 Z296 15),(R u15 Z296 15)⟩,(R (R (R Z1604 u79 79) u87 87) u96 96),(R u57 Z3003 57),(R Z5256 u87 87)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z6863 u99 99) u104 104),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,(R u121 Z2126 121),Z3359,Z5508⟩,⟨⟨Z1123,Z7177,Z1123,Z1123⟩,Z2585,Z3712,(R (R Z5628 u32 32) u96 96)⟩,⟨⟨Z1374,(R (R Z7706 u98 98) u104 104),Z1374,Z1374⟩,(R u53 Z2817 53),(R (R Z4431 u32 32) u96 96),Z5833⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z6570 u98 98),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u117 Z1903 117),(R u64 Z3058 64),(R Z5310 u87 87)⟩,⟨⟨Z895,(R Z6920 u71 71),Z895,Z895⟩,(R (R Z2185 u108 108) u110 110),Z3530,(R Z5540 u103 103)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R Z7259 u104 104),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,(R u116 (R Z2714 u84 84) 116),Z3756,(R (R Z5650 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z7782 u104 104) u108 108),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R u57 Z2918 57),Z5105,(R Z6006 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z6146 u104 104),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1507,(R u121 Z2944 121),Z5157⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z6727 u71 71) u110 110),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,(R (R Z1973 u98 98) u104 104),(R Z3206 u128 128),(R Z5372 u103 103)⟩,⟨⟨(R u4 Z982 4),(R (R (R Z7027 u71 71) u108 108) u110 110),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2295,Z3595,(R (R Z5595 u32 32) u96 96)⟩,⟨⟨Z1311,(R (R Z7373 u98 98) u110 110),Z1311,Z1311⟩,(R u117 Z2751 117),Z3835,(R Z5715 u103 103)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6362,(R u65 Z218 65),(R u65 Z218 65)⟩,(R u15 Z1567 15),(R u121 Z2976 121),(R (R (R Z5239 u32 32) u87 87) u96 96)⟩,⟨⟨(R u78 Z633 78),(R Z6823 u104 104),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u57 Z2089 57),(R u64 (R (R Z3289 u32 32) u48 48) 64),(R (R Z5435 u32 32) u96 96)⟩,⟨⟨Z1087,(R Z7124 u110 110),Z1087,Z1087⟩,Z2507,Z3677,(R (R Z5614 u32 32) u96 96)⟩,⟨⟨Z1346,(R Z7647 u108 108),Z1346,Z1346⟩,(R u117 Z2783 117),Z3879,Z5783⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z6518 u110 110),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1717,(R u57 Z3013 57),(R (R Z5266 u87 87) u103 103)⟩,⟨⟨(R u15 Z722 15),(R (R Z6893 u71 71) u98 98),(R u15 Z722 15),(R u15 Z722 15)⟩,Z2137,Z3380,(R (R Z5512 u32 32) u96 96)⟩,⟨⟨Z1127,Z7227,Z1127,Z1127⟩,(R Z2635 u52 52),Z3719,(R (R Z5638 u32 32) u96 96)⟩,⟨⟨Z1387,(R (R Z7723 u108 108) u110 110),Z1387,Z1387⟩,(R u53 Z2821 53),Z4729,Z5862⟩⟩,⟨⟨⟨(R u65 Z427 65),(R (R Z6602 u98 98) u99 99),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u117 Z1917 117),(R (R Z3101 u108 108) u128 128),(R (R Z5327 u32 32) u96 96)⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z6972 u71 71),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,Z2189,Z3539,Z5555⟩,⟨⟨(R u57 Z1242 57),(R (R Z7267 u98 98) u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u53 Z2726 53),Z3780,(R Z5660 u103 103)⟩,⟨⟨Z1453,(R (R (R Z7799 u98 98) u99 99) u110 110),Z1453,Z1453⟩,(R u57 Z2922 57),(R (R Z5117 u32 32) u96 96),(R Z6046 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6070 u71 71) u98 98),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1472,(R (R (R Z7833 u104 104) u108 108) u110 110),Z1472,Z1472⟩,(R u121 Z2930 121),(R (R Z5124 u32 32) u96 96)⟩,⟨⟨Z440,(R (R Z6615 u98 98) u110 110),Z440,Z440⟩,Z1935,(R u121 (R u117 Z3136 117) 121),(R (R (R Z5341 u32 32) u96 96) u103 103)⟩,⟨⟨Z935,(R (R Z6988 u71 71) u110 110),Z935,Z935⟩,(R Z2215 u47 47),Z3568,Z5564⟩,⟨⟨(R u121 Z1271 121),Z7333,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u53 Z2735 53),Z3789,Z5677⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6194,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u78 Z1532 78),(R u57 Z2949 57),(R Z5207 u87 87)⟩,⟨⟨(R u4 Z560 4),Z6754,(R u4 Z560 4),(R u4 Z560 4)⟩,(R Z1998 u47 47),(R u64 Z3220 64),Z5380⟩,⟨⟨(R u53 Z1032 53),(R Z7060 u98 98),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2321 u47 47),Z3632,(R (R (R Z5600 u32 32) u96 96) u103 103)⟩,⟨⟨Z1326,(R (R Z7540 u98 98) u104 104),Z1326,Z1326⟩,(R u53 Z2756 53),Z3858,(R Z5729 u103 103)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z6418 u98 98),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u15 Z1572 15),(R u121 Z2981 121),(R (R (R Z5245 u32 32) u87 87) u96 96)⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z6840 u98 98),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,(R u121 Z2112 121),Z3331,(R (R Z5441 u32 32) u96 96)⟩,⟨⟨Z1101,(R Z7140 u108 108),Z1101,Z1101⟩,(R u121 (R u117 Z2538 117) 121),Z3686,(R (R Z5620 u32 32) u96 96)⟩,⟨⟨Z1364,(R (R Z7668 u99 99) u108 108),Z1364,Z1364⟩,(R u117 Z2788 117),Z3884,Z5794⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z6542 u99 99),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1782,(R u121 Z3029 121),(R Z5281 u87 87)⟩,⟨⟨(R u1 Z814 1),(R Z6904 u71 71),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2151,Z3462,(R (R Z5518 u32 32) u96 96)⟩,⟨⟨Z1153,Z7239,Z1153,Z1153⟩,(R u116 Z2694 116),Z3729,(R (R Z5643 u32 32) u96 96)⟩,⟨⟨Z1394,(R (R Z7754 u104 104) u108 108),Z1394,Z1394⟩,(R (R Z2857 u87 87) u103 103),(R Z5069 u87 87),Z5914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6086 u71 71) u110 110),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1495,(R u121 Z2934 121),Z5128⟩,⟨⟨(R u78 Z472 78),(R (R Z6658 u104 104) u110 110),(R u78 Z472 78),(R u78 Z472 78)⟩,Z1942,Z3158,(R (R Z5346 u32 32) u96 96)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z7003 u71 71) u104 104),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,Z2245,Z3578,Z5586⟩,⟨⟨(R u121 Z1280 121),Z7353,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u117 Z2740 117),Z3805,Z5696⟩⟩,⟨⟨⟨(R u4 Z153 4),Z6253,(R u4 Z153 4),(R u4 Z153 4)⟩,(R u78 Z1545 78),(R u57 Z2953 57),(R (R Z5224 u87 87) u103 103)⟩,⟨⟨(R u15 Z611 15),(R Z6771 u98 98),(R u15 Z611 15),(R u15 Z611 15)⟩,Z2034,(R Z3259 u128 128),(R (R Z5418 u32 32) u96 96)⟩,⟨⟨(R u53 Z1041 53),(R Z7103 u110 110),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2354,Z3639,(R (R (R Z5605 u32 32) u96 96) u103 103)⟩,⟨⟨Z1330,(R Z7584 u110 110),Z1330,Z1330⟩,(R u53 Z2760 53),Z3868,Z5757⟩⟩,⟨⟨⟨Z264,(R Z6470 u104 104),Z264,Z264⟩,(R (R Z1601 u87 87) u96 96),(R u57 Z3000 57),(R Z5250 u87 87)⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z6856 u98 98) u99 99),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,(R u121 Z2121 121),Z3352,Z5478⟩,⟨⟨Z1114,(R (R Z7158 u104 104) u108 108),Z1114,Z1114⟩,Z2560,Z3692,(R (R Z5624 u32 32) u96 96)⟩,⟨⟨Z1370,Z7688,Z1370,Z1370⟩,(R u53 Z2808 53),Z3889,Z5816⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6550 u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u53 Z1879 53),(R u121 Z3040 121),(R Z5303 u87 87)⟩,⟨⟨Z864,(R Z6908 u71 71),Z864,Z864⟩,Z2161,Z3500,Z5530⟩,⟨⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z7248,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,(R u116 Z2703 116),Z3738,(R (R Z5647 u32 32) u96 96)⟩,⟨⟨Z1424,(R (R Z7771 u98 98) u108 108),Z1424,Z1424⟩,(R (R Z2909 u104 104) u128 128),(R (R Z5089 u32 32) u96 96),Z5990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6133,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1499,(R u121 Z2939 121),(R Z5139 u103 103)⟩,⟨⟨(R u15 Z506 15),(R Z6719 u71 71),(R u15 Z506 15),(R u15 Z506 15)⟩,Z1949,(R u64 Z3174 64),(R (R Z5351 u32 32) u96 96)⟩,⟨⟨(R u4 Z973 4),(R (R (R Z7012 u71 71) u98 98) u110 110),(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2266 u36 36),Z3591,(R (R Z5590 u32 32) u96 96)⟩,⟨⟨Z1302,(R Z7366 u110 110),Z1302,Z1302⟩,(R u117 Z2745 117),Z3823,Z5705⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6278 u110 110),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1564,(R u121 Z2973 121),(R (R (R (R Z5236 u32 32) u87 87) u96 96) u103 103)⟩,⟨⟨Z619,(R Z6802 u110 110),Z619,Z619⟩,(R (R Z2056 u36 36) u48 48),(R u64 Z3275 64),(R (R (R Z5432 u32 32) u96 96) u103 103)⟩,⟨⟨(R u117 Z1069 117),(R Z7114 u110 110),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u112 (R u111 Z2430 111) 112),Z3651,(R (R Z5609 u32 32) u96 96)⟩,⟨⟨Z1339,(R Z7644 u98 98),Z1339,Z1339⟩,(R u117 Z2780 117),Z3876,Z5766⟩⟩,⟨⟨⟨(R u15 Z301 15),Z6493,(R u15 Z301 15),(R u15 Z301 15)⟩,(R (R Z1605 u79 79) u87 87),(R u57 Z3010 57),(R (R Z5258 u87 87) u103 103)⟩,⟨⟨(R u15 Z716 15),(R (R Z6865 u99 99) u110 110),(R u15 Z716 15),(R u15 Z716 15)⟩,(R u121 Z2128 121),Z3373,(R (R Z5509 u32 32) u96 96)⟩,⟨⟨Z1124,(R Z7182 u104 104),Z1124,Z1124⟩,(R u116 Z2601 116),Z3713,(R (R Z5629 u32 32) u96 96)⟩,⟨⟨Z1375,(R (R Z7707 u98 98) u108 108),Z1375,Z1375⟩,(R u53 Z2818 53),(R (R Z4461 u32 32) u96 96),Z5835⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z6577 u104 104),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u117 Z1905 117),(R u64 Z3065 64),(R Z5312 u87 87)⟩,⟨⟨Z897,(R (R Z6926 u71 71) u104 104),Z897,Z897⟩,(R (R Z2186 u98 98) u108 108),Z3531,Z5542⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z7260 u108 108),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,(R u53 Z2722 53),Z3763,(R (R Z5651 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z7783 u104 104) u110 110),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R u57 Z2919 57),Z5106,(R Z6014 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z6150 u108 108),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1509,(R u121 Z2945 121),Z5163⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z6740 u98 98),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,(R (R Z1974 u104 104) u110 110),(R (R Z3207 u110 110) u128 128),Z5373⟩,⟨⟨(R u4 Z984 4),Z7042,(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2316 u47 47),Z3596,(R (R Z5596 u32 32) u96 96)⟩,⟨⟨Z1313,(R (R Z7383 u104 104) u108 108),Z1313,Z1313⟩,(R u117 Z2752 117),Z3837,(R Z5717 u103 103)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z6370 u98 98),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1568,(R u121 Z2977 121),(R (R (R Z5241 u32 32) u87 87) u96 96)⟩,⟨⟨(R u78 Z634 78),(R Z6825 u110 110),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u57 Z2095 57),Z3317,(R (R Z5437 u32 32) u96 96)⟩,⟨⟨Z1088,(R Z7129 u98 98),Z1088,Z1088⟩,(R u57 (R u53 Z2512 53) 57),Z3680,(R (R Z5615 u32 32) u96 96)⟩,⟨⟨Z1347,(R Z7648 u110 110),Z1347,Z1347⟩,(R u117 Z2784 117),Z3880,Z5785⟩⟩,⟨⟨⟨(R u4 Z346 4),Z6533,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1729,(R u57 Z3014 57),(R (R Z5267 u87 87) u103 103)⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u47 47),(R (R Z6894 u71 71) u99 99),(R (R (R u15 Z728 15) u16 16) u47 47),(R (R (R u15 Z728 15) u16 16) u47 47)⟩,Z2140,Z3412,(R (R Z5513 u32 32) u96 96)⟩,⟨⟨Z1128,Z7228,Z1128,Z1128⟩,Z2639,Z3721,(R (R Z5639 u32 32) u96 96)⟩,⟨⟨Z1389,(R (R Z7742 u98 98) u104 104),Z1389,Z1389⟩,(R u53 Z2822 53),Z4731,Z5864⟩⟩,⟨⟨⟨(R u65 Z428 65),(R (R Z6605 u98 98) u104 104),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1919 u103 103),(R u57 (R u53 Z3110 53) 57),Z5330⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R Z6973 u71 71),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,Z2193,Z3540,Z5556⟩,⟨⟨(R u57 Z1248 57),(R (R Z7268 u98 98) u110 110),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u53 Z2728 53),Z3782,(R Z5661 u103 103)⟩,⟨⟨Z1455,(R (R (R Z7803 u98 98) u104 104) u108 108),Z1455,Z1455⟩,(R u57 Z2926 57),(R (R Z5118 u32 32) u96 96),(R Z6053 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6074 u71 71) u99 99),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1473,(R u121 Z2931 121),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R Z461 u14 14),(R (R Z6630 u99 99) u104 104),(R Z461 u14 14),(R Z461 u14 14)⟩,Z1937,(R u121 (R u117 Z3142 117) 121),(R (R Z5342 u32 32) u96 96)⟩,⟨⟨Z938,(R Z6992 u71 71),Z938,Z938⟩,(R u111 Z2228 111),Z3574,Z5582⟩,⟨⟨(R u121 Z1274 121),Z7334,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u53 Z2736 53),Z3791,Z5682⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6197,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u78 Z1534 78),(R u57 Z2950 57),(R (R (R Z5209 u32 32) u87 87) u96 96)⟩,⟨⟨(R u4 Z561 4),(R Z6756 u98 98),(R u4 Z561 4),(R u4 Z561 4)⟩,(R Z2001 u47 47),(R Z3237 u47 47),Z5404⟩,⟨⟨(R u53 Z1036 53),(R Z7063 u108 108),(R u53 Z1036 53),(R u53 Z1036 53)⟩,(R u111 Z2334 111),Z3633,(R (R (R Z5602 u32 32) u96 96) u103 103)⟩,⟨⟨Z1327,(R (R Z7542 u98 98) u110 110),Z1327,Z1327⟩,(R u53 Z2757 53),Z3860,(R Z5748 u103 103)⟩⟩,⟨⟨⟨(R Z254 u14 14),Z6453,(R Z254 u14 14),(R Z254 u14 14)⟩,(R u15 Z1573 15),(R u121 Z2982 121),(R (R (R Z5246 u32 32) u87 87) u96 96)⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z6843 u108 108),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,(R u121 Z2115 121),Z3337,(R (R Z5442 u32 32) u96 96)⟩,⟨⟨Z1102,(R Z7141 u110 110),Z1102,Z1102⟩,(R u121 (R u117 Z2544 117) 121),Z3688,(R (R Z5621 u32 32) u96 96)⟩,⟨⟨Z1367,(R (R Z7669 u99 99) u110 110),Z1367,Z1367⟩,(R u117 Z2789 117),Z3885,Z5803⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6545 u104 104),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1789 u36 36),(R u121 Z3036 121),(R Z5282 u87 87)⟩,⟨⟨(R u65 Z840 65),(R Z6905 u71 71),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2154,Z3464,(R (R Z5519 u32 32) u96 96)⟩,⟨⟨Z1155,(R Z7242 u104 104),Z1155,Z1155⟩,(R u116 Z2697 116),Z3733,(R (R Z5644 u32 32) u96 96)⟩,⟨⟨Z1396,(R (R Z7755 u104 104) u110 110),Z1396,Z1396⟩,Z2859,(R (R Z5075 u32 32) u96 96),(R Z5954 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6122,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1496,(R u121 Z2936 121),Z5130⟩,⟨⟨(R u78 Z485 78),(R (R Z6674 u108 108) u110 110),(R u78 Z485 78),(R u78 Z485 78)⟩,Z1944,(R u64 Z3170 64),(R (R Z5348 u32 32) u96 96)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z7005 u71 71) u110 110),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,Z2252,Z3579,(R (R (R Z5587 u32 32) u96 96) u103 103)⟩,⟨⟨Z1288,(R Z7355 u99 99),Z1288,Z1288⟩,(R u117 Z2741 117),Z3806,Z5697⟩⟩,⟨⟨⟨(R u4 Z155 4),Z6258,(R u4 Z155 4),(R u4 Z155 4)⟩,(R u78 Z1546 78),(R u57 Z2954 57),(R Z5231 u87 87)⟩,⟨⟨(R u15 Z612 15),(R Z6773 u104 104),(R u15 Z612 15),(R u15 Z612 15)⟩,Z2046,(R u64 Z3265 64),Z5428⟩,⟨⟨(R u53 Z1043 53),Z7108,(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2356,Z3641,(R (R (R Z5606 u32 32) u96 96) u103 103)⟩,⟨⟨Z1335,(R Z7601 u110 110),Z1335,Z1335⟩,(R u53 Z2761 53),Z3873,Z5758⟩⟩,⟨⟨⟨(R u78 Z274 78),(R Z6474 u108 108),(R u78 Z274 78),(R u78 Z274 78)⟩,(R (R Z1602 u79 79) u96 96),(R u57 Z3001 57),(R Z5253 u87 87)⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R Z6857 u98 98) u104 104),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,(R u121 Z2123 121),Z3353,Z5479⟩,⟨⟨Z1115,(R (R Z7159 u104 104) u110 110),Z1115,Z1115⟩,(R Z2581 u52 52),Z3708,(R (R Z5626 u32 32) u96 96)⟩,⟨⟨Z1372,(R Z7700 u108 108),Z1372,Z1372⟩,(R u53 Z2809 53),Z3890,Z5828⟩⟩,⟨⟨⟨(R u1 Z402 1),(R Z6553 u110 110),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u53 Z1885 53),(R u121 Z3041 121),(R Z5305 u87 87)⟩,⟨⟨Z882,(R (R Z6909 u71 71) u98 98),Z882,Z882⟩,(R (R (R Z2183 u98 98) u108 108) u110 110),Z3505,(R Z5532 u103 103)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z7251 u104 104),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,(R u116 (R u100 Z2704 100) 116),Z3739,(R (R Z5648 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z7772 u98 98) u110 110),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,(R u57 Z2916 57),(R (R Z5102 u32 32) u96 96),(R Z5997 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6134,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1500,(R u121 Z2942 121),Z5148⟩,⟨⟨(R u15 Z512 15),(R (R Z6723 u71 71) u98 98),(R u15 Z512 15),(R u15 Z512 15)⟩,(R (R (R Z1971 u98 98) u104 104) u110 110),Z3183,Z5362⟩,⟨⟨(R u4 Z976 4),(R (R (R Z7022 u71 71) u104 104) u108 108),(R u4 Z976 4),(R u4 Z976 4)⟩,(R (R Z2267 u36 36) u48 48),Z3593,(R (R Z5592 u32 32) u96 96)⟩,⟨⟨Z1305,(R (R Z7371 u98 98) u104 104),Z1305,Z1305⟩,(R u117 Z2747 117),Z3830,Z5707⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6354,(R u1 Z186 1),(R u1 Z186 1)⟩,(R u15 Z1565 15),(R u121 Z2974 121),(R (R (R Z5237 u32 32) u87 87) u96 96)⟩,⟨⟨(R u78 Z631 78),(R Z6821 u98 98),(R u78 Z631 78),(R u78 Z631 78)⟩,Z2083,(R u64 (R Z3285 u48 48) 64),(R (R Z5433 u32 32) u96 96)⟩,⟨⟨Z1076,(R Z7120 u98 98),Z1076,Z1076⟩,(R u112 (R u111 Z2433 111) 112),Z3674,(R (R Z5611 u32 32) u96 96)⟩,⟨⟨Z1340,(R Z7645 u99 99),Z1340,Z1340⟩,(R u117 Z2781 117),Z3877,Z5776⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6497,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u1 Z1663 1),(R u57 Z3011 57),(R (R Z5264 u87 87) u103 103)⟩,⟨⟨(R u15 Z717 15),(R (R Z6869 u104 104) u108 108),(R u15 Z717 15),(R u15 Z717 15)⟩,Z2131,Z3375,(R (R (R Z5510 u32 32) u96 96) u103 103)⟩,⟨⟨Z1125,Z7218,Z1125,Z1125⟩,(R Z2611 u98 98),Z3716,(R (R Z5630 u32 32) u96 96)⟩,⟨⟨Z1377,(R (R Z7708 u98 98) u110 110),Z1377,Z1377⟩,(R u53 Z2819 53),(R (R Z4463 u32 32) u96 96),Z5837⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z6582 u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u117 Z1907 117),(R u64 Z3071 64),(R (R Z5314 u32 32) u96 96)⟩,⟨⟨Z899,(R (R Z6928 u71 71) u110 110),Z899,Z899⟩,(R (R Z2187 u98 98) u110 110),Z3534,Z5543⟩,⟨⟨Z1235,(R Z7261 u110 110),Z1235,Z1235⟩,(R u53 Z2724 53),Z3775,(R (R Z5652 u32 32) u96 96)⟩,⟨⟨Z1447,(R (R Z7787 u108 108) u110 110),Z1447,Z1447⟩,(R u57 Z2920 57),(R (R Z5115 u32 32) u96 96),(R Z6030 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z6154 u110 110),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1518,Z2946,Z5168⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z6742 u104 104),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R (R Z1975 u98 98) u110 110),(R (R Z3208 u110 110) u128 128),Z5374⟩,⟨⟨(R u4 Z987 4),(R Z7045 u98 98),(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2318 u47 47),Z3603,(R (R Z5597 u32 32) u96 96)⟩,⟨⟨Z1314,(R (R Z7384 u104 104) u110 110),Z1314,Z1314⟩,Z2753,Z3839,(R Z5722 u103 103)⟩⟩,⟨⟨⟨(R Z225 u71 71),(R Z6378 u104 104),(R Z225 u71 71),(R Z225 u71 71)⟩,(R u15 Z1569 15),(R u121 Z2978 121),(R (R (R Z5242 u32 32) u87 87) u96 96)⟩,⟨⟨(R u78 Z635 78),(R Z6831 u98 98),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u57 Z2097 57),Z3321,(R (R Z5438 u32 32) u96 96)⟩,⟨⟨Z1093,(R Z7132 u108 108),Z1093,Z1093⟩,(R u57 (R u53 Z2518 53) 57),Z3682,(R (R Z5616 u32 32) u96 96)⟩,⟨⟨Z1349,(R (R Z7660 u98 98) u99 99),Z1349,Z1349⟩,(R u117 Z2785 117),Z3881,Z5786⟩⟩,⟨⟨⟨(R u4 Z347 4),(R Z6537 u98 98),(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1734 u36 36),(R u57 Z3015 57),(R Z5273 u87 87)⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u47 47),(R (R Z6895 u71 71) u104 104),(R (R (R u15 Z729 15) u16 16) u47 47),(R (R (R u15 Z729 15) u16 16) u47 47)⟩,Z2147,Z3413,(R (R Z5515 u32 32) u96 96)⟩,⟨⟨Z1135,Z7229,Z1135,Z1135⟩,(R u116 Z2646 116),Z3722,(R (R Z5640 u32 32) u96 96)⟩,⟨⟨Z1390,(R (R Z7743 u98 98) u108 108),Z1390,Z1390⟩,(R u117 Z2833 117),(R (R (R Z5060 u32 32) u87 87) u96 96),Z5869⟩⟩,⟨⟨⟨(R u65 Z430 65),(R (R Z6606 u98 98) u104 104),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1929,(R u57 (R u53 Z3116 53) 57),Z5336⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R (R Z6977 u71 71) u108 108),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,Z2198,Z3543,Z5557⟩,⟨⟨(R u57 Z1251 57),(R (R Z7278 u104 104) u108 108),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u53 Z2729 53),Z3783,Z5663⟩,⟨⟨Z1469,(R (R (R Z7804 u98 98) u104 104) u110 110),Z1469,Z1469⟩,(R u57 Z2927 57),(R (R Z5119 u32 32) u96 96),(R Z6061 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6082 u71 71) u108 108),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1476,(R u121 Z2932 121),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨(R Z462 u14 14),(R (R Z6638 u99 99) u110 110),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1938,(R u121 (R u117 Z3148 117) 121),(R (R Z5343 u32 32) u96 96)⟩,⟨⟨Z941,(R (R Z6994 u71 71) u99 99),Z941,Z941⟩,(R u111 Z2234 111),Z3575,Z5583⟩,⟨⟨(R u121 Z1277 121),Z7343,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u117 Z2737 117),Z3801,Z5684⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6202 u98 98),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u78 Z1536 78),(R u57 Z2951 57),(R Z5219 u87 87)⟩,⟨⟨(R u4 Z566 4),(R Z6758 u104 104),(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z2003 u47 47),(R u111 Z3256 111),Z5405⟩,⟨⟨(R u53 Z1038 53),(R Z7064 u110 110),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2346 u110 110),Z3635,(R (R (R Z5603 u32 32) u96 96) u103 103)⟩,⟨⟨Z1328,(R (R Z7553 u104 104) u110 110),Z1328,Z1328⟩,(R u53 Z2758 53),Z3861,(R Z5750 u103 103)⟩⟩,⟨⟨⟨(R u78 Z262 78),Z6454,(R u78 Z262 78),(R u78 Z262 78)⟩,Z1592,Z2998,(R (R Z5247 u87 87) u103 103)⟩,⟨⟨(R u78 Z684 78),(R Z6844 u110 110),(R u78 Z684 78),(R u78 Z684 78)⟩,(R u121 Z2117 121),Z3339,(R Z5461 u103 103)⟩,⟨⟨Z1103,(R (R Z7146 u98 98) u104 104),Z1103,Z1103⟩,(R u121 (R u117 Z2550 117) 121),Z3690,(R (R Z5622 u32 32) u96 96)⟩,⟨⟨Z1368,(R (R Z7674 u104 104) u110 110),Z1368,Z1368⟩,Z2806,Z3886,Z5812⟩⟩,⟨⟨⟨(R u1 Z395 1),(R Z6546 u104 104),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1871,(R u121 Z3037 121),(R Z5283 u87 87)⟩,⟨⟨(R u65 Z845 65),(R Z6906 u71 71),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2157,Z3467,(R (R Z5520 u32 32) u96 96)⟩,⟨⟨Z1182,(R Z7243 u108 108),Z1182,Z1182⟩,(R u116 (R u100 Z2698 100) 116),Z3735,(R (R Z5645 u32 32) u96 96)⟩,⟨⟨Z1398,(R (R Z7759 u108 108) u110 110),Z1398,Z1398⟩,(R u64 Z2868 64),Z5076,Z5974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6129,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1497,(R u121 Z2937 121),Z5134⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R Z6713 u71 71),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,Z1945,(R u64 Z3171 64),(R (R Z5349 u32 32) u96 96)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z7009 u71 71) u98 98) u99 99),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2258,Z3585,(R (R Z5588 u32 32) u96 96)⟩,⟨⟨Z1289,(R Z7358 u110 110),Z1289,Z1289⟩,(R u117 Z2742 117),Z3808,Z5700⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),(R Z6262 u98 98),(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,(R Z1548 u96 96),(R u57 Z2955 57),(R Z5232 u87 87)⟩,⟨⟨(R u15 Z613 15),(R Z6775 u110 110),(R u15 Z613 15),(R u15 Z613 15)⟩,(R (R Z2052 u36 36) u48 48),(R u64 Z3266 64),Z5430⟩,⟨⟨(R u117 Z1058 117),(R Z7111 u99 99),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2365,Z3644,(R (R (R Z5607 u32 32) u96 96) u103 103)⟩,⟨⟨Z1336,(R Z7639 u110 110),Z1336,Z1336⟩,(R u53 Z2762 53),Z3874,Z5759⟩⟩,⟨⟨⟨(R u15 Z290 15),(R Z6477 u110 110),(R u15 Z290 15),(R u15 Z290 15)⟩,(R (R (R Z1603 u79 79) u87 87) u96 96),(R u57 Z3002 57),(R Z5254 u87 87)⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R Z6858 u98 98) u108 108),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,(R u121 Z2125 121),Z3355,Z5480⟩,⟨⟨Z1116,Z7176,Z1116,Z1116⟩,(R Z2582 u52 52),Z3710,(R (R Z5627 u32 32) u96 96)⟩,⟨⟨Z1373,(R Z7701 u110 110),Z1373,Z1373⟩,(R u53 Z2810 53),(R (R Z4429 u32 32) u96 96),Z5832⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z6554 u110 110),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u53 Z1891 53),Z3052,(R Z5308 u87 87)⟩,⟨⟨Z885,(R (R Z6911 u71 71) u104 104),Z885,Z885⟩,(R (R (R Z2184 u98 98) u108 108) u110 110),Z3528,(R Z5538 u103 103)⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z7253 u110 110),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,(R u116 (R u100 Z2709 100) 116),Z3741,(R (R Z5649 u32 32) u96 96)⟩,⟨⟨(R (R Z1443 u76 76) u96 96),(R (R Z7778 u99 99) u110 110),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u57 Z2917 57),Z5103,(R Z5998 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z6138 u98 98),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,Z1505,(R u121 Z2943 121),Z5153⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z6726 u71 71) u108 108),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R Z3205 u110 110) u128 128),(R Z5369 u103 103)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z7023 u71 71) u104 104) u110 110),(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R Z2268 u36 36) u48 48),Z3594,(R (R Z5594 u32 32) u96 96)⟩,⟨⟨Z1310,(R (R Z7372 u98 98) u108 108),Z1310,Z1310⟩,(R u117 Z2748 117),Z3833,(R Z5714 u103 103)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6361,(R u65 Z206 65),(R u65 Z206 65)⟩,Z1566,(R u121 Z2975 121),(R (R (R Z5238 u32 32) u87 87) u96 96)⟩,⟨⟨(R u78 Z632 78),(R Z6822 u99 99),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u57 Z2086 57),(R u64 (R (R Z3288 u32 32) u48 48) 64),(R (R Z5434 u32 32) u96 96)⟩,⟨⟨Z1082,(R Z7123 u108 108),Z1082,Z1082⟩,(R u111 (R (R Z2453 u79 79) u103 103) 111),Z3675,(R (R Z5613 u32 32) u96 96)⟩,⟨⟨Z1341,(R Z7646 u104 104),Z1341,Z1341⟩,(R u117 Z2782 117),Z3878,Z5781⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z6502 u98 98),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u65 Z1703 65),(R u57 Z3012 57),(R (R Z5265 u87 87) u103 103)⟩,⟨⟨(R u15 Z719 15),(R Z6884 u71 71),(R u15 Z719 15),(R u15 Z719 15)⟩,Z2136,Z3376,(R (R Z5511 u32 32) u96 96)⟩,⟨⟨Z1126,(R Z7223 u110 110),Z1126,Z1126⟩,(R Z2634 u52 52),Z3718,(R (R Z5631 u32 32) u96 96)⟩,⟨⟨Z1381,(R (R Z7719 u104 104) u110 110),Z1381,Z1381⟩,(R u53 Z2820 53),(R (R Z4467 u32 32) u96 96),Z5859⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z6585 u110 110),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u117 Z1914 117),(R Z3076 u52 52),Z5326⟩,⟨⟨Z908,(R Z6962 u71 71),Z908,Z908⟩,(R (R (R Z2188 u98 98) u108 108) u110 110),Z3538,Z5548⟩,⟨⟨(R u57 Z1239 57),(R (R Z7266 u98 98) u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u53 Z2725 53),Z3778,(R Z5659 u103 103)⟩,⟨⟨Z1452,(R (R (R Z7797 u98 98) u99 99) u104 104),Z1452,Z1452⟩,(R u57 Z2921 57),(R (R (R Z5116 u32 32) u96 96) u103 103),(R Z6034 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6189,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R Z1521 u14 14) u32 32),(R u57 Z2947 57),Z5169⟩,⟨⟨(R u4 Z548 4),(R Z6744 u110 110),(R u4 Z548 4),(R u4 Z548 4)⟩,(R (R (R Z1976 u98 98) u104 104) u110 110),(R Z3209 u110 110),Z5376⟩,⟨⟨Z1023,(R Z7048 u108 108),Z1023,Z1023⟩,(R Z2319 u47 47),Z3613,(R (R (R Z5598 u32 32) u96 96) u103 103)⟩,⟨⟨Z1316,(R (R Z7388 u108 108) u110 110),Z1316,Z1316⟩,(R u53 Z2754 53),Z3840,(R Z5723 u103 103)⟩⟩,⟨⟨⟨Z228,Z6409,Z228,Z228⟩,(R u15 Z1570 15),(R u121 Z2979 121),(R (R (R Z5243 u32 32) u87 87) u96 96)⟩,⟨⟨(R Z651 u79 79),(R Z6833 u104 104),(R Z651 u79 79),(R Z651 u79 79)⟩,(R u57 Z2100 57),Z3323,(R (R Z5439 u32 32) u96 96)⟩,⟨⟨Z1097,(R Z7133 u110 110),Z1097,Z1097⟩,(R u57 (R u53 Z2524 53) 57),Z3683,(R (R Z5617 u32 32) u96 96)⟩,⟨⟨Z1358,(R (R Z7661 u98 98) u104 104),Z1358,Z1358⟩,(R u117 Z2786 117),Z3882,Z5788⟩⟩,⟨⟨⟨(R u4 Z353 4),(R Z6538 u98 98),(R u4 Z353 4),(R u4 Z353 4)⟩,(R Z1736 u36 36),(R u121 Z3026 121),(R Z5274 u87 87)⟩,⟨⟨(R (R (R u15 Z730 15) u16 16) u47 47),(R (R Z6896 u71 71) u108 108),(R (R (R u15 Z730 15) u16 16) u47 47),(R (R (R u15 Z730 15) u16 16) u47 47)⟩,Z2148,Z3417,(R (R Z5516 u32 32) u96 96)⟩,⟨⟨Z1146,(R Z7234 u110 110),Z1146,Z1146⟩,(R Z2665 u99 99),Z3724,(R (R Z5641 u32 32) u96 96)⟩,⟨⟨Z1391,(R (R Z7744 u98 98) u110 110),Z1391,Z1391⟩,(R u117 Z2834 117),(R Z5061 u87 87),Z5871⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R Z6610 u98 98) u108 108),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1931,(R u57 (R u53 Z3122 53) 57),Z5339⟩,⟨⟨Z917,(R Z6982 u71 71),Z917,Z917⟩,(R Z2210 u47 47),Z3563,Z5558⟩,⟨⟨(R u121 Z1265 121),(R (R Z7279 u104 104) u110 110),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u53 Z2731 53),Z3786,Z5669⟩,⟨⟨Z1470,(R (R (R Z7808 u98 98) u108 108) u110 110),Z1470,Z1470⟩,(R u57 Z2928 57),(R (R Z5121 u32 32) u96 96),(R Z6062 u71 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17795 ok17795)
