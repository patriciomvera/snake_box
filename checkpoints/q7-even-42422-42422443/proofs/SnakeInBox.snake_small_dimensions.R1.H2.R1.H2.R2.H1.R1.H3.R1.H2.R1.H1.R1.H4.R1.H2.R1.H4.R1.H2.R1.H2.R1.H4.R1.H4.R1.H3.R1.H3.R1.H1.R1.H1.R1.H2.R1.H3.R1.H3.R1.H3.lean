import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s39968 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14093884496544902529086) (lf 7969714098252183502870) (lf 90117)) (node (lf 12013854883) (lf 1026916381478387758) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148527) (lf 9372062977818008420398) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345441489) (lf 1130494776672829472) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1646761) (lf 3211553) (lf 1153022670414479392) (lf 1646761)) (node (lf 3020251147) (lf 15436128358) (lf 3020251147) (lf 3020251147)) (node (lf 15638012103) (lf 112162668904506) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 15235219512) (lf 892971) (lf 892971))) (node (node (lf 14026940559) (lf 3490127) (lf 114361021104176) (lf 14026940559)) (node (lf 7010555477762724118670) (lf 927837185984806940) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396576851988690042896) (lf 136354877866086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906709681) (lf 82472767504396) (lf 15906709681) (lf 15906709681))) (node (node (lf 14564139161) (lf 3506557) (lf 14564139161) (lf 14564139161)) (node (lf 34638307581975) (lf 1008900880973873196) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 1022420479036063758) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800663) (lf 90169483231246) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1335431) (lf 17249050873) (lf 108861718052886) (lf 1335431)) (node (lf 125906229436579) (lf 1135006071070359604) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 139650057355316) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1130531060557086752) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13624369291) (lf 3522861) (lf 1153012775078117412) (lf 13624369291)) (node (lf 33538393350157) (lf 1026932874152804428) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198019) (lf 8265105217603160948794) (lf 13893198019) (lf 13893198019)) (node (lf 1958059) (lf 15235268670) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 3359067) (lf 17181376568) (lf 14161191059)) (node (lf 11879702697) (lf 139646432886812) (lf 11879702697) (lf 11879702697)) (node (lf 5839151171) (lf 9298167932724164952142) (lf 5839151171) (lf 5839151171)) (node (lf 958547) (lf 6493992581253686394892) (lf 958547) (lf 958547))) (node (node (lf 18143888236565) (lf 8925921308) (lf 18143888236565) (lf 18143888236565)) (node (lf 101716906541208) (lf 9298077842039919706156) (lf 101716906541208) (lf 101716906541208)) (node (lf 16711885001) (lf 1022420479438716948) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 118756785979406) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1351813) (lf 3260681) (lf 91269800181786) (lf 1351813)) (node (lf 127005338427555) (lf 138547391594550) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412634141899923931268) (lf 15301640246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 1022420480646676518) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828891447050372) (lf 3522871) (lf 108862657576996) (lf 918828891447050372)) (node (lf 103915728511117) (lf 1008923973335646294) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 126457528238156) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941709) (lf 1044959921408114758) (lf 1941709) (lf 1941709))) (node (node (lf 12147925139) (lf 3408231) (lf 1153040264614051902) (lf 12147925139)) (node (lf 837768498751226002) (lf 963883575726948380) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16443449493) (lf 9298185957018279116896) (lf 16443449493) (lf 16443449493)) (node (lf 2023635) (lf 7010609501709550452748) (lf 2023635) (lf 2023635))) (node (node (lf 12819112087) (lf 783720902088310828) (lf 12819112087) (lf 12819112087)) (node (lf 103916399648939) (lf 1116988373153005614) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126020317460381850) (lf 1022418280549646358) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141303956054201) (lf 87970862596116) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 598033) (lf 3277077) (lf 127553684439066) (lf 598033)) (node (lf 7046897705) (lf 13825515598) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489772093574) (lf 1135024762163740726) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712016103) (lf 1022424879364341808) (lf 16712016103) (lf 16712016103))) (node (node (lf 13892968591) (lf 3227973) (lf 7969885243834116915238) (lf 13892968591)) (node (lf 34637904994319) (lf 1117018060839911524) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448523) (lf 138552827412566) (lf 14027448523) (lf 14027448523)) (node (lf 2089199) (lf 140753059471464) (lf 2089199) (lf 2089199))) (node (node (lf 5972893719) (lf 3506547) (lf 127557845188696) (lf 5972893719)) (node (lf 99517816152213) (lf 1117018059967332380) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1130507969470382092) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980582645) (lf 5682272792713718054926) (lf 16980582645) (lf 16980582645))) (node (node (lf 1318945) (lf 1035922481355735084) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 136351119769646) (lf 68723570860061) (lf 68723570860061)) (node (lf 2089167) (lf 1022413882771505178) (lf 2089167) (lf 2089167)) (node (lf 2072701) (lf 1153022669609173012) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286731) (lf 17249067255) (lf 91269531746326) (lf 286731)) (node (lf 29140078338083) (lf 12080021509) (lf 29140078338083) (lf 29140078338083)) (node (lf 1432179320012849198) (lf 1008905279020384308) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1153045214162190496) (lf 1022421579755667488) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1812045835) (lf 3178789) (lf 104464342564896) (lf 1812045835)) (node (lf 11611234467) (lf 16643981319) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 123157785346106) (lf 14564335817) (lf 14564335817)) (node (lf 811083) (lf 1022421581634715708) (lf 811083) (lf 811083))) (node (node (lf 11879587985) (lf 3260753) (lf 7010609525898806263864) (lf 11879587985)) (node (lf 8781505959783715618958) (lf 1035923578652311580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448521) (lf 139654620758136) (lf 14027448521) (lf 14027448521)) (node (lf 17248886993) (lf 6789095450437302304780) (lf 17248886993) (lf 17248886993))) (node (node (lf 32437539397643) (lf 3408255) (lf 32437539397643) (lf 32437539397643)) (node (lf 93696104730988573316399126) (lf 7896044227642150830124) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769369) (lf 1022431474152505358) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986667575) (lf 96766553096206) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 1157564759124410592) (lf 1153040261929697302) (lf 1597579)) (node (lf 6641602578041397330052) (lf 442373) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55530505183301) (lf 9298122882434240004148) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 1022413883442593828) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 42334217805837) (lf 3522863) (lf 8560081973902582349860) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 963883579015348302) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504331) (lf 8265123232001670463546) (lf 14698504331) (lf 14698504331)) (node (lf 2056363) (lf 140754334236734) (lf 2056363) (lf 2056363))) (node (node (lf 12013756563) (lf 3490139) (lf 1153025970828460092) (lf 12013756563)) (node (lf 797232803100295312) (lf 13690830876) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1794259) (lf 9150566962934502342742) (lf 1794259) (lf 1794259)) (node (lf 974899) (lf 90169349013516) (lf 974899) (lf 974899))) (node (node (lf 33537051025429) (lf 1089564) (lf 33537051025429) (lf 33537051025429)) (node (lf 136351858360472) (lf 8265105209906579554348) (lf 136351858360472) (lf 136351858360472)) (node (lf 9150593986187843141784) (lf 1022431474555158548) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 141303956299993) (lf 6789077440436839301140) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 188423) (lf 3195149) (lf 7010591495007622332442) (lf 188423)) (node (lf 1035923583082487942) (lf 12483354682) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 56630151012419) (lf 17046683702) (lf 56630151012419) (lf 56630151012419)) (node (lf 1908841) (lf 1022425978204897318) (lf 1908841) (lf 1908841))) (node (node (lf 43433863536651) (lf 3277113) (lf 96768163708966) (lf 43433863536651)) (node (lf 130304812884133) (lf 1144031962157006934) (lf 130304812884133) (lf 130304812884133)) (node (lf 936861435992506508) (lf 117661569302606) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906676909) (lf 15235416144) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256632912558071889926) (lf 3211625) (lf 7969930296323065118788) (lf 10256632912558071889926)) (node (lf 33538930286629) (lf 1117005965339246620) (lf 33538930286629) (lf 33538930286629)) (node (lf 134154915823764) (lf 9372081019704308629600) (lf 134154915823764) (lf 134154915823764)) (node (lf 2056371) (lf 1153025967607234572) (lf 2056371) (lf 2056371))) (node (node (lf 1564833) (lf 837764097751072812) (lf 1564833) (lf 1564833)) (node (lf 105015911211163) (lf 7600896323561772761134) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101255887) (lf 1022424877619511318) (lf 15101255887) (lf 15101255887)) (node (lf 9445854497302812229816) (lf 7010501419716539875348) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1253511) (lf 3211543) (lf 6936714450018637217824) (lf 1253511)) (node (lf 15637749927) (lf 14362402902) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 1117012562409111606) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 15235153968) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214731791) (lf 3162439) (lf 127554489745446) (lf 2214731791)) (node (lf 34637770711055) (lf 1144040758250029158) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448463) (lf 126458467762266) (lf 14027448463) (lf 14027448463)) (node (lf 16040911055) (lf 7010402336126691033100) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825475609) (lf 3408249) (lf 3825475609) (lf 3825475609)) (node (lf 134702591025301) (lf 1144040757645852700) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 15234859020) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 82472901722126) (lf 16980549861) (lf 16980549861))) (node (node (lf 10625756950164750401552) (lf 1144008872278605868) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 68723570745373) (lf 8265069182209072152622) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556769360) (lf 1022425977399590938) (lf 193520556769360) (lf 193520556769360)) (node (lf 1711436586065756220) (lf 1153024868632461332) (lf 1711436586065756220) (lf 1711436586065756220))))) (node (node (node (node (lf 548899) (lf 17114783935) (lf 101165136543766) (lf 548899)) (node (lf 55528894341157) (lf 927840488210939956) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 113261777895476) (lf 17114325167) (lf 17114325167)) (node (lf 1876195) (lf 1022425977802244128) (lf 1876195) (lf 1876195))) (node (node (lf 9597722763) (lf 3309861) (lf 1153030366995988512) (lf 9597722763)) (node (lf 12550791339) (lf 17046683653) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 138550948364346) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 1022431477239513148) (lf 1958125) (lf 1958125))) (node (node (lf 1204243) (lf 3408215) (lf 1153025970560024632) (lf 1204243)) (node (lf 1369121227842879528) (lf 442396) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101206733) (lf 8412724216084984234060) (lf 15101206733) (lf 15101206733)) (node (lf 1153052362330144976) (lf 84671790792716) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10404224881745549475850) (lf 3539327) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 66524279136309) (lf 117659287601196) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449987383320) (lf 15234875406) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114783975) (lf 1153022669206519822) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 6789122479731647971354) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 113258623778870) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490495683) (lf 12482723894) (lf 13490495683) (lf 13490495683)) (node (lf 57731273252903) (lf 1022425978070679588) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017453136398098436) (lf 3309873) (lf 101166076067876) (lf 81000834017453136398098436)) (node (lf 103915728511147) (lf 1026933973664432206) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 9371954898024021098554) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 1022435875822960708) (lf 8389501029) (lf 8389501029))) (node (node (lf 29139004465171) (lf 3408225) (lf 118759872987196) (lf 29139004465171)) (node (lf 3557187619) (lf 15033171996) (lf 3557187619) (lf 3557187619)) (node (lf 14430134419) (lf 8486529212276024311894) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 91268860657676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477261) (lf 112159246352412) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550665770) (lf 9298167914032467279916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1558312547387064346) (lf 1044959918052671508) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 136905775325369) (lf 6936669407425293664276) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1237127) (lf 3211535) (lf 7969840201240773361690) (lf 1237127)) (node (lf 3288670247) (lf 981886982274367546) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 1008919572671742006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 1130522264866586662) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9961593105863934074886) (lf 3440955) (lf 101166210285606) (lf 9961593105863934074886)) (node (lf 8707709976289488486564) (lf 1135026961791287386) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027648652) (lf 136353267253326) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1957999) (lf 15235481688) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 3359083) (lf 17181474884) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 1117010363385823260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1022401787203895308) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 1153035863212032012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12819062927) (lf 918828890909671468) (lf 12819062927) (lf 12819062927)) (node (lf 9224218816401005428890) (lf 9371783754641110941742) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14698602703) (lf 1130522263792844822) (lf 14698602703) (lf 14698602703)) (node (lf 1024123) (lf 7010510426915794632724) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1253509) (lf 3326231) (lf 91270202834976) (lf 1253509)) (node (lf 12416589993) (lf 14630838362) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 1035951066443415606) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899561) (lf 1022420481854636088) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288473613) (lf 3342663) (lf 8560118009296671146032) (lf 3288473613)) (node (lf 105015240155307) (lf 918828887084204060) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781587041621250719886) (lf 125359358771296) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17248936169) (lf 5682263784414951669772) (lf 17248936169) (lf 17248936169))) (node (node (lf 10805780631) (lf 3539321) (lf 10805780631) (lf 10805780631)) (node (lf 9002857885867424759956) (lf 95669054717996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134423) (lf 1022399588314824718) (lf 14430134423) (lf 14430134423)) (node (lf 16443547829) (lf 6493947546356924235790) (lf 16443547829) (lf 16443547829))) (node (node (lf 15100813457) (lf 837765197128482862) (lf 15100813457) (lf 15100813457)) (node (lf 139100905971885) (lf 8043744282121173909550) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401054597152) (lf 15234973722) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304224653501) (lf 108861583835156) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1335429) (lf 17249067261) (lf 1153024868766679062) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 1008905281503756340) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 125356405981236) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1130522264463933472) (lf 1876069) (lf 1876069))) (node (node (lf 10403045515) (lf 3260711) (lf 127554087092256) (lf 10403045515)) (node (lf 6862972516324592599178) (lf 927853682350473292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 9371864826031473524794) (lf 13893214411) (lf 13893214411)) (node (lf 1941675) (lf 1044959920737026108) (lf 1941675) (lf 1941675))) (node (node (lf 5570256915) (lf 3227993) (lf 1153035866164822072) (lf 5570256915)) (node (lf 1369121227708629008) (lf 123151745204252) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101206673) (lf 9150548944137946316878) (lf 15101206673) (lf 15101206673)) (node (lf 1153052362061512880) (lf 7010483400919983849484) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 14698111115) (lf 94566925828124) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289750265880) (lf 126455380754476) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14564384921) (lf 1022401787740766228) (lf 14564384921) (lf 14564384921)) (node (lf 2039929) (lf 104463134605326) (lf 2039929) (lf 2039929)))) (node (node (node (lf 303109) (lf 3383707) (lf 1153009475872096282) (lf 303109)) (node (lf 88859811084653856798556166) (lf 125353251864630) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758963909) (lf 13825065014) (lf 13758963909) (lf 13758963909)) (node (lf 135805324288199) (lf 1044959919126413348) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552868493) (lf 3473717) (lf 1153024869706203172) (lf 112711552868493)) (node (lf 103915460059277) (lf 1135020364721520718) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 117661435084876) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 140752723673156) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182836929063844724740) (lf 3391845) (lf 108864402407486) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 16912449564) (lf 12148170915) (lf 12148170915)) (node (lf 14564352149) (lf 8486529214475047567450) (lf 14564352149) (lf 14564352149)) (node (lf 2007251) (lf 1153018271025725452) (lf 2007251) (lf 2007251))) (node (node (lf 10478020867438799912972) (lf 125353386082332) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 94905178124557991190806554) (lf 918829986595913774) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14698569931) (lf 1130491477466808342) (lf 14698569931) (lf 14698569931)) (node (lf 136905641238745) (lf 6789122476433113088020) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 335877) (lf 3326223) (lf 1153025968546758682) (lf 335877)) (node (lf 3825541157) (lf 1035930177802911802) (lf 3825541157) (lf 3825541157)) (node (lf 127008023109831) (lf 981902372551442486) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757367775272) (lf 1022418282294476848) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13892722831) (lf 3309887) (lf 103365233573926) (lf 13892722831)) (node (lf 8707709976289488437388) (lf 1135030260460388448) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551622) (lf 123159664394326) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735119) (lf 15571116136) (lf 8523735119) (lf 8523735119))) (node (node (lf 1253401) (lf 3482023) (lf 17181491270) (lf 1253401)) (node (lf 101716973740197) (lf 1026943867054456860) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419557713788950) (lf 1022413881831981068) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131061) (lf 6124985643284297842702) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237135) (lf 981879285692973100) (lf 1237135) (lf 1237135)) (node (lf 33539064504349) (lf 119858445107246) (lf 33539064504349) (lf 33539064504349)) (node (lf 2089179) (lf 140752723296278) (lf 2089179) (lf 2089179)) (node (lf 2072827) (lf 1153018271562596372) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384593) (lf 3375389) (lf 96767761055776) (lf 1384593)) (node (lf 1400875) (lf 15033491552) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 1135033558256894006) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 1022424879901212728) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 3457357) (lf 1153024870511509552) (lf 5436219409)) (node (lf 105015240155279) (lf 1116987273641295900) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523155985) (lf 139653010145376) (lf 44535523155985) (lf 44535523155985)) (node (lf 17248936113) (lf 7010429357724455305228) (lf 17248936113) (lf 17248936113))) (node (node (lf 12416393365) (lf 3391869) (lf 12416393365) (lf 12416393365)) (node (lf 34638441930791) (lf 8043591158634331406380) (lf 34638441930791) (lf 34638441930791)) (node (lf 16577650839) (lf 1022407284896333838) (lf 16577650839) (lf 16577650839)) (node (lf 8121147495) (lf 7674566188674247294990) (lf 8121147495) (lf 8121147495))) (node (node (lf 11208532131) (lf 918829990421299246) (lf 11208532131) (lf 11208532131)) (node (lf 138551150198956) (lf 8412724199592309817390) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101272225) (lf 140754333941786) (lf 15101272225) (lf 15101272225)) (node (lf 1153060609606910140) (lf 17181081620) (lf 1153060609606910140) (lf 1153060609606910140)))))) (node (node (node (node (node (lf 286727) (lf 1720444884832141374) (lf 87970996813846) (lf 286727)) (node (lf 12013887651) (lf 1035923580867362862) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705591) (lf 9372080992216517935150) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622460577) (lf 1022413883174158368) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7379454317793767374980) (lf 3244321) (lf 7010609512704666730528) (lf 7379454317793767374980)) (node (lf 3154468899) (lf 15436144742) (lf 3154468899) (lf 3154468899)) (node (lf 14027399365) (lf 113262180548666) (lf 14027399365) (lf 14027399365)) (node (lf 909411) (lf 16845832248) (lf 909411) (lf 909411))) (node (node (lf 10805715085) (lf 3178833) (lf 118759067680816) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 963865983540641820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632502259728) (lf 138553901154406) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248919761) (lf 1153003977374351372) (lf 17248919761) (lf 17248919761))) (node (node (lf 7969822190145161576596) (lf 3539325) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93696104730989123407855654) (lf 1116987273641377836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 1022421578547707918) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 91268994875406) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597575) (lf 141304224751841) (lf 114359276273686) (lf 1597575)) (node (lf 99517413531813) (lf 1144013269854748677) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 8043699249423435006004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 140752723378208) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 6789194542823244169252) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 1117004866700378188) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698537163) (lf 8412679170193105797178) (lf 14698537163) (lf 14698537163)) (node (lf 1859787) (lf 16845881406) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 3391835) (lf 7305766440476973973564) (lf 10403111059)) (node (lf 11879702673) (lf 12482723868) (lf 11879702673) (lf 11879702673)) (node (lf 6107586627) (lf 9371972923417646891086) (lf 6107586627) (lf 6107586627)) (node (lf 958515) (lf 6789140486433576091660) (lf 958515) (lf 958515))) (node (node (lf 18143888236557) (lf 9060139036) (lf 18143888236557) (lf 18143888236557)) (node (lf 136351858458792) (lf 7896134299634698403884) (lf 136351858458792) (lf 136351858458792)) (node (lf 16711884953) (lf 1022421578950361108) (lf 16711884953) (lf 16711884953)) (node (lf 113643491687329514818043960) (lf 127552879132686) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1613957) (lf 3293449) (lf 7010555466210603302938) (lf 1613957)) (node (lf 783718705347707014) (lf 139647037456438) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630279) (lf 15435874358) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1022421580158320678) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828891648401540) (lf 3178809) (lf 127554355527716) (lf 918828891648401540)) (node (lf 130304812916909) (lf 1035945570965700694) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323533) (lf 136353133035596) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941677) (lf 140752723689542) (lf 1941677) (lf 1941677))) (node (node (lf 12147957909) (lf 3424615) (lf 127556100358206) (lf 12147957909)) (node (lf 1482805) (lf 981897974504865820) (lf 1482805) (lf 1482805)) (node (lf 16443285653) (lf 9371972933313251541088) (lf 16443285653) (lf 16443285653)) (node (lf 2023603) (lf 103363488743436) (lf 2023603) (lf 2023603))) (node (node (lf 1319063) (lf 810742499852582956) (lf 1319063) (lf 1319063)) (node (lf 103916399648923) (lf 1135002771930923054) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101288663) (lf 1022420479572934678) (lf 15101288663) (lf 15101288663)) (node (lf 136904835801273) (lf 1153009475469443092) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 79791760605869320014184452) (lf 3293461) (lf 17181130778) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 14362001413) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 1008926169741606966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 1022425978875985968) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600842263877932630150) (lf 3260741) (lf 114360350015526) (lf 7600842263877932630150)) (node (lf 61027123601455) (lf 1135032459349426276) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027448519) (lf 139652339056726) (lf 14027448519) (lf 14027448519)) (node (lf 1958095) (lf 5903597691702104670220) (lf 1958095) (lf 1958095))) (node (node (lf 2214797333) (lf 3539315) (lf 17181638744) (lf 2214797333)) (node (lf 103916265447589) (lf 1135032458745249820) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384967) (lf 1022425976460066828) (lf 14564384967) (lf 14564384967)) (node (lf 16712114405) (lf 5903633721598635327502) (lf 16712114405) (lf 16712114405))) (node (node (lf 53328528777241) (lf 1116987274514333740) (lf 53328528777241) (lf 53328528777241)) (node (lf 33538661785629) (lf 138550143057966) (lf 33538661785629) (lf 33538661785629)) (node (lf 1144037465285902542) (lf 1022420479841370138) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 68727329366077) (lf 7010609506107596963860) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 548875) (lf 17249067247) (lf 1153012774138593302) (lf 548875)) (node (lf 55528894275619) (lf 12080685108) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 102266661453876) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 1130507970812559392) (lf 827491) (lf 827491))) (node (node (lf 2885787659) (lf 3195173) (lf 1153025968949411872) (lf 2885787659)) (node (lf 12550774955) (lf 16912449541) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 125356808634426) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 1130507972691607612) (lf 811051) (lf 811051))) (node (node (lf 14027071633) (lf 3293521) (lf 103366441533496) (lf 14027071633)) (node (lf 8781505959233624260750) (lf 12080021532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206735) (lf 139654889193596) (lf 15101206735) (lf 15101206735)) (node (lf 17248886961) (lf 6936669403027247153164) (lf 17248886961) (lf 17248886961))) (node (node (lf 50029725442059) (lf 3441023) (lf 50029725442059) (lf 50029725442059)) (node (lf 1515577) (lf 8264979109117012951084) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1130517865209397262) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114800375) (lf 1153018271159943182) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1335443) (lf 3195139) (lf 127553416003606) (lf 1335443)) (node (lf 8412490009117514285188) (lf 1089590) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953832472922519257092) (lf 8265123228703135580212) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8707908163813707907236) (lf 1022418281489170468) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 80999653353768227677749252) (lf 3178801) (lf 1153018272636338212) (lf 80999653353768227677749252)) (node (lf 90673421238057828838834188) (lf 981897977390645326) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8043708269824413548682) (lf 9371927876426256826426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1663147) (lf 1022425980218163268) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 3539291) (lf 107764756545596) (lf 14161240211)) (node (lf 1466419) (lf 13825064988) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 9298140915524447191126) (lf 1728707) (lf 1728707)) (node (lf 811091) (lf 1153011673955860492) (lf 811091) (lf 811091))) (node (node (lf 33537051025421) (lf 229383) (lf 33537051025421) (lf 33537051025421)) (node (lf 1116994424494424216) (lf 9298122878036193493036) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1794139) (lf 1022435872601735188) (lf 1794139) (lf 1794139)) (node (lf 141303956299961) (lf 7969669061156398088212) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 319495) (lf 3244301) (lf 101165404979226) (lf 319495)) (node (lf 1035923583015338118) (lf 918836587491065914) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687948871) (lf 981896874993221686) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 1022431475763118118) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961448974183116652550) (lf 3309881) (lf 8560081975002093977638) (lf 9961448974183116652550)) (node (lf 130303739076749) (lf 1008926172358901850) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 119860592590926) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 1044959922079203408) (lf 16980484301) (lf 16980484301))) (node (node (lf 10256777027746147745798) (lf 3228009) (lf 8560226106682844512324) (lf 10256777027746147745798)) (node (lf 33538930286613) (lf 1135020364117164060) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098997070428668052) (lf 1022395190134030348) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1859795) (lf 107761535320076) (lf 1859795) (lf 1859795))) (node (node (lf 10403111055) (lf 11543085061) (lf 10403111055) (lf 10403111055)) (node (lf 9224227824150620029098) (lf 7896044228741662457902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843415) (lf 1022425977131155478) (lf 1843415) (lf 1843415)) (node (lf 9187586568371679461560) (lf 90169885884436) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1384583) (lf 3227927) (lf 90170691190816) (lf 1384583)) (node (lf 11879653541) (lf 14630469637) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 1135026961187029046) (lf 5973286983) (lf 5973286983)) (node (lf 16712016101) (lf 16845766704) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288473615) (lf 3211591) (lf 17181229094) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 1135043454465704056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893198023) (lf 136354072559706) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 7674485122781442850828) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972959257) (lf 3424633) (lf 5972959257) (lf 5972959257)) (node (lf 103915996881045) (lf 1135043453861691420) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 16845471756) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072821) (lf 1153003977508569102) (lf 2072821) (lf 2072821))) (node (node (lf 1297089471455625232) (lf 1144008872412823596) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399665325) (lf 8486430111093989425198) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401054597152) (lf 1022431474957811738) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1711436586065690684) (lf 104463537258516) (lf 1711436586065690684) (lf 1711436586065690684))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114718399) (lf 1153022669743390742) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 927840488345157684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796044462) (lf 117659824472116) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892579) (lf 1022431475360464928) (lf 1892579) (lf 1892579))) (node (node (lf 10403029131) (lf 3162407) (lf 114359947362336) (lf 10403029131)) (node (lf 11745452171) (lf 17046741118) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 139650460008506) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 1022435875286089788) (lf 1941731) (lf 1941731))) (node (node (lf 1543675923) (lf 3424599) (lf 107764488110136) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 113254932594716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556881) (lf 8486511192379956658252) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153052362330144944) (lf 6493974566855176880140) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 12550627475) (lf 1105925) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 119858310889516) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272279) (lf 16845488142) (lf 15101272279) (lf 15101272279)) (node (lf 17114783959) (lf 7010609502809062080526) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1089541) (lf 3482023) (lf 6936696432321592819738) (lf 1089541)) (node (lf 1368103) (lf 117656670355510) (lf 1368103) (lf 1368103)) (node (lf 13758931139) (lf 1008908577555300406) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 1022431475628900388) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95117487743115) (lf 3375413) (lf 1153022670682914852) (lf 95117487743115)) (node (lf 97318390292621) (lf 1035941172919189582) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386436) (lf 9371972912422530613306) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693645) (lf 1130522266879852612) (lf 7315693645) (lf 7315693645))) (node (node (lf 29139004497941) (lf 3490145) (lf 127555966140476) (lf 29139004497941)) (node (lf 3557187603) (lf 15301640220) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 9372081014206750490710) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 1153012773467504652) (lf 2023669) (lf 2023669))) (node (node (lf 33537050976269) (lf 113258757996572) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 98967723868206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547386998810) (lf 140752723279892) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 141303956283625) (lf 7010456383720266088468) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1368199) (lf 3244303) (lf 103364428267546) (lf 1368199)) (node (lf 3825541159) (lf 1008908580038639674) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 1117005965339246646) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 15235072038) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9961593105863866925062) (lf 3473723) (lf 8560118003799113007142) (lf 9961593105863866925062)) (node (lf 8707655931444491223180) (lf 1144034161180262490) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 138552290541646) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 1044959922616074328) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429659287) (lf 3391851) (lf 7969930297422576746566) (lf 14429659287)) (node (lf 93091568025198314593337364) (lf 1135024762163740700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587159) (lf 1022405085738827788) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 118756651761676) (lf 2007157) (lf 2007157))) (node (node (lf 1269903) (lf 918828891043889196) (lf 1269903) (lf 1269903)) (node (lf 9224227823600260169882) (lf 112161863598126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794263) (lf 15234940950) (lf 1794263) (lf 1794263)) (node (lf 1040507) (lf 91269397528596) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384581) (lf 3162395) (lf 8560036935707285307424) (lf 1384581)) (node (lf 15637815465) (lf 15033171973) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 1135030259721961526) (lf 7047028805) (lf 7047028805)) (node (lf 16712016073) (lf 1130506872911527992) (lf 16712016073) (lf 16712016073))) (node (node (lf 5435957261) (lf 3375437) (lf 1153022671488221232) (lf 5435957261)) (node (lf 97318524510351) (lf 963864884028997660) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 126458870415456) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 5903624713299868942348) (lf 16040927441) (lf 16040927441))) (node (node (lf 12416393367) (lf 3187075) (lf 12416393367) (lf 12416393367)) (node (lf 9002839869819446395028) (lf 8264925065921484406828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 1022401787338113038) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007221) (lf 7010456380421731205134) (lf 2007221) (lf 2007221))) (node (node (lf 123156108083344) (lf 11677319173) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916332548268) (lf 8265123225404600696878) (lf 103916332548268) (lf 103916332548268)) (node (lf 1585320401054597152) (lf 16845586458) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1153060609606975724) (lf 114359142055956) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1597573) (lf 17249067257) (lf 104463671476246) (lf 1597573)) (node (lf 99517145063587) (lf 1026919680013271092) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624713411) (lf 126455917625396) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 15235022880) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476787339) (lf 3309863) (lf 17181179936) (lf 11476787339)) (node (lf 1417261) (lf 963882479369502796) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 7896134307331279798330) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 140754334220348) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 3277145) (lf 118759604551736) (lf 10134659219)) (node (lf 97318524526761) (lf 126450682740764) (lf 97318524526761) (lf 97318524526761)) (node (lf 8265082710607389065360) (lf 8486484171881704013902) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153051262549885104) (lf 7674566187574735667212) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 14698373275) (lf 95666437472284) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289616048152) (lf 136350985551916) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 1022405086275698708) (lf 136903762043033) (lf 136903762043033)) (node (lf 66527500640313) (lf 1153025967741452302) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 565253) (lf 3178761) (lf 90170288537626) (lf 565253)) (node (lf 88859811120682653817520134) (lf 126452763508790) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 14362001462) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805324288167) (lf 140752723410980) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 774698310208405636) (lf 3522869) (lf 104464611000356) (lf 774698310208405636)) (node (lf 103915728511141) (lf 1144027564110495822) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 119860458373196) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 1022431477910601798) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182836931263069331460) (lf 3424613) (lf 114361960628286) (lf 10182836931263069331460)) (node (lf 12148170899) (lf 17046683676) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 9371981937213971415130) (lf 14161584277) (lf 14161584277)) (node (lf 2007219) (lf 7010591487311040937996) (lf 2007219) (lf 2007219))) (node (node (lf 12819112091) (lf 126452897726492) (lf 12819112091) (lf 12819112091)) (node (lf 105016045559987) (lf 981880382318624814) (lf 105016045559987) (lf 105016045559987)) (node (lf 14698569883) (lf 1022407285433204758) (lf 14698569883) (lf 14698569883)) (node (lf 136905641238713) (lf 6936696429023057936404) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 598021) (lf 3178773) (lf 114359544709146) (lf 598021)) (node (lf 7046766629) (lf 13690830853) (lf 7046766629) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 1008923970718318646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757233557544) (lf 1022420481317765168) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11745222795) (lf 3350935) (lf 7231979452087373643814) (lf 11745222795)) (node (lf 1433647) (lf 1144037459110920197) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 125358687682646) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735087) (lf 2097251) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677910037) (lf 3359091) (lf 8560262142076933308496) (lf 1677910037)) (node (lf 101716973740181) (lf 1035951066443415580) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511405016791359471638) (lf 1022418279878557708) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566565) (lf 6493920524759159963662) (lf 8389566565) (lf 8389566565))) (node (node (lf 1564823) (lf 981879285827190828) (lf 1564823) (lf 1564823)) (node (lf 68723570860085) (lf 123156980039726) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114521807) (lf 1022405086678351898) (lf 17114521807) (lf 17114521807)) (node (lf 2089211) (lf 7010591491709087449108) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646737) (lf 3490077) (lf 1153018272367902752) (lf 1646737)) (node (lf 3154485291) (lf 15301640197) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 1135043453861691446) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 1022431476971077688) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3539277) (lf 104465416306736) (lf 9731956877)) (node (lf 105015105904807) (lf 1135001672419213340) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750412361) (lf 126459138850916) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040730801) (lf 81373255860236) (lf 16040730801) (lf 16040730801))) (node (node (lf 14563877013) (lf 3416479) (lf 14563877013) (lf 14563877013)) (node (lf 34638441930775) (lf 8264952087519248678956) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 1022408384407977998) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 87970459942926) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476967587) (lf 927837189676056622) (lf 11476967587) (lf 11476967587)) (node (lf 1135011022429913260) (lf 8486511175887282241582) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17248821457) (lf 1022407286104293408) (lf 17248821457) (lf 17248821457)) (node (lf 1139548161054703804) (lf 7010456384819777716246) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 548871) (lf 1720444884832075838) (lf 1153009475603660822) (lf 548871)) (node (lf 8338730055520019054755) (lf 1144009971924451374) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705583) (lf 12080037940) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345441441) (lf 1022418281220735008) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1138699) (lf 3277089) (lf 103364830920736) (lf 1138699)) (node (lf 3959808043) (lf 16643981317) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 117660227125306) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 1044959920468590648) (lf 909387) (lf 909387))) (node (node (lf 11879456909) (lf 3211601) (lf 127555160834096) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 981880382318559260) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396644407632368042000) (lf 139653412798566) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17248919729) (lf 5903651734897633214476) (lf 17248919729) (lf 17248919729))) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 102266124582956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 1130507969604599822) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 1153012773601722382) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204363) (lf 17249050849) (lf 1153035863883120662) (lf 1204363)) (node (lf 125906229469349) (lf 1144013270325116980) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 8265060178308352278580) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 140754333990944) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 3408175) (lf 7231916400593078714404) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 1135019265209892940) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893197963) (lf 9150548933142830039098) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 1044959920871243838) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 3440987) (lf 104466221613116) (lf 12013723795)) (node (lf 11879686313) (lf 1008908577555300380) (lf 11879686313) (lf 11879686313)) (node (lf 6107586579) (lf 9372081009808703979598) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 6936714439023520940044) (lf 974947) (lf 974947))) (node (node (lf 33537319477275) (lf 102263507337244) (lf 33537319477275) (lf 33537319477275)) (node (lf 136351858458776) (lf 8265069181109560524844) (lf 136351858458776) (lf 136351858458776)) (node (lf 136904298930377) (lf 1130507970007253012) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543862660726840) (lf 17181032462) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1105927) (lf 3326217) (lf 96767358402586) (lf 1105927)) (node (lf 8486285992611741450374) (lf 12482723845) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 16643981366) (lf 47834058006599) (lf 47834058006599)) (node (lf 8781695141208057757862) (lf 1130507971215212582) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1171471) (lf 3211577) (lf 17181212708) (lf 1171471)) (node (lf 130304007577741) (lf 1117010364258517078) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 138552156323916) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 1022435876628267088) (lf 16980484325) (lf 16980484325))) (node (node (lf 810731505810817156) (lf 3457383) (lf 17181425726) (lf 810731505810817156)) (node (lf 33538930286643) (lf 1026933971449659420) (lf 33538930286643) (lf 33538930286643)) (node (lf 134154915823812) (lf 9298194964217533874272) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056419) (lf 1153024868095590412) (lf 2056419) (lf 2056419))) (node (node (lf 12819112079) (lf 94566925910060) (lf 12819112079) (lf 12819112079)) (node (lf 103916399583387) (lf 1144009971319881774) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101288655) (lf 1022421579084578838) (lf 15101288655) (lf 15101288655)) (node (lf 9445854497302812360920) (lf 6493992585651732906004) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1106053) (lf 3326229) (lf 6125057710773940551712) (lf 1106053)) (node (lf 11879653543) (lf 14362386518) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 1026940568519524406) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 1022431476434206768) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 3293509) (lf 118758396592166) (lf 1187857)) (node (lf 25841409253391) (lf 1144039658604183652) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858267791) (lf 123159932829786) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958063) (lf 6124958620587021942796) (lf 1958063) (lf 1958063))) (node (node (lf 3825410069) (lf 3252619) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447573) (lf 1144039658134208540) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577667287) (lf 1022431474018287628) (lf 16577667287) (lf 16577667287)) (node (lf 2040053) (lf 6936651389728249266190) (lf 2040053) (lf 2040053))) (node (node (lf 53328528777233) (lf 1135001673023848492) (lf 53328528777233) (lf 53328528777233)) (node (lf 68723570810925) (lf 139649654702126) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 1022421579353014298) (lf 1843297) (lf 1843297)) (node (lf 1711436586065756268) (lf 7969840197942238478356) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 286739) (lf 17249067199) (lf 96767089967126) (lf 286739)) (node (lf 55528357437477) (lf 12080701492) (lf 55528357437477) (lf 55528357437477)) (node (lf 140200551866543) (lf 7896044232040197341236) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 1022424878290599968) (lf 843875) (lf 843875))) (node (node (lf 1812062219) (lf 3227941) (lf 107762877497376) (lf 1812062219)) (node (lf 11611234443) (lf 16912523388) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 126456320278586) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 1022424880169648188) (lf 614443) (lf 614443))) (node (node (lf 14027202705) (lf 3342673) (lf 1153024871048380472) (lf 14027202705)) (node (lf 1450033) (lf 1135006070465789980) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 9371873843126332932172) (lf 14027448465) (lf 14027448465)) (node (lf 15638077617) (lf 7010456379322219577356) (lf 15638077617) (lf 15638077617))) (node (node (lf 50031738724379) (lf 3473791) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813353) (lf 112161729380396) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691900403601495359512) (lf 1022435872199081998) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130791) (lf 7010591488410552565774) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597587) (lf 3227907) (lf 17181098006) (lf 1597587)) (node (lf 8412526037914533249156) (lf 1105974) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 9150566944242804670516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074083391570215076) (lf 1022420480512458788) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000833945388945089052676) (lf 3211569) (lf 7010591500505180471332) (lf 81000833945388945089052676)) (node (lf 90673421238059478307602444) (lf 1008919575154917454) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 8412724206189379584058) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 1022431477776384068) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 108864268189756) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 14362001436) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 8486511197877514797142) (lf 1728659) (lf 1728659)) (node (lf 811059) (lf 6494001588452941152268) (lf 811059) (lf 811059))) (node (node (lf 18143888187405) (lf 1105948) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 8265123224305089069100) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 15234924564) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775456473) (lf 82473304375316) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 581639) (lf 3260685) (lf 1153022670011826202) (lf 581639)) (node (lf 1384489) (lf 927843786745823290) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 1008918473160097846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 1130517866820010022) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9961593089371192508422) (lf 3359035) (lf 1153018272770555942) (lf 9961593089371192508422)) (node (lf 130304812884109) (lf 1035947769988956250) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697804) (lf 123159127523406) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980484269) (lf 1130531063778312272) (lf 16980484269) (lf 16980484269))) (node (node (lf 84023517546404981246148614) (lf 3309929) (lf 118760409858116) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 981902372551442460) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154513055892) (lf 1022398488668962828) (lf 134154513055892) (lf 134154513055892)) (node (lf 1859763) (lf 108861046964236) (lf 1859763) (lf 1859763))) (node (node (lf 12819062935) (lf 11543814188) (lf 12819062935) (lf 12819062935)) (node (lf 9224227824150620029082) (lf 8264979110216524578862) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843407) (lf 1022431474689376278) (lf 1843407) (lf 1843407)) (node (lf 9445854497302006923448) (lf 1153011674492731412) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1646727) (lf 3277079) (lf 8560027928508030550048) (lf 1646727)) (node (lf 12416524453) (lf 14630821978) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 1144034160575987766) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 1044959919931719728) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957263) (lf 3260743) (lf 7010591507102250238000) (lf 5435957263)) (node (lf 91277957943849737030778894) (lf 94561624227868) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893197967) (lf 138553095848026) (lf 13893197967) (lf 13893197967)) (node (lf 17114718383) (lf 78074720927756) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155865) (lf 3449251) (lf 5973155865) (lf 5973155865)) (node (lf 6936804533563976614036) (lf 1144052852273938460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1044959917515800588) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 5903651735997144842254) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625756950164750401552) (lf 810743599364210734) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139100906021045) (lf 9150512897748741242926) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769312) (lf 1022435873004388378) (lf 193520556769312) (lf 193520556769312)) (node (lf 14020088513050675347516) (lf 1153025968144105492) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1138821) (lf 9445881521099734106302) (lf 7010609507207108591638) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 981883683739484212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 119858847760436) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1130517866417356832) (lf 1859779) (lf 1859779))) (node (node (lf 11476770955) (lf 3211559) (lf 1153035864554209312) (lf 11476770955)) (node (lf 12550758563) (lf 17046683655) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 7896125300132025040954) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 15235252284) (lf 2056429) (lf 2056429))) (node (node (lf 1812111379) (lf 3490135) (lf 108863999754296) (lf 1812111379)) (node (lf 1369121227842879504) (lf 117653515976732) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027432081) (lf 9298167931624653324364) (lf 14027432081) (lf 14027432081)) (node (lf 1071986469257216176) (lf 6789122472035066576908) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14698111123) (lf 125353386082309) (lf 14698111123) (lf 14698111123)) (node (lf 11511025036863824265240) (lf 123156845821996) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384969) (lf 1044959917650018318) (lf 14564384969) (lf 14564384969)) (node (lf 16577781975) (lf 103363622961166) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 106501) (lf 3514795) (lf 7010483408616565243930) (lf 106501)) (node (lf 56628540203047) (lf 119855693643830) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311491) (lf 1116994970222805046) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 1022435873675477028) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112709673787531) (lf 3391797) (lf 7010609514903689986084) (lf 112709673787531)) (node (lf 103915460059301) (lf 1035941173053407310) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531386380) (lf 9372062984415078187066) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693613) (lf 15235317828) (lf 7315693613) (lf 7315693613))) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 17181409340) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 15435874332) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 8412724223781565628506) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 7010555458514021908492) (lf 2056437) (lf 2056437))) (node (node (lf 10478020867438799962124) (lf 117656804573212) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 94905178124558541550600218) (lf 8264952088618760306734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 1022401787874983958) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141303956283609) (lf 84672327663636) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1630343) (lf 3260687) (lf 1153024869035114522) (lf 1630343)) (node (lf 7046766631) (lf 1026922978548154426) (lf 7046766631) (lf 7046766631)) (node (lf 127007486173379) (lf 1135020364117164086) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282128667113555558440) (lf 1044959919260631078) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96216999387275) (lf 3506491) (lf 1153022670817132582) (lf 96216999387275)) (node (lf 8707709976289488486540) (lf 1035951068523839584) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 139651802185806) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 1130531064315183192) (lf 7449927759) (lf 7449927759))) (node (node (lf 14429642899) (lf 3457387) (lf 114362497499206) (lf 14429642899)) (node (lf 93091568025196665124454420) (lf 1035947767908483100) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 1022407284762116108) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599349) (lf 127552744914956) (lf 8389599349) (lf 8389599349))) (node (node (lf 1564827) (lf 927836090164428844) (lf 1564827) (lf 1564827)) (node (lf 1548349) (lf 113261375242286) (lf 1548349) (lf 1548349)) (node (lf 17114554575) (lf 16845553686) (lf 17114554575) (lf 17114554575)) (node (lf 1007707) (lf 7010555462912068419604) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646725) (lf 3244315) (lf 1153012774809681952) (lf 1646725)) (node (lf 15637881001) (lf 15033475168) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 1144037459110920246) (lf 5973352521) (lf 5973352521)) (node (lf 16712016041) (lf 1022421581366280248) (lf 16712016041) (lf 16712016041))) (node (node (lf 3288604689) (lf 3391821) (lf 7010609521500759752752) (lf 3288604689)) (node (lf 105015240155303) (lf 1008900880973791260) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523156041) (lf 136354475212896) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040927409) (lf 6051198665889813790732) (lf 16040927409) (lf 16040927409))) (node (node (lf 14563877015) (lf 3219847) (lf 14563877015) (lf 14563877015)) (node (lf 9002857884217955877012) (lf 98967589650476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650887) (lf 1022405085873045518) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 84671925010446) (lf 2023543) (lf 2023543))) (node (node (lf 1335331) (lf 11678031918) (lf 1335331) (lf 1335331)) (node (lf 1135011022429913260) (lf 9298140893534214635566) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101272273) (lf 1044959918455324698) (lf 15101272273) (lf 15101272273)) (node (lf 9445872513900345131196) (lf 118757188632596) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138823) (lf 141304358969569) (lf 1153025968278323222) (lf 1138823)) (node (lf 99517413499043) (lf 1035926879402246196) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624729795) (lf 136351522422836) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 16845635616) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13624270987) (lf 3375405) (lf 7010510435711887654948) (lf 13624270987)) (node (lf 33538393350181) (lf 981896877879017548) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698520779) (lf 9150512904345811009594) (lf 14698520779) (lf 14698520779)) (node (lf 2056431) (lf 1022425979815510078) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 3293529) (lf 1153040264211398712) (lf 10403094675)) (node (lf 97318524526737) (lf 136347495350300) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 9371927887421373104206) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 87970325725196) (lf 974965) (lf 974965))) (node (node (lf 120409073868947) (lf 98964972404764) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280873) (lf 138550008840236) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101272265) (lf 1022407285298987028) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164312) (lf 108861181181966) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1155205) (lf 3211529) (lf 6494001596149522546714) (lf 1155205)) (node (lf 96218610196643) (lf 126452897726518) (lf 96218610196643) (lf 96218610196643)) (node (lf 15369576645) (lf 14630469686) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 1022413883576811558) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918813498284261508) (lf 3424567) (lf 1153025969217847332) (lf 918813498284261508)) (node (lf 97318390243469) (lf 981902375437156438) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 123158993305676) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941733) (lf 1022435875957178438) (lf 1941733) (lf 1941733))) (node (node (lf 99516071190675) (lf 3457381) (lf 1153035866567475262) (lf 99516071190675)) (node (lf 12550824099) (lf 981896874993221660) (lf 12550824099) (lf 12550824099)) (node (lf 16443449541) (lf 9372063002007264231514) (lf 16443449541) (lf 16443449541)) (node (lf 2056439) (lf 101164465455116) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 138547391594524) (lf 1319067) (lf 1319067)) (node (lf 105016045559979) (lf 1008901980485500974) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698504347) (lf 1022408384944848918) (lf 14698504347) (lf 14698504347)) (node (lf 141303956185305) (lf 7010483405318030360596) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 204817) (lf 3195157) (lf 1153035864151556122) (lf 204817)) (node (lf 3825606697) (lf 13691297868) (lf 3825606697) (lf 3825606697)) (node (lf 8486430125394151096454) (lf 1035945568885194806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257893) (lf 1022421580829409328) (lf 15638257893) (lf 15638257893))) (node (node (lf 13892706443) (lf 3547567) (lf 104464745218086) (lf 13892706443)) (node (lf 34637904994343) (lf 1144037459715145824) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758518798) (lf 126458199326806) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449731119) (lf 2097379) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214797335) (lf 3391859) (lf 127557308317776) (lf 2214797335)) (node (lf 103915996995749) (lf 1117015860944044060) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419007622332438) (lf 1022420478901846028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566517) (lf 7010429358823966933006) (lf 8389566517) (lf 8389566517))) (node (node (lf 1564815) (lf 1008900883457245228) (lf 1564815) (lf 1564815)) (node (lf 33539064438813) (lf 125356003328046) (lf 33539064438813) (lf 33539064438813)) (node (lf 1761487) (lf 1022407285701640218) (lf 1761487) (lf 1761487)) (node (lf 2056411) (lf 7969822183543728963604) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1384601) (lf 3522845) (lf 7969822190140798730272) (lf 1384601)) (node (lf 3020251171) (lf 15301910628) (lf 3020251171) (lf 3020251171)) (node (lf 14027399367) (lf 1144050653250650166) (lf 14027399367) (lf 14027399367)) (node (lf 1007725) (lf 1022435875017654328) (lf 1007725) (lf 1007725))) (node (node (lf 10805715087) (lf 3359055) (lf 1153025970023153712) (lf 10805715087)) (node (lf 105015105872015) (lf 11677319196) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395921) (lf 138553766936676) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248919785) (lf 1153002877862707212) (lf 17248919785) (lf 17248919785))) (node (node (lf 12416458905) (lf 3441021) (lf 12416458905) (lf 12416458905)) (node (lf 31339772698647) (lf 11543167020) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1022413881966198798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 1153009475066789902) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013838499) (lf 981880385204600878) (lf 12013838499) (lf 12013838499)) (node (lf 138551150149804) (lf 9298167915131978907694) (lf 138551150149804) (lf 138551150149804)) (node (lf 15101206689) (lf 1130493677161185312) (lf 15101206689) (lf 15101206689)) (node (lf 2089087) (lf 84672461881366) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155659) (lf 14093884496544902529086) (lf 7305658333195195957270) (lf 155659)) (node (lf 1351717) (lf 98964972421172) (lf 1351717) (lf 1351717)) (node (lf 69823216672815) (lf 981883680853508148) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345375905) (lf 1022420480244023328) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1006739467) (lf 3326241) (lf 1153024869437767712) (lf 1006739467)) (node (lf 11745468587) (lf 16644087928) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 119859250413626) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 140752723574840) (lf 909355) (lf 909355))) (node (node (lf 14026940557) (lf 3244369) (lf 17181311024) (lf 14026940557)) (node (lf 8781505959783715651726) (lf 1008901980485435420) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448525) (lf 138555109113976) (lf 14027448525) (lf 14027448525)) (node (lf 15906513073) (lf 6493947545257412608012) (lf 15906513073) (lf 15906513073))) (node (node (lf 50029725442067) (lf 3383707) (lf 50029725442067) (lf 50029725442067)) (node (lf 93696104703966975552176150) (lf 7527109346167288709164) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769417) (lf 1022425976594284558) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798647) (lf 7674638246268285353998) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335435) (lf 17249018081) (lf 118757322850326) (lf 1335435)) (node (lf 125906229502117) (lf 102263507337270) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505150531) (lf 9150548929844295155764) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041039229124) (lf 1022408385884373028) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 42333143965709) (lf 3457327) (lf 96768029491236) (lf 42333143965709)) (node (lf 90673421238059478307651620) (lf 963883578881130574) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 9371909862027747311674) (lf 14698504387) (lf 14698504387)) (node (lf 2056395) (lf 140752723623998) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 3473755) (lf 8560145037491505184828) (lf 14161207443)) (node (lf 11879686289) (lf 1035930175722176540) (lf 11879686289) (lf 11879686289)) (node (lf 1761491) (lf 8412697199984778100822) (lf 1761491) (lf 1761491)) (node (lf 974931) (lf 7231862344203410636812) (lf 974931) (lf 974931))) (node (node (lf 15944730714125) (lf 229381) (lf 15944730714125) (lf 15944730714125)) (node (lf 1116994424494424216) (lf 8043744281021662281772) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930329) (lf 1022425976996937748) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956300009) (lf 5903633724897170210836) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 122887) (lf 3178765) (lf 1153018271965249562) (lf 122887)) (node (lf 1035920284480454790) (lf 12483338298) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630151028807) (lf 16912449590) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 1022424878693253158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 43433863553039) (lf 3227961) (lf 6789194543922755797030) (lf 43433863553039)) (node (lf 103915460010125) (lf 1135024762768031830) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697860) (lf 139651667968076) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676941) (lf 1130522267685158992) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 3178857) (lf 108864805060676) (lf 1237015)) (node (lf 31339638579221) (lf 1035941170838618140) (lf 31339638579221) (lf 31339638579221)) (node (lf 118761350267028) (lf 9371981940512506298464) (lf 118761350267028) (lf 118761350267028)) (node (lf 2056403) (lf 104463000387596) (lf 2056403) (lf 2056403))) (node (node (lf 1319055) (lf 837764097616855084) (lf 1319055) (lf 1319055)) (node (lf 105015911276715) (lf 102266258800686) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843419) (lf 1130507970141470742) (lf 1843419) (lf 1843419)) (node (lf 9445854497302812360888) (lf 6936714443421567451156) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1187975) (lf 3162391) (lf 6493992592248802672672) (lf 1187975)) (node (lf 12416524455) (lf 14362001415) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 1035947767908483126) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 1022435874480783408) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140973581) (lf 3342661) (lf 8560262118987189125158) (lf 1140973581)) (node (lf 34637770743823) (lf 1144039658738401380) (lf 34637770743823) (lf 34637770743823)) (node (lf 16040730831) (lf 125358956118106) (lf 16040730831) (lf 16040730831)) (node (lf 17114718439) (lf 6493893502061884063756) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893717) (lf 3375481) (lf 5972893717) (lf 5972893717)) (node (lf 101716973625493) (lf 1135033558256893980) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384919) (lf 1022435872064864268) (lf 14564384919) (lf 14564384919)) (node (lf 16712114357) (lf 7305586271203111387150) (lf 16712114357) (lf 16712114357))) (node (node (lf 1297054836503805968) (lf 1135001673158066220) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 68723570810909) (lf 7896134300734210031662) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332287299617) (lf 1130507970409906202) (lf 53332287299617) (lf 53332287299617)) (node (lf 14020088513050675347516) (lf 103364025614356) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 548883) (lf 17114783983) (lf 7010591492808599076886) (lf 548883)) (node (lf 55528894308389) (lf 918833288956182580) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 112162266251316) (lf 17114325179) (lf 17114325179)) (node (lf 811075) (lf 1130511269347491872) (lf 811075) (lf 811075))) (node (node (lf 2885902347) (lf 3260709) (lf 108862389141536) (lf 2885902347)) (node (lf 11745452195) (lf 16912539772) (lf 11745452195) (lf 11745452195)) (node (lf 8560262142083443769540) (lf 136351925076026) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 109412288176133264657432618) (lf 1022425979681292348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7674638256168252850316) (lf 3359063) (lf 104465953177656) (lf 7674638256168252850316)) (node (lf 11215841098488869093392) (lf 102258474139676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432137) (lf 8043744298613848326220) (lf 14027432137) (lf 14027432137)) (node (lf 17248690353) (lf 7969687071156861091852) (lf 17248690353) (lf 17248690353))) (node (node (lf 50031738707979) (lf 3506559) (lf 50031738707979) (lf 50031738707979)) (node (lf 31339772813337) (lf 113261241024556) (lf 31339772813337) (lf 31339772813337)) (node (lf 103972048137830297584074776) (lf 1130522263255973902) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 101164599672846) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597603) (lf 3260675) (lf 6493974574551758274586) (lf 1597603)) (node (lf 8412526040113556504708) (lf 112159112134710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940561512800755716) (lf 9371972909123995729972) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 1022421580024102948) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3244337) (lf 7674674287159932289060) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1008919575289135182) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 9298167921729048674362) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1130517868833275972) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3375457) (lf 114361826410556) (lf 1220629)) (node (lf 3959857203) (lf 14630469660) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 9298167937122211463254) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 7010510422517748121612) (lf 679987) (lf 679987))) (node (node (lf 33537319477269) (lf 112159112134684) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638710399003) (lf 8486511174787770613804) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558312547387064394) (lf 16845537300) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 136905775456441) (lf 5903651739295679725588) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1171591) (lf 3162383) (lf 7010609509406131847194) (lf 1171591)) (node (lf 2751782949) (lf 963872583764852794) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 1026932871938015286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 1022435873809694758) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370723237347941498886) (lf 3391803) (lf 7010591501604692099110) (lf 81605370723237347941498886)) (node (lf 6936768500368374268044) (lf 1117012563281772634) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 126457662455886) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 140752723771472) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256777044238889312262) (lf 3342697) (lf 8560262135479863541828) (lf 10256777044238889312262)) (node (lf 33538661720085) (lf 1035945568885194780) (lf 33538661720085) (lf 33538661720085)) (node (lf 134154915709076) (lf 1022399588180606988) (lf 134154915709076) (lf 134154915709076)) (node (lf 1728691) (lf 114358605185036) (lf 1728691) (lf 1728691))) (node (node (lf 1269911) (lf 11543830572) (lf 1269911) (lf 1269911)) (node (lf 9224227824150619963546) (lf 9150422825756193669166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2089185) (lf 1022435872735952918) (lf 2089185) (lf 2089185)) (node (lf 9445854496202495295672) (lf 6494001592850987663380) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1187973) (lf 3293463) (lf 1153011675298037792) (lf 1187973)) (node (lf 15637749925) (lf 14630469639) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 1026943867054456886) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 140752723509296) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214731789) (lf 3293511) (lf 101166881374256) (lf 2214731789)) (node (lf 97318524510375) (lf 11543085084) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040714383) (lf 139652607492186) (lf 16040714383) (lf 16040714383)) (node (lf 16040714415) (lf 5534689831825006821388) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268893333) (lf 3473785) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424759972) (lf 783720896786710572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134471) (lf 140752723214348) (lf 14430134471) (lf 14430134471)) (node (lf 2007269) (lf 6125012664882062114830) (lf 2007269) (lf 2007269))) (node (node (lf 15100813465) (lf 95666437537838) (lf 15100813465) (lf 15100813465)) (node (lf 139100906021037) (lf 9371873826633658515502) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556703776) (lf 1130522264061280282) (lf 193520556703776) (lf 193520556703776)) (node (lf 141304224719037) (lf 107762072190996) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1204357) (lf 141304359002361) (lf 103364159832086) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 981883683873701940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5570601027) (lf 123157382692916) (lf 5570601027) (lf 5570601027)) (node (lf 1859747) (lf 1022435873407041568) (lf 1859747) (lf 1859747))) (node (node (lf 13624254603) (lf 3227943) (lf 118757993938976) (lf 13624254603)) (node (lf 12550758539) (lf 17046757502) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 8265060181606887161914) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 16845865020) (lf 1941707) (lf 1941707))) (node (node (lf 1812127763) (lf 3178841) (lf 114361557975096) (lf 1812127763)) (node (lf 1369121227842846736) (lf 119852807667740) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101206729) (lf 9371954907919625748556) (lf 15101206729) (lf 15101206729)) (node (lf 1153052362329948336) (lf 6936696424625011425292) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 12550627467) (lf 126452897726469) (lf 12550627467) (lf 12550627467)) (node (lf 94300641405253634983526424) (lf 125355869110316) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711885015) (lf 140752723230734) (lf 16711885015) (lf 16711885015)) (node (lf 1144050661371723990) (lf 1153024868229808142) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 172037) (lf 3547567) (lf 87971265249306) (lf 172037)) (node (lf 88858040197222780681601030) (lf 123154228576310) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369543875) (lf 13690830902) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 15235055652) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 112711552835723) (lf 3424565) (lf 103365099356196) (lf 112711552835723)) (node (lf 95119232770189) (lf 1117005966212005966) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 113263388508236) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 1044959921273897028) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182728842672787832836) (lf 3375461) (lf 107764890763326) (lf 10182728842672787832836)) (node (lf 12550840499) (lf 16643981340) (lf 12550840499) (lf 12550840499)) (node (lf 14564352197) (lf 9298167939321234718810) (lf 14564352197) (lf 14564352197)) (node (lf 2007267) (lf 96766418878476) (lf 2007267) (lf 2007267))) (node (node (lf 10478020865789331144716) (lf 123154362794012) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178115550791936065562) (lf 11677384750) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 1022405086409916438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141303956283577) (lf 6051252713483388846100) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 139271) (lf 3293455) (lf 104463939911706) (lf 139271)) (node (lf 3288670245) (lf 1026922978682372154) (lf 3288670245) (lf 3288670245)) (node (lf 127008023044291) (lf 1144027563506122806) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751456828358694338600) (lf 140752723427366) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11745239183) (lf 3522875) (lf 7010609516003201613862) (lf 11745239183)) (node (lf 8707709974640019669132) (lf 1135030260326170720) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 119861129461846) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927727) (lf 140752723837016) (lf 7449927727) (lf 7449927727))) (node (node (lf 963853893275631750) (lf 3285391) (lf 118760544075846) (lf 963853893275631750)) (node (lf 103916265447603) (lf 1117012562409111580) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104419557713788998) (lf 1022408384273760268) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131109) (lf 17181016076) (lf 8121131109) (lf 8121131109))) (node (node (lf 12819030159) (lf 963864887317676076) (lf 12819030159) (lf 12819030159)) (node (lf 33539064504365) (lf 117659421818926) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794255) (lf 1044959918186889238) (lf 1794255) (lf 1794255)) (node (lf 1007675) (lf 96766955749396) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253521) (lf 3277083) (lf 7674638256163890004000) (lf 1253521)) (node (lf 8560118009301034123428) (lf 15033171975) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047094345) (lf 1117019159478976566) (lf 7047094345) (lf 7047094345)) (node (lf 9150634525732254580904) (lf 1130507972423172152) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5436088337) (lf 3440973) (lf 103365904662576) (lf 5436088337)) (node (lf 97318524477583) (lf 1035922479140667420) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412365) (lf 138553498501216) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248936145) (lf 6936642381429482881036) (lf 17248936145) (lf 17248936145))) (node (node (lf 10805780629) (lf 3375485) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424645268) (lf 7896017206044386557996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430036119) (lf 1130491476929937422) (lf 14430036119) (lf 14430036119)) (node (lf 8523817079) (lf 6493974567954688507918) (lf 8523817079) (lf 8523817079))) (node (node (lf 2617548835) (lf 11678048302) (lf 2617548835) (lf 2617548835)) (node (lf 138551150198964) (lf 9371927869829187059758) (lf 138551150198964) (lf 138551150198964)) (node (lf 17248821465) (lf 140752723329050) (lf 17248821465) (lf 17248821465)) (node (lf 1153060609606975676) (lf 127553281785876) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 1204359) (lf 17249067233) (lf 107762206408726) (lf 1204359)) (node (lf 125905692565667) (lf 1116991672560844852) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 138550545711156) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 1044959918857977888) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11476885643) (lf 3457325) (lf 8560036937906308562980) (lf 11476885643)) (node (lf 26941055082509) (lf 1008918475777507404) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 9371873833230728282170) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 1022431477373730878) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 3342681) (lf 127555697705016) (lf 12013707411)) (node (lf 11879702701) (lf 138546787041308) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 8486511193479468286030) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 1153009474932572172) (lf 958563) (lf 958563))) (node (node (lf 981886983751221386) (lf 98965106622492) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136901614280857) (lf 139649520484396) (lf 136901614280857) (lf 136901614280857)) (node (lf 16711950553) (lf 1022418280415428628) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164280) (lf 114358739402766) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1220741) (lf 3227913) (lf 7010510430214329516058) (lf 1220741)) (node (lf 127005338443943) (lf 136348368306230) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369609413) (lf 15033172022) (lf 15369609413) (lf 15369609413)) (node (lf 131407143297191) (lf 1022418281623388198) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046280383705464964) (lf 3473719) (lf 107763145932836) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 1008923973201428566) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 125358016593996) (lf 130306155323589) (lf 130306155323589)) (node (lf 2072813) (lf 15235334214) (lf 2072813) (lf 2072813))) (node (node (lf 10268876947) (lf 3359079) (lf 118760007204926) (lf 10268876947)) (node (lf 12550824083) (lf 1144026463994478620) (lf 12550824083) (lf 12550824083)) (node (lf 14564237461) (lf 9372081016405773746266) (lf 14564237461) (lf 14564237461)) (node (lf 2023651) (lf 1153022669072302092) (lf 2023651) (lf 2023651))) (node (node (lf 10805764239) (lf 139647037456412) (lf 10805764239) (lf 10805764239)) (node (lf 105016045559963) (lf 1035923578652377134) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 1022413882503069718) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185273) (lf 7969714097152671875092) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 335889) (lf 3227925) (lf 118757591285786) (lf 335889)) (node (lf 7046832169) (lf 13825064965) (lf 7046832169) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 1117010363385823286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835916005) (lf 1130507971886301232) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 113811198697611) (lf 3195205) (lf 1153025969352065062) (lf 113811198697611)) (node (lf 26941189316623) (lf 1035953267681312868) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 136353804124246) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958119) (lf 2097403) (lf 1958119) (lf 1958119))) (node (node (lf 3825410071) (lf 3424627) (lf 17181573200) (lf 3825410071)) (node (lf 103915996995733) (lf 1135030259721961500) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384979) (lf 1022421578413490188) (lf 14564384979) (lf 14564384979)) (node (lf 7852564533) (lf 81373390077966) (lf 7852564533) (lf 7852564533))) (node (node (lf 855771900466610318) (lf 1026915281966759980) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 68723570860077) (lf 126455514972206) (lf 68723570860077) (lf 68723570860077)) (node (lf 2089175) (lf 1022408385213284378) (lf 2089175) (lf 2089175)) (node (lf 2056379) (lf 101165002326036) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1646745) (lf 3178785) (lf 101165807632416) (lf 1646745)) (node (lf 3959791659) (lf 15435874309) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 1144052852273938486) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 12348842040) (lf 893003) (lf 893003))) (node (node (lf 11879456911) (lf 3457359) (lf 107763951239216) (lf 11879456911)) (node (lf 131403384938639) (lf 918829986595848220) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553310987325458780586000) (lf 139653278580836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906709713) (lf 7010438364923710062604) (lf 15906709713) (lf 15906709713))) (node (node (lf 14563942553) (lf 3473789) (lf 14563942553) (lf 14563942553)) (node (lf 34638307680279) (lf 918828887084285996) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777753) (lf 1022418280012775438) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 7010501416418004992014) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476983971) (lf 1008901983103090734) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 9371954891426951331886) (lf 1564735) (lf 1564735)) (node (lf 17248821409) (lf 1022408385615937568) (lf 17248821409) (lf 17248821409)) (node (lf 1720444884832141422) (lf 6789122477532624715798) (lf 1720444884832141422) (lf 1720444884832141422)))))))
set_option maxRecDepth 524288 in
private def p39968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a5c2e086ad0a6a14cc146828900614af620f84190a894aee19f833d2491498e3ed86ed24c54ae646b88dd12554ade3ed87910dce205295ac7d7080649ea912c7dd24494ace3ec9224a45748ac40a491392da244a958c93512014abe0c08271021a020a956c8dd11ad4aae45f92a992b22512914c7d7080648a2953c4590c814a961958750a547261446688018fa6200439483b0a54346d44bb529f8a3e16ba94ec44b1d854a6e3ef87f50e760f2a47ac8f512f624c247ec98711f948c63069230a5331dfc36987fea52f1a8c3a585c0a52b112c31952439266490a949c6bb015246ba948cfeb035e4222947c50709e1497624c84c692a7121c04149239246254c92e524b89e61924388516b8fbe45a41e8916b067a0cfc92551a58fbe1fdc3fc873b234921ce0f4819110fe25cc439528d910a4a2e4208062a2d31f7c3558295052e45a2463c965118d247648e88cb925a232a2acc51f0ab14a263608710a50f20e43ff522b8e860f2a4aac6e50e2d1a3e4aa868e92f31b0c2519270906320c44bc48398faa26144c48839106225dc491922b0cfe1faa91dc7d5092a1adc91d5285907225dc3f3528385221ab2940c73b0e9e152293fc9871241490e3ea85b30b621a1492148058fa6201293ec6d9100949ee3c1880292671f444c28989107220c44bb892324f520d641a8932a423018c908839aa4f716cc2d8867f0e421f9293cc76b0a91499e35c92670ffd49de295852d006149d61398328a4e71b6c3e98783080e2002938c6e30d59128625284a1006149be3e987e524db20cc935c7d30efe1b4c4005269893248f2933c8330fd5499640c8814a4c7103440a526184d2098c314525f8c26185c122525d8b5e1cac347525b896a488c479872b12a320e44a8868ea4b31fb492bc68f12ee261c4a85255906a24a2929c6b724a31f4c92787e5232b25dc41c8921130a4652927c4970db21f4c38e87210ffe46c42d7524d92f6248a925c4a924950676050819d2497129c0185249893e126c01851b1a362248a923c3ef0d9a0b42922c9431315490e39387fea483185430b8030a47f1e043ff48f992b223e291ec6cf23dd48ee4c488311246261441c89770fca1c842d752398fa6200291bc6110ed21b1431452358402092a454c0e10522102c18348a585220c1a419d21b1309135e30688cf11a620c441988a512822554176863709ae1a3a41bc8371151250e4b68942a4670a1417543a5874a1a3a918c44b0c6d4866403921905d548be347892712b225528d3d1a7100d48b60c691a8a4571f542d787210fd148a619a83b0a44f0a1419a83b88fff1f4c3ff52258ed61fca911c5af096a4886490898711e5487e4748946a43b248490dc98712ed229e4ac88a6a433229c4ac898ca42f090c3758246a42b014c12186eb2391484e1cc806324232324420c9571081483e20c845c86ef010413181f904590db61b6873b06ed483608481f2817700f416080baa41703bc0f341218242047c3a8405980be016404480aaa4130cdc1e552078dca030c05d86c1012e0a4c35652058bfe17f438b455f8abe15943a85203807e05e404151d98c7a12048ec463f8c2618fc356520183f208aa8ffc77306e147f602a841d0932116a8bdc3df22f547ee0298287051209128fcc6110c2a11028fbc26504c60b428fac4eb083a116a8f9d1f123e6118422f84e30832131a8f9c47b08fa131a8f8c4eb22cd47be3ef828b0d5947b60c0848d23cd47ae374907389321ab2836d06520e6093c836506584aa096c83251e9807a0b2c26180bea3b3014c8ec506784be096c83351e780a6099c04151e5823a05128f1c25d072947862de86aca3bf04740bc8144a3bb0a1c36791db893a1ab28ecc247005e117a2b7c5750ade1d428ebc0550902020a8eac03d23a1474e16391cca3a304741b38144a39f473405e86cf05a1473601e80baa39725ec4a0488b92ea222a8e2c05323894726131805303f2091a8e3c2f52385471612380190105470e0298265049123a64b988e8a3831f4446688d5107220d44bb89290b6216cc390867f0fd946fe3ec86c50ed21fd28dec48b010546ee33d86810e620ec44af896d11a146e68c1868d096d46de0ca8199006146d64c388cca3671f4c19a87830772462440051b1906226228d7c4f7092612d28d6c4f70bdd46ae3e988cf11aa20c441a898912521ffc34285b2a3071aec8c151a98fa6101436d8285100a469e8c483b4a2ff182c3af86b522fd469634c83caa3470cdc1ba51a18c22189a8cfc86b12ca214a8cec207061a0a9a8cdc30d0551466629491978fba12742e051958fa61b6424b87ff0e4e16ba8c9c4850f8946468b8892ea31f089c8c6c611087e18b28c5c75d0d720f943f351858fa6462a8bdc7d3230a20e44bb917b119e20c44c4918b9006201438e86790fcd45ee1d9872322f546264c4918792f6233a8c2c7d3119a26141d987291005460e05482aaa3030cbc1d8517f842218828bec4f70bd145ee1da86810fcd45e63e98921124620e4418897713121f9433c87fea2ef1f4c40189891062248c24a86bb22ee1cac2d751778fa61b6c13d88010d1e26241d2c97b12a50e8e1d2807d074545d63aa86b70fcd45ce19a83b6a2e3261c4c2516f8ed61fea8b6c835131d45ae2e0874f07a145a62e085330a6a00c28b3c41d08c54596249844b09b1) (ReplayFast.packedGroup 6 0x8c2116c041045908be020822e8883010c22043cb8fbe0f2a1e6c7df07990f3e3ef83ce87a31f7c1e8518b8fa2462a315c6110c5518b6308862c8ff71f643fd47f98fb21fe23fac7d90fe91fce3ec87f2a60f1af4983531b8d864c6a94bc7dd252d497e029925ea3f3010c8fc534f85420a74795534d813a1ab29a5c45f0c2a107c3a853498ea204b49a345318d4a0a5c14a87510a5f14bc2988030a68f1a9435180a324814d160168025095545b6896863121b124063698634900f1f4c36c84db100e45b44805343883a11729a0c7370e7e1f1299fc04f00a60c1299ec7630cd61f1299dc6b504220a9a953c78f0dc6184c33092a6a673185c352822d05a54cde24984f709b54b663b292d8a3270c9c4c24f9b9f360b7c86f46278ec6464c31353359fc2068482653338f1e1d94998c5970f914cbe846861b20d54c0e293854a8f9f1d9498147cd8f9a1ccc3e7532d9e8e3fac0d69088a63b05fc0f9530988fe121421145a78b4a169a942c1a1035a3c4292cc17502e61f2286dc7430e7642f63e287c703020e82859c7650a521d42850c6e30a0e1c5a819c7650b421f124c2c6e30a1a1c5a466c7d11199248e30686d70f0e248a4a2c75b050a24862028920924708d431a49218db61fb63e890328c6f00fc02186368fcf1d6c35885bf8fa21f9a1fac6132659006654687d100864c1c76f801926360fd453e8a0b139a1ac43ad8a2b0b7e291c13f83df0fda22fc54988cd245122fe3c5930e8fdb0cd498d89cd07be09fc021930714fa1d6c35887d107fe4a122dfc76700864c1c53e875b0d621b943e8807100de01cc03a8291066e248c1ea87ed12ee261c490840b07a606140cd8a6d243629943c785bf0c2647140e9830a8b7f1ab40c28751117e16fc53648bf8d5a1d44248851d0b690fd600c931b151a010c9838041068629f44e683e5042222fc1fa48cf861a1c4a45fc01905224c6c1a18edf119e22fc4678071068601cc76f801900864c1c53e931b139a08441d08a2b052201bc0208075217a42cc1bc90a1263a471439d86610f8d233e2058018913f256444f48bf8e864c7231bc59f0a8d135e01e80430a22134200cc0190e961cdc9844065834e376a00cca8d00864c1c01f8065003201040398edf09ae18dc3fe898514fa27d45238a0b0c161b6c1428405048628ac209932d0f060cd4540823521b6427430d8635128225144bd8959119e22fc914838307aa0e2c1b649858c6e1f44021930714fa27d450586b10eb61b6c4918a2b07aa1e0c2038984a3971b8c3894923807e01043b391a28c6f1f44021930700ca00640398243265a496453e89f51526291c5158a810c161ac414286d70f0e08d42ef85e10bb229945308a6d0896125c49191cb0c6d496603280730032090c99687d100864c1c01f804114fa27d45498a811416182c358875b0f161b8498786d70ece0cdc1ba83d507d60ef44e686ad04f6124492c44d7951a010c9838065003201cc121932d09ae4cbc3fe8071068601cc1d080650032090c01f8041082627d45238a2b1502101411a9330a65f4cbc53e5331a19e3f441a6909ca65f28ac4fa8a81046a1ac403280730032090c3ae8041265e273410890a0a65f101c3c186db0fa200f4020828b05ae0f544c2c7ed12ee261c4c2880689af0194039801904864cb45468043260e3b7c9978a930fa21e2c98783ff0bc229f44fa8a4714562a0453086b107b60a148c086d70f0e08d426b47e98fa21fa28c0c28523014cbe76f8a930f16103c987532d8cc21e34985532b85621ab2994d32504660c3417553278dc6142c38b53258cc24a8e36f8712a437147c2d850338fce486c95148ff92b223fa78bcf0b1e2e069c8194f0b834206b478552858762233694288cca647133c52e526d8fa249b43f345618ac21d421a0c3410ea14c863eb828508020ec298fc351127b24f44ac88b887eb0fd485c531d87fa0f2a98dc03d00820c7c14382d2a6331a8438b48a3930e228a98bc24f1ca94be697c8062a62b0bcc17c83d2a627018c97c80b0a6231b8c2858710a61f1b8440a530d8d420b4a985c6df0c854c2601f80430a994c1e30887630cd6189a982c95912794c0e2cf854a921307ac4848957110920fe4b2883f00c5221e48681e911b6221a980c50325a34b44031493b927625b44be424585ea0912973c1eb25ce163a97fd2e125be1f2248bc91710cf25cc43345a78b4e020a96fc17d25bd25764bd895d0e614bf697e8b8507b62dd297ec3df07ca302a97dc063107e25944578316a5cb07a4972886a90bb25d442e52f9909220f20f6c88303d94bde458892d10ad4bd6089814aa5e70c5c1cc92f1918e22ba977c51901054bb696e8d0a917b25b445e52eb8ebe257e4b6895f0e6122d61a8897b116924664b28918a5d321fc427c973109d4b9e48c92e592ca220a96ed2dd19214b8e95488d2909325d4424521386fa484a970c17f25bf042404152dd8806311a96dc10b01054b662d187c8a5af1644420c0631082246a968d2d1107d4b5623a816b0bce164428292d392324b464b28906a59f1f7c1fc52cd809e0c2a965c853111b25944464ae595ca2b9c04152c98302020a494c7810a3e16c4494893511aa263c1da8687100d4b1e16083f8a58b09fc1ef83b4a5870c7c960c6e5060d16de1da92b90b6d153e12b82128a8f151c39c854ea57f)) (q (ReplayFast.packedGroup 6 0xf42a03c2270c5150169228922a5571e5432147878f0e08d449192ab0705500e19b83cca4571b749155401852e0f3a8c7c76f231d4ffe1f3875d0fd119ee33d87e4a7fb210c4bb528da51a079a9fdc2af06d94fe641f8852a7ef1d549b353f58d560b529f9c33507654fc68e083b2a7df1b1c11553ed84ce09229f5c6490c514fa634187fea7cf149c2a453e5a43a16ca9f1c17d07514f862198544a7bf0cdc1b842c985921ab29eec2270d9218b29edc32f076d4f6637786aca7af15340bf84850b514f5614583caa7a70cdc3a853d188ee0984968d2d10a014f3e92a898f10054f363bb875527754f2e41887e4a7931ac43ad87e4a78f0a2c90453c5852a4f0e14b9276a783041c9dfc09523994ef610e82d0a7734ee42f653638cbe4d8a9ddd1790b5e19fc34287e510661ffa9dcc931125e20c48b893b78fca19e43ff53b5a2e216bc34287fea76749542d853b1893a1b1c21f93750bea131a9d7c57f0f394eb62948544a75720cc2df53a98dd619029d3c1fd04514e9620c845aa74714a49ba9363087e12342d4817b0a994bd69b384f725ea26029d0c5bf25420eca9cfc6e70f2211fc2468640a12b149c2a2509184ae4bea06ac29301aa0c1a7bed095212213547be539d84d2090a9cdc20104854e66090939786b605129cad24d0b5d4e4e1f385bea72310ac46d8062a71f24d44b346278cde189a21dc6c7087646829c6c2910615211692a8844a6db1b149b6538b906225a29c4c7570c961e7a9c3c8e712494e1613883a0a7070c1c184828f048d4e062ab891312494dfe0bc8144a6fb0a441e553638d8e4d8a9bdc12102894de6113836ea6ef48742df53758a524dce21f8544a6e305349b7c867105d4db63b491a0a6d710fc29385930ede15129b4c64b0c394d9e35b87e4a6cb1b1c3b79363887e46829b0d21d0fd14d7e27b8986a6bb1b14959535b8eaa4d6635b92df26af48743f25355a5420ed299cc8ff124d4c5636587f2a627158c2d452f5906a17a296fc51f25ab12542d752c591fe136a95fc26b04614a7e3b087c6a52b125c2d7527b892a16ca933c83d11620c62932c5830f39496e14283b88c5718448d0862b0e6a1dc413586ad055e08a2915c27b0d1d489e20c845ea4471f5492d521b806a4c4a90cc7dd257d16de3eb85b6a40f1f4c90c51f38faa488a8e8c6112671473e3e8926692531f5c49451bb807a481a8d9c03d239d19f633e91ba8c4f1844313518181ee4b528b9c785252945963ed922aa16701548f94f0b880646ca4c3c6d522c92406306890092f71f7485949758fbe4c524b9c1af1e1525b63eb918092d7012497a424580a609124b2c27125bd258e3e9921a92c31f5c962495b8faa4a7a2a7c0390a9d25663ed926492af1004913494f8fa649ea4a5c17923a10ed63eb83b48c3b182c30e4135806e04d2319c60d0c65085601c8214842f00e410b42138072084a215c03b085510b601d842c815f00d405740ab806a02aa056c035015902c601a80b0829b01240a6414b8092052a0a7c049029d05260248148827300dc09c40cb808e032a067c047019d033602380cc81a7011c06940d1808e034211cc04b047108ee025823a846f012c11b413b806e04ea217c03b085d086601c8218826f00dc09b493f8fae45ca227c04d089d11460268450889b013422648038fa6200a31ac60d0c6924e64bd89389087261c4214935930e24fa487c987121d004e4ab801291c7255c471489992ae2262447c957111d21364ab884c90ab255c42a48ed92ae23b2416c965105923864b2894a91bb2594470489792ca225a435c96510d5217e4b2885e9183237446048bb91ba22ea450c8dd114121f646e887c922b24d448a487b926a21ea347c9590d1d239e4b6896a916f25b445b48db91b6239a4a6c8db129d247e46d891e921b236c48648f191b623c2496c92d1299236649688d8916324b4458489b925a226a448c92d112120ae4ba882a91bf25d446f489392e6224a398c9630e6121164b087309087256c3984063908a018a41ec84300c520ee41e8062905f20ec0314013905e004a416c82d002520ae4158012a34f101436d87d3031a0a148d348d791ae23744c89238a4fb1f4c93e43b18fae0ec21dcc7d707710ece3eb83b2876f1f5c1db47e58fa21f923f5c7d10fd545d63e891748b671f542d945af8faa16ba2d8c7d50b6116d63ea85b48c3f182c30f46218c1618829a1c0552685464e3619192a613185498448bf8fb622fa987c7db261d4c2e309930aa1431b0485044d78d82135a961c287258548d60299234a42b098c90a521780a6485a05dc105017545be3ec916ea4c31844930520f80aa483a923c28b248d22a637788a8a6a71b6491f52098fbe48228f8c05523e147d602a91f4a403098c90051df807e477a8ecc26923b1479601f91e4a3d3041c8f451d582f247529a8c09323a5090e0298242848f014c123424b80a6092a22fc05508bd118e02a846288bb015422e445b80aa116a230c05508c1459e02a9166902b1f6c40a424980a60922115c04104550f4e3ef83d28b831f742e047f78fb21fda060c03d018102f601e80bc840b185c10244238c2a108a0a2c03f0289038e02780e28c8f184c323415780a2055a05fc03d017d030e01e80c28c53184431446458c261912321c6130c85190630986408453010411442318082) (q (ReplayFast.packedGroup 6 0x522491c550f865a210aa86c7410a561f14a85c487088154262259353131a23fc26c5507a52a541692a89810fd5540e13f83b0aa0310fc98354ff8c924d929e1c74f29c64f0c1e8518f8d9e463aa7ec49d094e1102a7dc74306dd53e621f86c70c5a0dac2a654f7833645aa9d8c76f276153d611386c905a124e629385a88ce324e44b4466f8d8e131c26791a1020e19c43378082a9e70b6416a821d051a00c2a78c3e10fd553be1f08afca9db45c43ff54eb8eba0f6c2df54e983364662a73c43f0a99501e3649406a9cb19d400c80828f731ee43d68750824f055c092c127024a1d42478c4990dde52d2007c00f000e1354066844d11e22162268c1130271132626886970991538e19e829507a1538617f94b4a9bf18c411c54dd90ce0522a6dc03501e620baa6cc0ef006a0124089883b10ba535a37fc6990d561332058c1ad01611bce37f86f30d59535e0d68136a9ab04540d08136a9a71af433b54d18ee218b2839c4810c7a1b04839845ca99f23c443854cd882a10aaa65c83d299322c418954c780fa16a23b3c48b0912020403f83a907421d9c3e254c580ee16a2a61c149001a08daa60c17d03e552fe2408460a97b1ccc3a08548a97705fca5994b980f607caa5bc6910d3e1332a5ac6cf2851219646d8864a96705fc2d454b180fe07caa57c103263952b6236883ea9571a5c35582d0a9531b343b687fa898712ec26186aca94f096401c804902be4a2aa52c5a90eca1e343a8453d8a6e14f43a854a389ca038aa50c12901260f0c0cf549f82521d42a4ec113026d526e3a8949983fa08b2a4bc3610289188e311822ca90f098c121547d822a069c09b5479812602f2a3ac087019a02b4a32c84910a1518e09a94650295505604380ce900345c48da8800a7f31f5c836868f11a62634400506d8e4a1cb4832d2391dab46241d84ecd812a041c05e4ec784d608b2759c4a128c5254e02189529d63307c5ce83d719213abe07084129ca3239c3cf4e4d8ef6160c2ab4e218ee649dc2a54e198eae1ddc3cf896f12ce4c148b8861d0cf248e2700c93b0c39362e39483b09aef0cd463742f183ba141c37186c11c021c544068d8b093213c470c87b70f5638841789475093213c402a85dd244e51f46bb84ca85e3126435682f12829388613883f505ea090c20981ff0fbe1ab270cc5070dc61b04700871504e220346c58499075201dca4387d90b9a20a2700c50709321b8c0ee84f100aa09d43df880d1b161b04a3b85cd10521f643b586ad099a1fec04a83bd1c1e380270ac0eb01d241da707c17906ca0eaa700c54924ee0a3c2094dfd811a03326f7c0f701da3dda6c5c4990d82141c30986111b16077437185070d821c54309947504e2184430b849909e251e403f847b0996520c6f78799075137be28384990dc613c4309947908f611942568eb09ba311d4765490b925a242a6dcc17906e9363e75e8e4f0c623b4a6c5c7bf04ea19dc24384c69aef134c0ed81d5039235dc6c78def1d8e3acc7288dd11c323b5402380ed011a033401d846f04aa05749fc4d77895a1d1c08282710a96480c2328d77057a0d9c1184d7782f21f7c3cc83a108260d0c16d8d8b230241b46dc8e011c1e37f46bb8e210092058401d861b03ee085c07688911079362e70a8e4d1b163abc766816b0096095407480d100764fe2758c4d303b6072475890651c26392c7568e331d9636240b5804b04aa00ec30d80e925a141968c08dff1c1a387c8328dfb1b6e35d4025803b0c36058407692d1907a24b432d4eb19b1a3b147588e4f1da6373c70b804701da00ec12a815d25a1523e03c948ea92b41e4a49d1030bce4402a48c12d0061523e03b83a8a91b01fc1d4522788f6489aa45c77f24d64e24a44c8e71315521e35682f1082647bc194548583ee084aa41c2bd045552061ee8b0aa8ff51fc1eb83d915dd51fe5c283e3164551f68d0843b244d49be3ad926ea8f70f9c5775477808600f4265541584e2015424c84130fbe51dca3c86ad247a0f1c1de83c906524d2c0379414a8f318542ee845ea8ef09c402a807500f601fc23d83290742132c8f7828b07d60cdc05b82bd24820dd408e83d0a8eb0bd49f6455d88861572a39c3e928e31ae43f5546f90664ffaa36c28b06625122a35c28b079d0cc639d83d084130cc41048354a8d311a493354678206030aa32c85d10d1518e37486aca8c303ec061545f8db648e24c3c4f72526261c47ec8fd11e5517612d928aa4c7103414892630e860f4aa2dc7550fd151661e683cf0e861a8440a5457909a2182a2ac29107a5514e24a84b6a89f4a2ca2754518eee200aa27c91b0b195136305922aa89714c41e554498d9a0fbc3fa54478f02200aa22c6b70fd5510e1968384a883263c4c08805100619e438e87e4a87f1b343fa543d8ee61d42903c6db240d50ee05484b688b31ba43ca84590c8150e6108875f0c3d50de34683b8a86b0f6c4b654338db62012a18c76d0fe950be3918681076d50b614382d4a8570a1c1835429850e1ab2a13c425099550963c5859f0f89508e24b86dd09bd50861e18750a83f46c42d9541d89421ab2a0dc8af118e0e6a9bcc77126f150663f288331005505e1f0818d27e1505629883d0a8271dc48d05411812200c2a07c6b90fc950360c68928a7271d749c953778d6e4ddaa05c75d22f345e49215409866e) (ReplayFast.packedGroup 6 0x376c012811b017a36dc8cc837d18c630cc0c68b189c33238c36683f12b4610bc6d88dc91c1a387cada9581182d38363cc86110c26185cacf957103e601fc03e8177045a19dcad08c169b9310bcad186110c2637246794db1885e184c67988e30d9a0fc4abe95a30f3236c470f842f0c2237263258cf09b63184430982750cee01fc1d54b5b8c22185cac24b598c22184c5ad864b16b129de740879b1da1238e471842f2b4618443098cf119e6192c76c48e3ab461e64308861311c629dcacc867696d339ec73c84b11ab529de1398275049a238cad1842f07e21cdc366829b0fe61c245398a77182e2da467dc391187d2da673e8e7b1cb205ac23a95ca91c70fc4ada95a30f32184c3088649085e0fbc35186a50e6e1b34246867700f201f413982d30fe61c2440c88e30a7e0514593c4c7004a02f2471c74b0c221cdc2a6842519e2305c6448cf9187e0e442018e18885f1cdc3669469085e1c243f9442fab8610bc70d44478c363832217c7370d9a1fcca348ed70912568c3cc83f1085e010c8fc84c1088e16a403e870f23a1111e1f88ed72b8651a4217848923f21304ac684ad0a7e010c39b86cd0fe6568c1f783d50c2618543ec870f1032141c22e856723a21a94169826d0c220ddc126806b0e7e1d2c3a687372b9a111c09693492482036c67d8dd71caa3a141be8b10888f1844309829b030a07540e9958b11c656f46d88d6d1cda3b046ca816301e251d4223921a91c72da459391a9161110be39b86cd0fe651a476b84892b860fc4ad695a30f320fbc351874b0536153401f817b028a47942d4801f004a044408d855101060934387899f2b2e12b426782c711c65744457886b11ba574c6dd8dcb1b92375c30d8467085d574e0ae814aaba303d440c850706260b6cae7c0e31b7f104c0ef48e39cda39847148dbf08e6186c0ae814b085e238c436559789121e642d495ad0bba146a67dc74b0d4617043098cfb0c963234acb8b3499f718443098ce719f62ccc6458cff17ba1de48d355cd809a01246e555cb81ea499a76bd4691dae120cae4c74b0e6e151276bd5a30f3251a4ae483f10e96184430b87372b9608b4ae6870f2b5e3b5c707854aab9b1d2c35287370d9a0b4c2a284c123f1572ead1879928d257241f8869b0d461d2c39b86cd00fa0c9438988190a9215140a291e523f2046c2e085072b82178aae4c6cd07e256b43a586a50c22184c39b87092b6a19dc13995af2aae01f4169854b2b8f02f4ae2c0250289570e36683f128d256b4adf55c18e7e1d2c30986150afa138c22e546987e21b34a34959f2ae256fe98e81f302ee56e63a587370a913b5e7708ed70f363a1aa34d5a30f321b34adc94690d36184430987110e2e0c942468676a8d356e4ad1879907e21a6c30886130d9a0a6c70d94691db21c54160958d166a56f63258b32ab77184c30b8246a8d31844309870b2b6a123433b807d049a09d413485a91d0215440b494691cca392c07a83190ace22bc6e6886b06fa053aa34c0f71c6e39a4729899f0072012ca348ebeab73386cadbcec90bce3b42adac6110c2e09bc11655b38a3e16c2ad8c3270e2d56beaab91f8ab5b01bc03c8107021a4742496c92d1079267e30986150ac6117a4cec99d133e020aad5ced71d9e179c71155a989061102ad3c1d32585568e1f787370d9a1fcc41088192b462cdaad2c37d1b6d568e1ea8c450d461d2c3098d011a12323c201926b1312461c9f98185031a17046755575807e55d2ad0ce391b620d34742559f80de01c40f948db80c6236c217559da30e0ecaacdc4c10a8956663a587372b29565e351874b0c261704674818d1be156562438544ab2735a40d68dacab231a9416991d100f201f413781f31c3d563e715861b1cf1563670d8d69035a068c6d6954d1be155f6abe817d00de07caaafc83f2abd562e34d86a50c220b4c1bb8302ab13041c28d558783320654920558584da08b2ac1c75f0c360d42ac0ce051bf60d346cd557f863e104aabed571298155ee18f8712866704c41998352aaf31cdc3f9557784ea0e82abac11d2ae7024c920557180f2042408191d0aadf01e40f9556d92564ab41d9556b892e16caab4c7690ff5501e3b89406aacf21042c555658d221a6418355638d924682ab0c11b028915ee471891a8ae715cc2bd8750aabf220c0f5555d84ce091aaadc11b02de055aaacc1f90451555e3b59314aaab04148e64e4d8a3e3932aa9c33d052a0f2aaa8c647273a1902aa7c62d04de4682aa6c17b23c9552e082810d099555263d587b70ea1551e36095458a2a040c26647078e0e1bec356554382124c72aa0c51f0b6953b6a768966aa2b0fd4992953d04ca5452a9fc761289154f636f86610e2154ee0ea83d0aa73184c3ca943caa6f1afca18c3ed286150f6293943caa6b1e0428f93baaa6749544c79352a6ef4ddc96f5531a7561ffa38dc51f24391c6638d86910e3154be36085110e2145ce3069172a2d31d3c2dd916907a548763f2921d252954b63bd85830fca4e2c3ce552b8056090aa94d38b0f41549e49a8976aa4b16ec8b541ed907e07b2a91c49309b1548604983cea3d7184c8f5551f884a1872a8ed171253146363b7918caa3720643fa551984d60ca2456c84911594e3e3ce938f0c65545e19d812106e954560868328aa2748e434383b0aa23197436f8710a913)))) (q (q (ReplayFast.packedGroup 6 0x1342a40c25529bd51ee1eb9480a84b0f94a3d53898ef24e2240ec81d2849150e1378542ad2709bcb49566f87da59ba311c26f0c45597624f965c9c430504710435984da0d62affc4872bfd18f6134863ca2e71b548b955118d7a5442a36c3ef28d950560739414a90709aca414e1581da38526f7c0f91bdd4d8e3b19362a6eb1dbc9ba49018efe24024b5c15b12d50916132824492b31b844ac49578fae255a4a5c03f129536c607583171b6222aa98ac823262958ee412963aabef0244afb409b81fe026a8fbc0fb23ed4f763b893dcad731b2c8b753a588f64e9290ac1f92429483e23d920ea403010490056b78dde038418556b58806235c91456b384fe100c1d856b18f225542b3fc33b2cfd50b618f942cad5f4ab44c187e88cdb46d41d8443b8cda10eab56c18d0b655aae410953ead534ae41db56a78b665a968d89238ad4719e43409064a59309c496456a1888200a405f569f84d608a2b4ec47501f220bab4dc107018558de23e84e308c1150e24396368a7714ec2a18750829b155408b814cad3301240b0883ea82708a4a09822aad2f1d8c314534d81fe038c04d934cad2b1bbc27856938c4a08b2b48c26102da20fab47c6c30e29001601d88dd107e0014215568d820a598ab45c10b03e55a2634886a105a15a1e085931cad0b040407151bd84e646f2b41c0a1013e1ab2b21c1072c855a0605a8030a4c34984123567f867200c2a43c1f9290d59f627481010a3559ee37184990d821ab2259c6b7092a12ca96dc17125b515ee2bd842aacf31e4c98753d38fbe4f4ab3bc6ed08222052b3ac49309654c563b09314a7fb4e4c19693fcace711f422e56718a8e15143b991e4ac771afc95954c59bfa045cb1d430980f65312180c3090d420c02ab4c6c52ad159be904966d8eda59ae34c87faacb7596c2634b2587be2c92b34d2410eca10643a8833d0061599e4bf93050c4159961ec83b2acc7024c8e656618d8209cc3868953098d597e3aa9530acbb02dc14680a29e170a14785565b8d9e473426456598dbe1902b2bc1bd0b8159568b89352a93b056ca4e56538ade4e92b28d5390289309e945891b0b1d24b63cd834d184d0e5e1cb96230291195e4968656ac9f116cb03845ea93f04aca4f564d810e59328c6c6c7231955be03e956eac9b039c056564b856e1ab2b24c4c30179591e23f8082ac8b0234afe5643898202f2b20c37b162158fe23f817f0ac6117c2fc94a485b31e641d142cf859e1a6416c4e21804a007c00b802b1c4158f60a694cf08a158ee8cf8148ac731d942a456378c4a19dab1ac63b048d15ee2bd858a8c7b18f4123563383020ea2b18c48108bd558e114956304592c6658c81e6ac5f040c8e6562d8982146ab15c08901594b960ae92e5029558a613a8082ac4f14a42e0562582be09840a483992c47232c4375621810e587e07380ccac3b19ac35e8712ac3706048f348bf903622fab0cc47f08b5585e04880fb0179585608d8156a95b0134a565613802e007c0415611802a0074041560f88361102b06c1450eca0482b05c78f0f1a117a9c8c04d082a4e421acc3590459582613a8676ac0f1ba432154d582c65352b02c12b0a52067ab01c36523bd580604a80970d5924762c8891d073557fe3128440aab3098caac55fd89aa0332aeac0372ba957ee20a8631089d56c636195b0abf31dac3fb55f781f64732afac03d0206020a475c467082a113421588df11d552a61f894a8a6231af498855f38aaa052aaf8c1070976025c05f55ef822a0d3409a4eb7853e02ba156c2531d6d0a961528681055957b641e88cb072957ae44d823aa8bb00e40b0804908f25172af4c25906f60e5210bc24f03ee085aaf3c27504da18a2af2c5270b2e1d942a555e381ea557aaf0c51b05e71b04267409b81360bcc071436986d21edc1d551bd821a46f2778c08d019525ce4b98ef1034a3bda6aecd5d036206946a855df85a20b5c08280bcabbb15546eb40b181de02c2ab9c17b0f95484eab895729b8b3a946af8e751c863714130803501de05a490955db9912100c61f4d9f9b4238ac738834f1b3d57660748d88ab17056c08981489d6f0de41ca4ead9d5a3adc2378ecaa62f562c98b8e38abaf00341095485869e5212aead28b10c204daae8c6cd22dd35766f181a31ab9570e020803d05ad56f6945879b11920e6a763c6110c2e3b1aad6c07f2971568e07c80eb1b115666084959782ee07caacac1c706153686aca8da106923672acac34b069a38b2ac8c10303e55236309861104ea523433b442f8d9a10bc39b87fa9b730e8c6dc83a8ab17096c12a8e269d5b11dc2398eacab0b56140d781a51b3156166d081a11bc52d7607780f71ac92d665ac8b5cab031d2c39b854aaafb078cae55571803a019c05e556186ce2d6aa34c271075147e602580471af547de04880e2a3a347dc1234e55a3a239b41288e54a3a3097c12a8e3c933f11fc4cf4ed780fe02041d54dab82ba058c6e78dc91b553a160a589170b1539e641287f29c33039c9454e0d923616426e4c16f2ac136c642780ca9633537443f48e387222c42217c42f104a1b34959442f87e21d2c30886130e6e1b34ad18799085e238c6d88dc91c1a387c58c8677091a565258cc8e31b921b341f895a3085e36c47068e1f1c0a0fbc035807300f201f413482731bfe564470c9575028a) (q (ReplayFast.packedGroup 6 0xafe15782bf0d59602e25480bcaa07144438c46418dbe1912229c6630f2a1b7c2298640961b100cbf5950316196026457830e9e171b6c78554438722510ac03c28b065160164068828b0070f845985801ad464eaabffc9770d0e46d491454298dde50a2bfec6df0f2a197432057fb8fbe0f443a6967aaff31b0c38957f789165622be3c6df2f8d51de3608043007a5dd4a3b46d78c1a1b5c91757f5a28a40b41c090eaafe7014402781deafe3010c01e84ceafdf101ca2f57edaf021ffabf5c3dd2d615f6620183350b820614bec8802afd309fcb5957e780f25f9606b9382afc74d9cbf0c83326a55f7eb0b82d2af8f1af4be357dd8916146abedc28729e95c4e3eb827f09265c4abecd18907715f5e1348248afab258c8d8923eafa75a0c0cf493d842250e449e8354afa30cbc3bb9065880a1b6c1429064af9f1b6c3ff57cd8db65b7abe5c95f124a16babe4c6ab060d5f1e32e8712af8b1b742498950ae93125cba457c389f2499abe0c6a105a95efe27984daaf7b1b6cb2f57bb8d7a4682bdcc6c305a510d621a8422af6f45c48da9512af6b1b643ff57b38c962402bd8d187076d5ebe36182d492430f7c13f86b912415eb634383b6af5726049ff5355a6aa1fa2bd4c285076d5abe1ed96aeadd70c7cb7557a78d56129c25495c300615e96bd08f3caf471da431457a181825b6c04b85c0af3f5a6cb7c8716af3b1e4c3a8579badb63d5abccc6bf10321fca9fcc27f27f15e5e020803f06e94fe636c849327f15e564c09366af271afc3fd579181c20c02bc7c10329815ba614386c3063e5ba2bc6c19b2dc15e2e1df836520c606847fc57898dc6141c38a506d8fa641b2299d2970a661702bb0c5072ec25ddabc0c6db2f015e1e3ee86e523b95e168d89294af072344bc1506da0da1cc44af92ad2f07262ca89506d8d1641b2bc0c6d917d15abeb57896caeff1b9494156c38dca5b0abbec26506515dee1978c08aef3426c7fc81ad1ead16de0c685b6aebb5d741e95745878a1ab229ac65d0e2914ce29985352e8a1ab2a3bc075008600f403795e128ed5dde36085072e455dd6283849909955dce38784caa7d7081c3b493eaaee320340ef576fa6de052abb6d48f03e55cd6b419734aed706cc7825551a91e530222bc4572aa15da6206937caa1f1df4a8746e78dce1902a14c6cd085e50a2b9ed73d02955d9e02180410c595d960338030aec71b0424e84cca33b1dc435e8715233a18a2bb0d5f709e15d7eb0080c0aebb0a2c1fe575bacfe1d42396c68b0e5a0ec2bacc3d3079e0cdc1fe575788ee20fabaac1a71e395d4e148840b079d5d4619b96e0ae9f1e34320574d8e761d0c3e5574b89261a3aba4c6dd0d1d5d1e02980550c8d226635582d2846f08dc44c886cae3b081cb8e52e9a5d207a21a0c02d005e0d02ba2c293051e00c2ba1c4a9094e59fc018821d06dd10ee3b8843aae831ad430e573fa492131ab9ec01310d95cee36f968eae731bbc25186acae6f024c0cf5735a93e067ab99c8d910dd5cc60d0904aadd70a1cb7596e9242a0b42b97c649280d5b3e19c96ceae5b1b9c3c88642ae570bd410256cf85125b3ab94c6970d560b5ab93c28f04820812b92c041007a0b3ab91c49909995c8688b84b11e79476e36091daae3f1e54985571d8ee218a2b8dc0a90d760aa2b8cc07d00ee0ca2b8bcfd52086069c79a57159fce3d0c0d69084ae271aec347571184e20ca2b87c1b321095c3620d84aaae170cb41a9570985160cdc1f583d0a78f0fac9e35707892e16d2b82c291079d5c0e7eb9045034e3cda262c4bd098a1ab2a2ac40d28a95c06825907f03463cf2b7fc4950b695bf6b0080bcad3b213cb4e56fbabbe024c16b56f9820a030ab35d66b07a15bde3c68642adeb102cb6b502fa05e06ac78956f38c92081c31456f1a0f23f5c0d090448caf11dc32b56ef9fbe412c0d38f3c88af015422b8030addb041cb3156eb85aa585c18056e985aa585ca1556e78e9e0f0c2e056e587520dcaaa7c62d2a9e08a2b71c31f11515b86148840b07a55b7e91f93958a3e4e544c456dda4aa16cab6dc09301815b663618716a9f71ccca7d53bd85124ef2b6bc29124115b56358875b0c3d5b4e24e923ca7cb12549f293c8ada336e41b756cf843a0812b66c6c32d970a2c16856c98d66182c108827b07c6254444e9182ad8f192c49156c58dca0a1c18f86c306060ddc168466d92ee1a1c3365329a6520fd2b61c2870d861ab2b60c48108b55afe01382892bbd5af605483e31e49548606080952a414a6e366828b25354eae9d59238a5df145c97756bba9d64a84a1a5503865e0f5ca8156b587221df43cf491d82da2472a72c67329c919be3b1866ea94b184ca524eb38c263acaa25c7df2895488e24a92228af711c42bd565388f6594ab1fc99f2c7d4e462339390872f057c1cb550d8a6e5432298c7df0a614d2e02a934aa3e712548f956b38f065ad2b48c4792d214b9608b92e4abd30574af4565f8eee597a007c0ed001d53660ae94d8aa131b64a8454f98ee253e2836c68320d94e8e3b793a2ad630cd4b5956458dce5ac20a6c16102994b6e02892daabdf0594af755fd81da591275bc0f11d6d57ee07695fcabe711ccafd54df82c257caa42c24f29090da60bc83689b5705ac6d55213807a484aa6bc16329ad51d60739474a99b11aca6644d182c2) (ReplayFast.packedGroup 6 0x606a33ec401042a1d5419a877d2efe308499096bb11a21ac433e86b711ce33fc28e93af198d610636187132d1e20a430085110a2e1524c1fc5470a561102c1ec1132ba9257691b95590c851cc63ac873112ba22ec4b483512de61e7abbfc3db18415ce63ef977ea3bb1f748ee570f835a5c3a9d8c7dd2e71476e3ee91da801f11a400753a3a7624e8a29ac6bd0a6960463c09810a8ef135ca3b57758d825dd2a1cc6b528714a6e1f7929a903b1814aa143598eca20720fec1fd06b14ff63ae93fcacd30154b3445ef8c9617bc9c4531f8d6a50e4108931eb0771b0438958398cba4d9245ac8b512d14fae45b88e706a24fac3d1582d87223082c14c4890a351b9e3c886e6b037144438b468b924a24ac4af92ad0d160edab30c6c10e22598438b57d9a6422ecabd3c1ff04955d9e1ed8b0aad7f176467656b5a49a256a2adc04d0092156ab58c6c52ecd5a9e0398041007e01c41d4836c91eb23d42f455d180ee146aa93c4f72ce9518e95683b6a7e74f24a9396c6a6f30e445d95321866a4c8293dc6bd0d592c36089946291231a5c8b7476d917a5e0a2f7c6710bdd085610a92b48b5b24ec3f24385863e5a3a11cc305082508562d683851312461c11c82150eae55a45cb97eb166508561c282150eda08e4bc942158b5a26248c3889115de08545ba4891a8f65ac210ac98b11ce22f4201877d066a0e4410a47a58c9213ccb4745ad847257441c2457b831a49ea1c2c385112215ec1f08aef070a22441ed83e10eaa262c473823908061df419a87d716161e94599860b0d62257c28e8b0d165e60a42d68b2915fa0c7c9f94b0d91220f843eb83350efa262c201823911ce0f6c58587a51666263498286c30eaa182c4af851d0d621f74bec8afd050e0c7c16882d527e6081cc1686492da91e963aa918f30522ca22f8c28904850e164c48403066a4de4670838519da4fe428f9436870b0e143b98989230e2ce4bf58b9d151e2a344c588e704721df43cc85290be21d5c67e940727ba1b24586843d0c920e2ca4795e70f4a480cc0d45f18b8e14a49bc8ce11312461c59c97eb173a2a3c5468385131e20d44c588e70472100c3fe877d0f320eb467b88290b061e843ce838b0c922c3467e864b1a061b0c36f87130e220c7c279841317c617c489481a51e154de659c85d319da0cd43be84032d4d2c3611393dd0d92463c21b93792d7e0cecb3f97a7051a5bec2e043859312461c586898b11ce22f4201877d066a307c59c83910eb20856b5a83850706095410a583788321102a1bd187249a50dac1ac391183d56560e49594aaf71b0c372957ab0671b8c278583181c2077a456c8ad061d4fce14386e5267e1b3c168822305aa02e4b92877320da15fc3ce86492d1e13049f9582f8fba184c37591dcb05b585c3728715060a041c8e480bd0c265802a91c4f72a4514d636f8534aa3f1c5426386492a3d4fce2a6850f27e54ebe3b79365087e19249d78544a83b1b8ca0e4e8582c23a12c15c7970ea141b63b985450a9210e49f942159316239c3d088b707b241941a8906d06a608542a9886f12d559960c69664afdf15242a6859d088116b619a87d72fde3c2c4c685ad131550dea1b85b4ae971adcba54949911625222d6c95f0b5a609ac14c6b728315f66142982709225f622bdc3df1121105e1c984170a3e15eac13c7d70db60a1434758258eb25ad2b53c18d23565a9ac11c5c12cae0754c10d08903623d1aa14c7d92851607e242854caf0b5e14c0856a787721a1c34696a6a7e7050c04145ef8eae1acc30f42398bde0f54201889104724ad44c4918727e64fe6c0f8b388bdf175c1ea8403066a1df49fc88912d4608e4c1086d9247226344c4898f11f2461c41a93f3030a466459c8cc509ee17bac10c3d5112208e4669421583ee08522f7c5ef235d4fe611c83d5112233dc2e693f907aa224411c8b38a7f30f5411c88910806171c9fc8989230e4fccc0fc18d19d94fe6201877d27f1607614386e5063e0c0ac0ad2ad1322235492a851f2472567634285b4a7f3604466948918efa1d54bff423991221d5c39083d50efa1afcc0e82392b3a0fc43ec840315de2e5c30893f90d0e1a14c1085b717254fe619a906516e2100cb599239131209e48c3973927e606345c94239847260741ea959d07e21df419a84032d462e3c57786d9247226248c393f3030a06345c98529232e174cc0a93f8ab3b08e4c0e88910eb21df4c0f959c847358ecc0e82392c7622443ac8c16b04314a425197d891230f5420183350efa5e0c47388b720da14743b5889107220d4c3d0812f303715fc2a4489187aa100c3be8335303a2244ace83f115de2e4c0c6981aab3b0f542018335182a4ad45858989031a5672448c3d52c766074448877d303e0fc4c0a85d317216056201877d0b064ad44c4918727e648a40c286872332175cc0a581f8d7e0f5419a84032d4641943ec8bb316ea10bc14396c32e725e1c58584911822303c36c84f7247226344c4898f11f2461c41a84b527e617be0d185ee9123607460b823987e22e5210ac89b112208e49c48214b03b0f54c0bd8172d61606e8d583b2b0330634b7f5817a55a264495a581588065acc91c827f131e2e3c5c6883522f94fe65c88cc927f232e2c09c6872471604636c9238afff0cd420196a30b7e5ffcc00580f850e0c12c06d6170609))) (q (ReplayFast.packedGroup 6 0x1ae436085110fbe2a5ca9787170c9219f419188bb0d4646ec2df897f260a1324212843f0b9122ee36085110e2e0c8ca9782732e72184c308867700fe598233ec2730c922e7c1f486b90d821f445f283290b7e25fc98292a9087a248c3558d052a96197421285c9ae8233fa21ec6490d824aa44918d050c2647ac32e86ad19aa33fc248944c882f029c06b818919250e1eb6a893b2791083e05380d71926083c0c48b9e841f035c64980a7041e331c3cc87e110521d543be940f12fe4aa41c384170dca1b7c5f28d0512465b1c324936519fd105e67c8755281e260441a897724fe25f4473897f0d721b043cc87e110521f4421e8ce3082e335221ec5830bd2492c3ce4417866e1f7ca9c8d050c1a174c67784970b6648ac0c296e117c90e1e4be88e712fe4aa43608cf901ae324c19b87df0efa1e6485085070dc61264388864904e61e742bf858319c654e4682892317ca5ce419186112b5652c433b420f99f24fdc4bf897711f249fc0c48b9f252633542eb8cef25be10f20c4d3c703aa5c22053c7e10f320e8cc1680a710524482053c0d719261f840c483fd18420f9c196982d0f320e8c3aa877d041e331c35b85bf12fe25f447c88b706a60d44099841719de125433e8ce3070e029c25a84f90b92335233ec75526ed0e1e3be982d01ae324c3aa8799074630840c487e107fa083c66383e70d6e16fc4bf88f912fa239c19688b706a60d44099841719de19f419988bd0bca2a5454888bb2ace093c742838691771df4c1687550f320e8c61081890fc20ff41078cc707ce1adca9485be8cfb1d5433e87a308ee11cc259467d88e211d4259441785161b0c54a8a910b8a335420b82c11e7a069c0cd904a882f124c103829b21de0b4c12b80a5096e12d423797c2841f1444c2485e507ce0cb43e88a95152239fc88b841706a60d440998207231a33fc358820f27fa147c6718593223611d4ab380f301f23cf416090ee882f1f4445988b7108625f428f939319c61ac49b58cfe831330841f3982d0f320e8c88540d7842a2cec0c48d0b0eaa035c67c88f5173e0f8419a83ad0efa1e6420b83a3305a30841fb867d1ce239cc5f296c3063e52ac1038351116e22ec4be89710fce45d43cf981b19fd105e10a8b3b0312342c3aa80d719f223d45cf86c307c20cd43cc919b12fe25dc98291b526422f94143831f082e612c1d983ff2586585c169822719fe0c7c14386e50ee61b0c96196eb2c2e0b4c103836b2daa1924c204417842a2cec0c48d0b0eaa035c67c88f5173e0f848cd8977236a4c845f2831f0dca25f4473897f260a1b0c19a87d70efa12b48c7851119fe1c5430586b12a3e19244af849d0f3e1e7430e841719dd466e3f39175127f33fc8c78cc691eb0f8435c85bf12ee46d4c2640d7842a2cec0c48d0b07c20eb43cc85e51052035c361862187f244d221ec5dd19c5035e10a8b3b0312342c1f087550fd225dc8da932117ca260441a927f12fe4aa447c87990bca20a419a877d0dca10f4c168621127e0ecc343827f07fe0de45cf92c3063e038406b87130e2e3354324848b23ba18d428d8cef305e3412310c773030a063467785292332175c6638cd50d6e4a4c27b91af2a4e2e7c05281a3084a0a1c18f85f305aa0b4c2bf836b0a9510f610a8b3b0312342c1f087550fd225dc8da932117ca1b944be88e712fe227c3cc85e510520eb43be879f0c921c44389830d063e04345cf83f90d7209fc886893f055253040d190868313085459d8189173e58ec67c83350efa10f446988d111aa4c1447c889f24aa1884663929319aa15ec2eb8cee8c43239c1d6876b2f260fcc5cf827f16760f7467c87d9152e2a4c3eb86cb2aae53e467f860b0eae1ad44af851d233633548ee8cef2332127447a838b0c424e24b4696630a2a131ca8f84250dbe4db430e53898eae133426786f7084a1ab430e861326db192c6824621973e1ad43ab8a9715261a84352809f26da1c2428a850f2cc6578421284330c3a1884b3f864b040e594c68283730c8a05040ff8030a6db1334b46951e91eb1d5c3d088f50b06338a8eec18d2ad5466e35a84990a0e5ddc371951f014a466a47ac7570ed61f643d093890afe34142a4835f2a7110f610a8189173e09fc59d83dd2c7633e449f8185031a33bc8cc85d70ba6331c66a8ce3252613dc2c188f48313062446888e7116e614410a963b19f21dac19a877d295260b4610875906a61e84097857f0b0615242938ce283130854c28932117ca0a1c59d86cd085e58ec67c876b0fb22a5c54983350f325e4ca5487f3074660b461096c323ba331cad38cef2762129c66a84f7222e1c2488f8189246e4db4163821f087a46dc28d810b2e0106265f287d9085e5b0c59d86cd0f3252a41d18c212b4e33bc2538a97152633fc329864b1a0a06241d9904b07fe46dc120981c83130c7c87794a9050e1b340c48db1308e3e3c1bb97deab4f5b0c37283ad0b560634b32904b07fe5a0c961819f01c24d128eec6e523ba33bc0c6966520960ffcad358518d9a0f548b7584f892a124c67785c519a9613613f83dd127e612e0c698498b8e33bab9fc425025e1532a7cc6bf2d72555c9b2918d087e53e438482210a5a5cfac21c6e5050e0c7cc215847863e1b94182984583ba6072c06c6e5050e0c7cc0682d4b0875f7c182581b8c924d94663577f8d82) (q (ReplayFast.packedGroup 6 0x3fc17b977c814f029c62453b188861b9a9c7c215186d4e26641821518714d5e2029356a6db609c4c6536b8c964e3a9b4d27318794d5e2038c30a63f0aac07882a69213242428252afa4fe4ed28d8d1b12f69492e2eb8bd4a48f1ad49154bc98db21b6c5e45243831a490a5a8c78116a12f3e1ef97fe97832f042018bce9b17201440186871b1547ce1429748a3d719dc38c51b98d865a2438b51a18f0631128cec7832ffd466e37291daa2eb066cb8447018e021ab283bc5ed0bd205a407b95ec9cff1b04b9c4e73ad4a258a45dc497117539463b189718dc21e2c313494188fe117a49dc78f0f9524de35b87270e3a4d5c96a4935a476510440192550e4e4b52313c6bd0cd6587499e86270e224abc3e348f585423d5a472c48b2c5122ee36c96de91731aec05491f2916b1ddc3ff48b389e60c3438b48a3804e00ac0cf48978e2a1c6435f882885df09940ff82ef048521ee4358897298521de04380ca8ee30b04b46473185765562368c7610fe519f62428043009e03fc96446358d821c5438985111051105e24e9476874b126428384c6814f2cec0538d0b01ae324c3cc83a519de14a420b83a3305a0a041f78b9f0bde53a466346338c224e8c2af93748bdf12b405497a4882f2a5c54983ed29ed0e960538d0b01ae324c1d28cff0d8a105c61085c987da45ba2e1c0c12db60a5c1e84417874a33fc0538d0b0efa0cb41c88759082e5ae49b2918d07aa192410388b50f3d105e3cc834307460e4419680a71a160e9467f86c50faa1dac59d80d719261df4663841719f255a473f83d507de1cc45cf851d0a3e02a46718f3d0b26030406185490a170094281c077028913e60548f3e882f029c685876b01ae324c20b8b9f07de5e4a25ac2351a09105e663875907220cb459d80d719260f8c0548417040e0d4445c88f9113e4a4c8c182a519aa09ec18688a917c9105e66386bb167602a43ac8391014e342c1d28cff0d8a1dac3be92370c5a192421294531ca223da1d2c7d51676029c68580d719261df43cc860b0c321d5c1d283a3305a308419684b5173e0f8c108841706a2192432588b31a0a543c28f8ce32e3e480485844b58eae1864305876b0fbe51241f7842f2d72331c25a820706ee17bc68284f519c6149cb8f87950cca526a27ac7d525be147c42244b5851610bc1f786bf0fbe491caef82d708931be4b00441787c64c7a1d2c0a71a16035c649839387da0a063b59792841f147c8f94013802621dc0c8420d8d825b843a692bb2e71029e0538b3a836b141c3719288833b0a449ec40a78eaa1f4406b8c930fbe029c19b820f074a331c35b81b51a0a06745cf83e90b7e25fc47c889f041a33fc305953919c6613c1408cd526ee48ac677978d17c90a061f485c526ee33ba106c0a90d7a1dc432e91a10c52109410391b8833b1b7c3098cc7066e1f7c54b8a9307d65c24361828b23de0614b7d821d033a33bca9c8ce30a3e5bfc92a9794836b0e9405380d7192618bc0da8b9f07d65c24361828b2df6081c11391c919fe603432596d517ca24dc49a96c6836b0e9466386b7041e179406b8c93014e0cdc3aa8a9715262a54548877d07d202a42df897f12fa260498288f9113e4aa4473887b082e335428586e30b922f941408cff0c965b541069741085217146778495096a0e4c98080f7089206d21c9c77d07261e8c0b5816703710a0614880a90fbe184435e87712e72124425b84b5084a11bca6891a1040e088432482a52306507407c8687050209f408885030c66241c20a882c882f1d541d28cc70d6e0fa42df897f255223e4054820f014e124c25b842509ea33fc35e841689eb192c8b98ce30ee6170a20bc3a5198e1d5435b83e90b7e25fc47c80a9092612d427c84f5096e10943e8860d24564aa444f820f014e1df43b9841719fe192c8b98ce30b87164c84a4449830a5b8220bc4250daa1864a6891a1040e192415286330c6a1124128842d062e22c447243a5841e14442e194b7041e14442e18417173e1ae43aa83e901ae324c05385bf12ee49fc4bf9305074a2f9433e8d050992109421f936919fd19f614886c1066e1f7c30991eb23b63354677953919c610f628f9294874b083c28886c10b86105c5cf86b90eaa0fa43cc80d71926029c1d285bf12fe4aa444f87d10fbe09ec2e48d050c2610f438586ff23d6476c66a8cef2e92182c8ce8cfe887b4c1436085350e2a33fc324843d0c3a1aaca1345c3882e2e7c35c875507d21e6406b8c93014e083c1d285bf12fa239c4bf92a9113e4c143608511095a17943e887df152a2a443be80a50b8619f468286132c024734aaa80e5020614d438a8cff0c925b5430e820d0f3a1e7c23883932516018c41f8885121a22bc28286d1087a1aaca8f46d1862e07ac83b467d814e1b0420b8b9f0d720fa43cc80d719261d5410783a50b7e25fc44f92a9014a170cafb8511066e1f7c3be85c917ca0a4433e968d2dc119f631786c10e2a0c14324823304d2091c31a86170daa59ec66a45c984f65b1c4918cff0c9246722e1c6e50dbe1bc45f28d0504f65b1c155971d19fd0e965cf83e90d7214443e887e10b921a84368869b0dc61b9436f8cd517ca341413d860d046a52dc33e87190c92248c4a083a5092e33bc3b985c30a521e5c9e9467d814a09ec186968d05525d6444e83ff11460baa2e4cb9f07d2) (ReplayFast.packedGroup 6 0x626ca344217ab361a943a686110d26029c41098a102f2558410b83a104e2477c16883d124b23a3497f8e2c842f6284ab080a710421e64acd84810c26185c1a1839d048e4c5c4f48e8d1c5a3904239861b042e252432d58a1b1225602c4ec827014d6246240869b0d26627cc48989d09121c42c4fc1810d361a4c2cf94690e26180438a589d8302566c240869b0d26184c30b86150e6e624438887130fea09c40869469048e584cb0880190062591c57498979cae18c476158918d261cdc3e0988b8ff620a2acdc4810d361a4c39b8ee12b921f040c094690e2a1804414944d0ff5290e94e96e0940b290c5748235140952362178b9ea89b1d2c39b854d0a8a0d9475cc7c1074538ee7708eb90c3638ea993c4471c3d4bfe30d8cfea53b064c0cb9240a4b34bf468540a7814e3422737cc93289a342a4f4c6a50d26342cc488b3b05ae0fa45cf4481a91a1efc3e184810e1a27a439f869b0d461d2c3098051009e015457484f10afa2aec94e8ac893d31204a4686730f7e09d439f873713d22a4c97f49e9890252343df870d13d21f0c30447cf8d4a1d34a9d8412896b12d46244481a91a19cc4f487bf0f86184c30b8275048e1a6c3a586110d26185438b977f264e146422084811cde496490187cea4b3184c0288a4315d22814ae082351592393c6de85551c9139bea4687bf13d21a6c13a86930e2e1a9499f8e6f15264bba737c615291a19cc3df89e90d361d2c13a86930e2e1464352933f2406184c30b824706060c1439f874d0e6e01c492c81d101b652424f4ccf913d252343df87c30c26185c13a82472b361a6c35283030e1a39baacdc9e90c26185c13a82470d361a94acd870d03ba0c12acdd48d0f7e1f0c0e495aa9cdf5654ad549e999f252343df87c30c26185c13a824731360e844f48be5312e56ac72b82dd0e1a39ba710cc93080231224f4d48d0f7e3a9ca4687bf0f8609d42098cf931360e844f481bb29825c24c4549e98d4a09d4a4687c30f7e626c1d0869328621d2c3a687372b561c34c4e854b1c4261441b382d107a2566c0cb988913d16276a4686930f7e18443e195ab0916006413a989b07421d2c30a84410a2a2a5c836589b8e961cdc0bc8548b12f52343df869b0d26625c38b810b2981625ea46839f0f7e1a4cc2d8109085e2a5ca7249ebac2247324f4d87113d227acc264d99891a625a032c065035a068c6cc589984ea6182c4bc2731da96256308861730d9624e35186110d2618542668440b1232a5c352874d2aea0f44a268c92b11f1a6c3088615010209c431a8440b11b18443098275090e19dac45c69b0d26616c0858716b113185c30a976580de5d92c43c22b06c60b52c42cddd1bc20a7c6a8406580ca366ac41c48d1da96206132925eb0ff01cc0378328b0fb01ec03c8ed4b0f739a471b829f1ad138ae72c987b1c55566e34d874b0d261cdcacd979eb0f70a7c6ad4e2f84b209747144da39c5e39d41a68da2b0f3097407a83189cc338a430d8e609c8f1304220456b8c2618542b5845e9bf7389c30d8e46888f111c6fd461d8f0a13d22d6c5ad0c3961de07d8082b0eb0cbc1ed8350b0e708445cf58719c7639bc14f8d6e8903184c30a8480b0df184430b82bb30db09ac115586b8c0a4c72c34ce370c363ad2c33c4850a91535e00394d6b0cb10bc1fb5863865a0e0abdfc6e52f7d61862458ed4b0bf466424e86c1098e133c28a9662b0bb1a643508712b0b70424b885859a0d641e414f8f1cb0af426c8b185e722bd5d76bae83cc9f9b00fc01e80411f9a3cac0d6906eb0ab0f941f4899cb0a7149c93c52b38b2e1f12411c823256561461b283a0b09f147c9e6584d8ce619d4041584b970a02a45915847a49a20c4c20d2d50e424d9a947c6e300aa013c24c928eaa13124ca84582d8db222d2c13c4972dbd606e371869709c21c42c0ac6612e9d5efe361831f25861c5c06297beb01b02f406186c32c01591e02a9646afe31aac34c97f0b0031264260841909e15ffe36687faa5e709749795665865e5992befc425025e151abe1c3df04fe5e9620297a38db61fb22bdd6a524aa15eabcad27f0e564a52bbec3a322210cc636683ef05160cc43fd575b8d720fa42df574987ca54c2a8ed51d12ed137e24b843d2672137aba0c1ad1e8150de28f9815286e0ee44c49812ae0f147cb83571d8cba5e8ab7fc47d08bd5b9639185bea4631e1491856d58ee61f7435184a92eb54f6e0c693daa4af182c35892570fcd5b1e4bb87ea919b23341db4ed58c26184433b47ed8fda5b1c3918ed4ad8f48e438e87ecad83263c46a83352a271e0ca8956a587be1ae413f88d5130206342df8723076d190e3238643083a5b02b44c1852f51594e3b994870486099c1b7562984de08aaaf6c33d052a0f4aad3d601017556763b9837506e209b49f15569886e1532a94d17124fe147cace923ea4631b54918551f894e108aa87c6b7272553e60498030a79f4f3c2d9526f8d6249ba92dc72f0e4e101446b925a8cdb5a8cc00866d0b7d53de3b98041007e0dca109c77300e6010401f80712dc9000e12b830f115e223441f800304254a26370928892c30f7c4b094c3a5421f9a9b5c77b08961b549b552658ef64992240c48108b9491e3059246a85b1b0ca1654b183f60a62a4dc2b32aa951361f08b3aa84f1c44389810d0a354f6635584c6a76b))))) (q (q (q (ReplayFast.packedGroup 6 0xbf41ff8737016a1d3454b837329ee1a6c35286170c2a0c1c06d81410061290e05a874d0e6e0dcc1b78c2f05fa0ffc34d86a51486014c51283071cb60f4c1fc4a43816a1d3439b837306de30bc17e83ff0d361a94181830b009e290a54ac3811b81290e72d897507f10bf6624848117ca0bf41c7ca930be50bf63088cff185e342c1c782fd07aa324c19a87e712ee46d41d8827f063e2e7a512c6130c2e099412345f38be6014c51244b5896a3812512c69b0d4a102c96685f2871f370c1c78a251bca0bf41ea84810d361a9430886130c2e33fc64986b10eb60cd45218305048e21041268e6d1b2a2b9c9d04a439b860e3c0ee8e06944b370c3a680b51b462894352869b267e17ce3a68a42871f2a543248de51b860bf41ea8481016a1cfc34d86110d261cdc67f80a71bc61f9c3e58cf9130215fc38a883509e617cc205838e952b30bc324874d016a368c5128dc305fa120439f869b0c221a4c39b83f703ae39c467f80a71bc639843e58a951d11398632480b50e7e184439b8cff014e398429f87ca9d1314fc38a9687088d2896a7b8a249ce302d43a6873703ae0dca54ac0f504be192405a873f0e9a184430987371842341467f80a715222a5454981d70c9a1f2c1b992fb0a7e05a4ac7438f816a18443098e751cba09840b480f51a0a33fc5488a95071d37966178d0a83af1a9434d933f0e961d3430986170c2a47241b583050606036c0eb81d12921368e1a18c2f05fa370c7388da3030a0d0c61782fd0d4a1d341e983f69b470d0c352869b1b864cfc61782fd016a184c7388303060e37948e48e5b1b4539c620583f69cb700fc30b8615013204740184e078d361a9418188411d49378e32480b50e7e1cdc05388270f8d370e2408be49b431a4cabc4d81816a3a02617c6930e6e1fcc41080a6929304bc2a448418c26185c134824685fb12044a4884105fa3a22511cc2130e633fa17ec2fd03b6370a1c6c87f03cd0bf61c680b51ce21d3430886130c2e1cdc024837d02be3904123824b05fa471c8e4824d04d2360472d836f1d3203ac5118c2f071f193497d438d816a39c4309861706860e341c78e41048e092c17e91c7239201f46c08e5b1b3e2b9c8f28de295cf02346d8438f816a39c41c783430c22185c1be8dc31c0e2b9c03e816f045a3682703c343016a39c430886130c2e185408d8da12b6a08b474c80810c623a3c0aa845e95cf07340e081d71bc6381c6c080e91de2213c43f81e7028a5612502cc211a160f9c59d484189022f9459d86a50e9a2104649840b079521061d683dd291a39ba411cdbd1bae18c46e544b5ab4a37fa240c2db0c26185c12584b51ca5085eaba80672cc502d6240869b0c22185410b8841016a54bcc4f8a0500fe110205ac841016a209c1d1451380fe02041d040b590462104240821715ce0e741cf87c1016a085c3088615088201b441180430e961a943a687370a923a340a092411d2a39bc0cb83d0816b210410b80430d461d2c3498737087215240a08eab0a26622405a84cc9d572a5c0414ae780861d2c3088615291e627cc4783a900fe01a483684409047210405386931045210610b884115ce11ecad78e3d0c22185423d84412d721d2c39b83651c73267c2a44ae7842e27a4240861315ce38e424184851a0a2b4c6c785e719f138e642082172b5e38e471ec821074538e610b88410c22185422096b92b5e1d2c39b83650a921f040534ae79082085c4f484810e96184430a873715ce56bc22096b912922aec6e894c106ca01e46fd85489ba305f41d0807929812b9e420821709021cfc39b807f010212141d488210f892b4e5698eba95772aec70848419082342a502c69b0d264d04a3487129083120434d86931082281438887c1105128163088615042e21042428441140a010c240869b0d26145496487130f8218d2420c217090221049a0988f31360ea2420ca050902085c34d86110d26184c30a884108f6483c22085070e2a09c4351874b0d261cdc2668549020a480a572cae508f211dc7624ae59ba23b4a420c84112912b6e236846b1da525263098d04908320a43cc8a051292085c4f484810e961a9430886930c2a1cdc6c78ebf08d62104569870f090611042a484ad098214541699203073a530455d816b15b6477c1fe8d5c95b7013498b8ae50c6235b471c8e6d01e22b6a572ce271c7a355c07a8adb853e486a420c9e90902252498b82170d361a4c279871515ca11ac02689e9090256b455d816b0bce03dc2c88adb10812b9602186110c2a11044b284ad23022aea569cecb0c62392a564c17d24192aee6ff86311c3d281610b89e909021cfc34d874b0d4a1844309861500da01ac028804f00aa2b9c57484410d621d6c5728dfb0afa4a3c5648abb08961c6c7248ad3140a46640ea830a95cb625c77049498e7e1d3439b8217129212143a2861304da06041d4859726963aac4f484811dc2395c5728ec29d5709b46fd8949aac256e23b3c6b10eb6599c9e44217842e25243b38e8d82f261426fdc1810f820ea2572c6311a09252634d8693090209c44a4871293d3184c30b955c8ecf1d9c4a4d44d042d1d9e10b959b09021cfc34d86110d26184c30b87110e261d9c138810d30de091cac0818115ca37ec682863112922a4cb2349499d56186c718421789021cfc34d86930e6e624410b87130f8a) (q (ReplayFast.packedGroup 6 0x376e02380cf1d6a184c6ed81e905b621fc442884f1bfa134c9078e39251600e471995fd1c6138e6126925f262d376e9748ef09baf03dcaec4d9d806e00e46ce4da79da657747604a959c7e2a5473a49659bae11b46e540cf9d6a033c70d8ddb12ca369c3a587372921376e6ed89658c22185403d89649bb705dc6d3c5ff03e5366e08b8e8481a71efcc4640cf819e034c7114d5f86d656d24b2c4410d461a4caa2490389ca483a069c1c71b2d033e75a8903019e034c75a86a30c221a4c30a860312ca05dc6af8441099a040c0f98d5f12ca05dc2ff86930d46184430a8441099a040c34d89ad2cc1357e34d8693090e56b42ff871092cb1d2c39b89650a91346e76584d51d8125962fc86a30d26184430a8485088252bc266460392ca1d2c39b85490216180c3a58737263a1522569c0871b6125960bb91d081a7184c269920f00861cfc3a586110c2a384426a8e130906391c2208d53095a00d4073964d1096217c48c80d30a7e385c23589651b6e15f42aa969902c22d3c126858d0ca21e6476a8e1e92cb0314028811b039e4d1a069c73f0d361a8c3a587371b361524a4e85f51b6e05d42b381cf0b52376c2e0947d0bc605940ed8e050f822052067c903019e034c70d489b89c6483a069ceb50c22185406984831c8e1104256824528ea358a122c613241e391c68d40d39d6a034c351869b018a13c475a824511363a9475a84870c2226cc30a84410d46551c4a9489b818a1a6c352827304d2398c724830505be2c02122c0c50d361a8c30886930c2609140bb80d309e23b045a38b450c962d24388944d0e290916062869b0d46226c2788ec1048a040c34d86110d26184c7528b47168a192c5a494110e210916062889b1b4e00dc76086a30d3613c412280ed008e184430a89070882121475e816708ee18443098b47168a193cad685e52601241e35186930999226e3a587371c71091675d80d38c26241a067c903018a3ad4021873f0d361a8c30886930c261cdc22192ff28ca4b9406784f11d96034c29f8b47168a26cc3258b490e221f2c41387152b5a2592069d2e5019e3b2c23686a308861a6c06284f10d4a184c0698e9f048a28945698e4b06160ba45f542458d361a4c38a40d39b521a8c34d80c509e2184c30b80d3048a2b4c5a340d3808e031473295a31d96097c0b881c11b99033e30886150906110425694751c8e35b40698d59037a033a0b8c15b3079033e07584831c8e010c6a880cf1a9e37f4429885f10d65232067cd51011a097c075846d0216011c062805125b605c49a3811102363534aea81651ab6479c1368d571aaa0b7c0fb80cf2902226c42b40d39c8e120c0628043037a354404680d300ba0334429885f10d652346a78051268e259408d8d5b02ca3532069ce4701a60b6cc408d5705d207246af40d39c8e03140218d51011a034c429885f10d652346a78051268e044408d81371a9952460bf8548a5cb184430a8487088212b422180c50d361a8ca3a949109e2359475289b32bea09cc13492e51cca0b7c72554919c8e1c246b7548da93a045c6a694df0a7e359a972c4870d361a8c35284f11aca26cc7528b0125ca57d2a32c6110c2a384c2418e470882354c2569474a8bb3b442aa8dd2a89b0424a08c82703e54bfe48192fea7431d2c30886150e6e619c22052ff8d46110c34d80c509e613c459552e584d20c12481c9031c3549b642795fc9d571ac43ad926c92073ad44818eaaa59b01a40f94eab9d4a3aaca5c85ff1db93aae35186110d26185422084cd02163aac301931c9d571d2c39b85490d261a8c308861508823aac2664ea580861d2c308861500fe01f4034807702fe3a9422051d18bfa5a2a68dc6a30c221a4c30a847b0882138c26649039d6a184c4818907a41e177491349039d7e474475a8103120617e498e49038d46391c34d80c509e24b340818d1b095a4b94076846903864bfc0f985e509fe241c481886b109e57f4afd8ded1b6a001ca6f52ff80861d2c03e80691d4b41b43a58737087215240bb96130289346e3a586a30b82040c30886150e6e110406180bd0a9201fc0408487004a0514b848df10e7e1d2c68d81c30af9346e7688d1b031a326c2aa81c31ba5346e76c86130c2e3a9468d52cda59a4b967238ec8a59b184c269920f09aa3afa92cc37b2c49391e30886150906391a703c6032d0d16b63ad86b10b59048e02881231c0d47460de8e1a9d57396c3038edc9d4b18c41238e52815751940554e998aaa4b92747c73f0e96014402a857c9d13013ca084e0da8ba3832738c2e11b6139b60bd84890b51398608d9240961f0ebc1c08b0e9cb705dcb454e41809e396a716c6130c2a5bfa703c6170c2a00f4a7c4de584ca0bdc92f4de38e6e1d2c2a64dc382fa4e126d1c0f703d13606025825510750dc63a6873730de0dc47634c2f858e57da573c0910175290e1858a25060d288e2018bc6940b339c1088b928903184c30b840b04950e3e07480f51af90bf61349860816b120405a82fd07fe2f941c7869b0d4a184c8e48ec706050e3e61780b5140a312417e86a50c221a4c30986171b020de41c78e2d1c824744511438f816a0e3c61783f6871f12041c78be4816b312417e83ff016a1a943a694f7148610046498a97253a0f4a521cbe505fa0ffc34d86a50c26290c8e48303063e6252521ca43063e) (ReplayFast.packedGroup 6 0x3a54b018e8101de184430a8441095a1c344208d5f1cd2394c7178e3705be0a7c4568eb685b3007c6b4424583d209143848edc848b07a400f86130c2e091403c810d048e211a122c0cf048a05ac30886151d6a07a42418441095a1d2c39b8549003e184c30b864f25ca2204123824d1ad239a416c95c1244e2b6cae685911c8213fa16cc0cf003e07a430886151d6a120c22082450e6e22046b48613239238fc30b8247049a092c32792e502d612b43a58549008624f404280db015a162c16c48818c9e007c423cd691caa033c00f92e5048a05ac30886151d6a07a42418441095a1d2c39b85490086184c30b8035110257049138adb1d4a20ec90d8849053602b4b2680850112211c9208141023a08bcc424847809e3642327c245003e18443098a25108e014402a8e8f137626e44da88231b4e155432788871ac5211e5128eb503d2120c30886150882007c02188471ad2221e51280cf048a05ac30886151d6a07a42418441095a1d2c39b85490c2600d407788812b82489c56d8ea510762124056964d011236447208df09103033c077803502d63ad4021893d010a02b44248ed91ca611e46c042d985b24be2423c74b0c22185c126931720da08b22c8c0350c22486c41f829b053e212c900962b1bb9162e308861509061104309804d008e361c283920e89ff00d4308883f2436212c14d829f2c9a48046bc42d99d6a184c44d8ada848b184430a8eb503d2120c22084ad0e961cdc2a4801f019e359c077858b108e213c122870d1cce0b646c680ef1082393c16f887685b307a475a8483048a1d2c39b85490c22185422084ad003e359c06780ef0b162124440804f02020b640ac8e7d04ea254a16cd20b019d09163a587371d6a07a424185490c22185422084ad003e359c06780ef0b16212412280351da60b6456d8d8f1c9e13fc6c0458b815a59340448d8d1c8237b227fcd670d4a1a4c3098dab1cfa0d94ab082d71d2638d41518af685b307a400f8d67048a2b6c7698ebd009a033c07780350c22185475a8483088212b43a587370a92010c02984ff1b1a04047208de51bda399c044825f015a497c4258dc905b241b227fc0ef006a184c30b964d1096091c16cc24d04ce39f4a564245848a3ad20f4ced1019e3b2407b8eb50c221854349801f0d461334220847b08ca4e84adb816b03d2162c48d891911060b646d18d691d7e00d40d181b1009a37c474a928b2c06098474042d99d6a184430a86930d46133422084871db107a60678ec91d6a184430a8693003e1a8c266844108f6121c232808100fe4e8476c81e904c23a0430986172ac2091c98b41e98aa20b64adb86110c2e07a401a8e3f2ac208b46ad83430f36247216cd6152b9907a60b580f72b6e4a2c442891b0b221e6416c81e91aba383c53b41e981ee56dc0f442d99d7e15540e78dd2803f033c75a8e47003e03dc764401f8e961cdc00f854883db37c40d08dac803f13fc75a8e47019e1a6c351801f1c82048caba80551d1e55c427884ad03da36546d38d1b155107b602a81231b9e2b94adb81ed05b2243448f85051d8a3aec6e686518aaa162a16cc0450c220b643258651132a018a16cc0450c22184c56f89970ca6018a0f6c69b15ca56dc34987150246373c30886172906221a00fceb51c8e13fc00f956103da37240678dab15ca56dc76c82d9110d07b600f80cf06ca07b46edcdf1034a3a520f6c693003e558475a8e4709fe2b9406795b70d361c546ef81ed02d63b420f6c69b0d263ad47238715020a09c4ab080cf1bb6378498b81ed009e585c21c920283db35e40f68d7a9bc309c4add4ddf84e2184c30b8df51bda37740b5825b03da091c6ef41ed8072012c0f6493d80a2398200fc01f09fe3ad472380cf0d361d3430886930c2e1cdc38a948306de0b04b7c8ed9095a29dc76491811da1007e27f893d1d6a05140128e4700861a6c35286110d26185c38a801f0176520caaa84392bbd007e012801f0d361a4c38a9555020a0c94041493d9d6a391c27f8ae5019e56dc021874b0c22185c30a873700fe01f4034807702b211048368549027e37249bf822d1db229dc443ced11c6e38346e944ff819e3ad472395b700861cfc352874d0c22185c30a8649090e56e4220812f09fe01f40348143027e05e476a957500624b6405b8821104e0ff41e88c89172a2cc460b8cf719e20f8419786b90ebe24f227fc6110c2a3ad42438441095a033c72395b70c263b440b58887241e489c26985511d9211d427f92d30b15221e75f8ed10c22185475a8487088212b4adc80cf1c8e56dc0f0873f0e96221c6f08ed51d3237ac09195750afa37342aa92e915813786235804d02d601ac126826f04e655d46f08ddd0072578a443ced108d60134067816b0c22185475a8487088212b4adc8e472b6e221c0d28ec91d2a357c71b80391d320934aaf4e999daa1e648c04887830a11ac02680cf02d6184430a8eb5090e11042568e470086185c44392ff1daa1e6474c805102365a044a952ff849a09bc97f8e32910f11ac067816b0c22185475a8487088212b44438504a5ff00e40f652e9904e182274cd1811bd63aec74c8dcca5cb03d40778d58a4bf373c41d8849015a35a256dcadb1d7a11e47604dcf82d605746e751d18aaa559a752c04d00963922742d45d1d7d39f60b581691cf938fe01c80351aa9))) (q (ReplayFast.packedGroup 6 0x1d346f583d1034a07745878e9e826b03dc02b8617015a1844a418e331bae3794725804f007a0244920811115ce017407286a50e9a22244478861026a373409b8e9f05f2074407185e107a23aba09ace91007a048c49e95851b520d3c09a413780ba0e04a6e405781d2015c056870f1b2d044e272813a80af074c02b40cf8f060cd4a1b4057809e00f40489241015a379438686170c22520c02b80e50e9a033c27480e305b625d409b813b03b2044400f86a30e96184c6da8dbb1b7a372c41181f7082a520464685c10226225209dc6130c2a59ca09bc0ad0e1a1c3c7704113803e00ec308861303ee186c415818f1a71034e20a844c819f185c056861129060244027803d248204440568de500ba017c0728e371ca607dc27480e305b60be47508381016308dc0a440ad81ea4b941c7804f01ee399401e80912482007c212874b0e6e15340a095f7007a0244072861109d2038c0ee85f330ca5b1200fceb5019e04dc00f92e51c8e164200fc0cf1d6a007c29f80d32b261a4c9d086a3099a193c0b18137095a184430b80ad0b1a09340898171049e02c4425885f027652741a181e9045a1c2498b89e92b41093e126825f04c2096c16c8e5882271a4c75a801f0a7e4e8435184cd026e356412f856a815b034c3278eb5003e14fc9d084ad019e02b40b8899f1ac502b60678eb5003e14fc0699593015a21a434993a10d46133432784ad0c26093c33e8113293a2184ae9884d0aa259349138d628cfb007c4cf8dcb039e37a22c6c0cf1d6a007c29f80d32b2602b434993a10d4613343278163006e12b40268443107611b42b581710162212c42f949d03d21c246fa81cf12c907a66ec81cf1bed02c60678eb5003e14fc9d084ad0c9e1a4c35184cd0ad605c4ac981370c22185cb2680b1053607a4384962930e115ae6b787091ad9034e75a801f0c9e033c72380d3024637c4a6a88610b1a02b442884850ad63afc026817500a2058c01b80431d9211a4afe928b1b220934c3b40d39d6a391c067864f02c600dc09b801f0cfa21847648e691ba6012476e899f1d7e11a4945825f04ba3b640698e808cfb033c3278163006e04dc00f86111d9239a46e9804902263b7409c899f06863afc234867d251621b4ac58eb91d020d341be8e3706ee394a33ec6110c2e093412b822d1c6d02b675a801f0c9e033c42e94d50a7e4e8425680ad293a19f46f881231ba519f66a881cf1a9d02b6424885d0159164609b80cf01ee03d4732458b8bba16a2127c01f1d6a184c127890303a637a2127c99f1b0d07a66fa81d31b2904de09b81d31d6a007c349853f27421a8c12784cd0e1a04dc6f2867d06e24c5c30989031d4a211c38780cf02c63ad400f86930a7e4e84351824f099a1c347708d6f1bee3b0c07781e8826f033c423824f1d6a007c29f93a1095a267c43181371a9635cc0b8c0ef29aa515c12241379d6a1a4c00f853f27421a8c12784cd0b22121438680cf0b16211c0b1810d095a010c074817100a205d49a380830222093409b95d510c22134b268d6d08da358a431c8471d6a007c24286930a7e4e84351824f099a1c3408680cf0086267c0e781711a9636546c38d7108da536413082551afe586c6bd4171908e3ad400f86930a7e4e84351824f099a1c342c884ad019e03a40b8964d1096217ca4e870f1bb105c6ae68d6d1ac6353c236817104aa216e5128d56908f1a4c75a801f0a7e4e84351824f099a1c3c6d9424f9d6a007c29f8dad049e1dc400f80cf108e218c6c88df129aa267c42d926d1d7d218e0678eb51c8e211c6eb8163049e1dc430b86112906007c7198d891bd6011c767899f0e163afc765825b03d311b40f44847819e058c1278771020a3ad47238591003e121429f80430e961d3402780911bca4904088812d02ea15ac0418ea51d7e093413988472baa11a42368eca908f033c0b185911d6a007c027804301224904088813710c6232c33e86170c22520c72380f7108e38cc1a68e7a849f041430b861129063ad47238591003e1214021864f110219f496486a30d3601542788053008a01440678dd702c63ad400f853f0e6e1d341ba86131d7e093c7198e911b9a0d3c5868a1d0896284a127c4691c6e374c729824f02e12206067864f02c63ad400f853f0c2e1844a418d9d0b22367c09d886110c6232c42388811c6e3a0412c899f1d7e0134234928a9103033c32781630c2e1844a418eb5003e14fc6cf85910276218c465884710c236747238e7b1c660964767899f0e1628947528ebb1d9611b494548479d6a391c067805f01ee375c73d8de5072a392c1bc81dd1d3d193e75a801f0a7e36b22c8ceb5003e14fc06795930b1a1dc46d680cf035e3a522c6ceb5003e14fc0f680ce89ff184430b8e5529064c5a16cc6a50c221a4c30b8e29310e2d6a056d4d7015909160d1962a83d3068408ac1152ba9007e067874b0e6e007c2a482451ad2068c0d88df11d2a580c0f48245019e0b640f181e50e961cdc75a85490c2600d40d18ed11db23a046f884790f3609847208d91008e021cb4880632516214c48f88c92c3e16341cd84d30686483c6e48e8485b309143a587370a92033c16c803501de068c0d88ed11be23a540b58e412c063644740804703d23b6423c879b04c24b5a0f4c0cf048a1d2c39b8eb503d2120c2a481a31be239046c880870362) (q (ReplayFast.packedGroup 6 0x262c4c4930511ce493496a92df0a3a284c324864b13722a02509c757007e010ca1c879d0afe152c4f4c7730ed628824dcc88108b226865278215146526564ca8291110212544818a870eae1ddc038803f008601d44c5898911ce493496a85b30a3a06141e9873b0a9615fc2d4879d0c92192c4cbc459150126564b2888112062a1c3ab877700e200fc021807525321ffc3438a81132a1cec3a783370a9615fc2d484590c921e744b793052872282a4cac291092a4df41e983d5030a16cc493889f11520c34b8d89a892cb4c6c4e649399102240c3598a870eae1ddca0c93e507fe061449c931b150e22044e2821512ca271a4bad31b13a924e6481888127ca06143598a870eee1d5ca0c83ff279a1cbc929893912ea293410a8a3092eb2a1c9fb897d116e25fc982890311020a44b7083cf0e760cdc1ea889514221644ac1917e9273220454389392799259614883d30e76247249cc90327ca061428e8881150e24e452382150af6268249cc071007e010c03a96e10e76162e2c5854a920729f43b7891c912b1ddc01f80430eaa4fdc4be897711ce49fc3ce92650afe152c28e85290a4e4b5455e460191021ff430088290c022a3449c8649008246344b2889514fa01040218e3b0dca240c536489591022254358925114c122564408ab1112a49424b2c03d00865dd249ec60115d601048c68ae10d6201bc01e804300ea2adc9288acf093a5784264493991021804020918d007a010c03980750dca4c6cbba893915c22bac55b86b124a22b3c4818ed51dc124e6020918d0c0200f40219775127217f43aa8777007e24f44a9c79d12a315fc2a3493d8eaa4f2c4b449398eee00fc0218ad715c6279455c8757305a26344c5930511ce50e43ce9265144215fc5638773260524b63b9891d80e200fc021807512391806038803f007a010c03a876b2aae151c2a684c90a4e18042d4491d8a8e24e42a6491b8082010c3b789198d7a18b2481d7f123b523be294803f00861dac2a645d180e200fc02180750a8e17442d448ad9042555a44dc60b25d5220654985cf1101225698d85fc911f299438d8a6c911314a42a64881911201c401f804300ea177c4404889882222fa443c51f2a0d22062d4854690d300fc021877329ee218e3a7854c90c31ccc3a0854c90bb1d3c2a5485b8b6216cc28f849515352136ab685b0908f3f04baa903690471b3c1694769a65e426233ecef71f76068c7d8464f82d23f722fec6b10d72277a2cec7552a5916465188ab7072228422c6ca4114420e4457540ab810e039c05588768ad7182c4a8889d2675139641086d0896b00fc02185930a8d111e3b496b0871f014c02786ab0d3e0c2a1b8c47b306d0be60c9833f2dc10b6601a80471c3108de16f830e83d301e403e95c5239905c690b942b048504de0ae8b18815b1f643ef83f680bf14e42a08750801b017c00685fd00be0394adf400d801a0182032c2c107f9003602f800d00ca1a4c351801f084a03945938177003e1094351874d0c221a4c30b873700ba0514056948306de0b0426396f880cb017c0bb800d01ca007c212874b0e6e019402e80ad04e253042a2801f084a1a8c349859d098e584405e40adab4635f40768e6480cb0034072801f084a1a8c3498b2680c3007c2128de280bf015c70d405d807a185c30a8e88801b02b400680f101ce35f402b81c71c0500360f48171022638b405680e700ae007c21286110c261c3411b800d144a0be46db8d751c2e387c6ff8abb1c220e042aa8e091a62111c0e8956100ca2d3a006c237026e02b4073805701ca00346f294c11ae9003611b81e90e1a05c40898e2d00ae0174030805f003e0b6417c8e171bfe2aec70884150aaa1144b1e88ef001a57aa17cc70d02fa1c3c9a0946885b302b407380571b6e071c6b8423783d21c340b881131c5a04dc05680e700ae289411b82f90e7e1cdc3e582d91c090be672d95b885b3184c70b8e1f15761e6c63b4237944a12d411b870f1bb20df472b4237944a35fc0e28a9482271cfc3a581130af907a605680e701e6015c70981c71b1105c605680f302e23b3c07980571c2603c440e8e6482e3039409b931d015a03c402b8e030e1e388a09bc0ad026a17d407980571c2618147674135803e1094ae440ad815a358c00f84250e961cdc4cf8544822711f4ae040ad80ae354c05681c71a9502b60568d4f00ae354c07280ed01d635946ac85fd022607cc3868d6d1a9a1cfc3a6873700fe05f40bf95c106e2356c1b987cb1ace24b46aa411381da35940758d5900ae354c2fe85552a86359a056cd4f00ae354c030805f01ca007c21286a3022615442aa8d670bf202b46a580ed01d635946ac84891cda1c3451287991ada355c31895e109a657cc90f86588227044c6b280ed015a352a089c0571aa6007c20a8d4f00ba01840568d4b01d635643868d6d037a354408b814b10da23b4228863110b502b602b81c71aa5015e03080e5003e03bc07480ad00ae2d746a5870d1bca35b46ab81131ac6105431881351a9e074c6a88117026e1144a6795d2826f044c6b1801f084a1a8c2aa8d6709d217d424495e0826b015c07780e903b2352a02bc0ad01ee015c6eb8ae7009e37947488e4b026a05c40ec813682e3185c30894831c6655d46d4948505365a3209bc0f700ae37340568dd71bca392c5738e910d4a) (ReplayFast.packedGroup 6 0xf7c13f8753af4a164a359c4050fd9139650089f113de1d6c272467187be1fb231bca4d24a229422bdc04330bd0e9e505801513ea297401f803d00865dd48c5897722e249cc1d395e50af5135e01e804315465dd426b893c874f0f9435c8015074e135c31b43a787ca1ae400a83a70c6f2a8cbde89f8874f462c4bb9171007a010cbba83a71279187e48d8a1a8c03005401e804328be48e44fc86d92eea27ea2e8c4052869164e00a89f48b231b0436189d08b1b0cb444d458b8d820062272c783179d005e35f84e4802b005c00a8a7c88b30c344544015802a010c983401788b2005a25ac78d0cc21f1222cc6370029005e00b8015007e010caf2876508b2151c2a6857f0a3a14a425a8a348a4b1d6c9dd44b5910228cc3c08015007a010c37284b5302a28ec94c898b1312244c926855725aa112c5179775146112d6519803d0036010c03a844308b6155cbba8911145e493496a445994ea010c00a803f2bca1d9422c8989131e493441a93c9096a22b447785470a9a15fc536851d007e00f496a89af0bda216c0d181a11df512d600a8765007e010c25a888915a112d60218015007e5794563924d25be2a9401f803d0086151c264857f09e617a222cc4b511021e0c00a8765256a1ffc36c878d007a010c0398a4714c21984bba8a5d08b22a3435f8821286242f222cc75b26cd005e00a863708b225dc8b88017096b01c4037807300ea471444087830ffe4a6425a86d9156512d64408783256a200c94c83ff14b20a44b5b401788b201c400b8043002a00fcaf2815712a200f402180750036005401f95e50dca605422d9775096a00543b28043007e579455f852511122af2292c8810f06260441a897722e249fc40185ed10b60ffc0f08185306112d603a801b0086005401f95e50dca605422d844311021e0c4be89130bae155c28f8a6c88b300543b28043007e57944bb917124fe220401e8a3326a628c4bba8a2f25be222451a44278eca167c41387c4874f60b4518408b80e201cc1d4403387ce266200ac96508b200544f4876f084e2b8c1088773006626f40548071007a010403983a70b1a3c8a00ac08b110211643b987530066259435d829b002a4bf42df897722e2149453685c5096a15ee530935314c914964d4857b148d022e440808b08b21dcc3a9873b12ca109c3bb803300de1aec14d888100e201cc03a985507fa16fc9be897707fe45c44014459802a149422c8a6d084e022c0198a6526b62a32292c03f0086149c2c9854a88b300fc0218888884f58ec00a408b8116246c570408b802a022cb1d8aea811700cc3598619002a12d456284ad11021d6c98d89e301164d64567408b896a2b143c0803f003614a42e297ef156e1dcc36c9749143d016624a96de8067005401f803d008600cc02c8aa28067005401984d712362a82019c015007e00f4021803300b3151c2fa84c880671d5c30588810eee01642bf85930066259c4bb87a107164c6cb1d89d1154a462c4348a0e80672a6c44087d322e2243c9a98a990b8a2a7428f85591006210c1bf8a2e802b00543008a5c802b005401988ef14d900ce4818a870066192c3248015011601c401f804300ea151c2e885a908b22b321c3c391065a0d4213ec04926e1022e4818a87006629d4300806f00ea146c496931b110201c40208073011609f44f28ab9042213dc1d3858d215d09f644093f712fe25f44bb9305116e45c4c16897507ca45fc5188591065a560a045ca11144260b441993f6806729d400a8881150e1ddc481931b0066022cc168aab13aa23bc55c8895070e1dcc1088a10811700545438903110217444ec8a35042a29440458a15287219c4c12408b866e084a019c757007e010c4c588e712a5005648186b3150e1d5c44087770c1618043e98015003616ac24a803300b215fc04584ab155a1b64c169253131a262c56b86e50d7e1a3c47387d904f21e74356864b0c262b52045c07100ea240c543803300b216a4293857f0d661d5c440877701161e744b7896912ce4c1441891710c3e4d9c56b876b04fa2b543098795146e4c6c10a89dd14a608449e98a1884fb4a64440408b8c92192c22c8ad480b300fc02185468067125448186b3150e182c44087d305b600cc49c858b132e15fc2c185870b12268436c84f7305a26344c4898f11f223fc347924d106a46bcb3a84d909b6022c96a85b3235a068c0778427009a3bc4292885310a220b441f884904fa01624d0c03f00862ae4553876b2605265e2c58881150e24e43298ab9132b1dac48e4653a2fa4644c16458b927222044818a870eee01c401f804300ea25942c583ff100626344c58989260a239c92692d50a3a284c324864b0ca6152c4cb85a88ca71dac546458b92ca24e44818a870eae22043bb803f0086265432986491372162c3ce879f0afe26842a587730ed616324d0c8810a4e26822c5c881150e1ddc4818071007e010c03a896f12ce4c1495794390a3a27a42c549b9a5be4e1c9324653943a25944408903150e24e43ab87770c161f4c0198a4125aa4abc4929255125e259c489895f131e4a6454089b90b06156472692650f4217a42ad837f08d2194c513832f20ed29064408a870eee240c28e851f1372290452792991501293e4c6898b260a239c5094a41950e240c3258a80943b25944408903150e24e43bb8803131a)))) (q (q (ReplayFast.packedGroup 6 0x1dcc31149a582f205ec3e649a18fa24ff24cec4992ec1266e3e8974a93331d74b57499780764e424cac7732a2d25d639c950c92df0054246827325c11cc61b5873092cb0974af14953857a5a32122c4b10489215642a83e907ce2dd24a8c3e126a925164189187065e53ac34083b0927b005421f852d24ee492405b84ce9273149c2cb9638925b1a4434b84f092433c74849891d8962423248dc05500a2165c3c7857c922305ac0b487a0921f121c21f867692074b7c99c935e91df0c7cafb48ed836a428413985070d821b8c24c9777098e0414212801f24d25ce419444ef802a1b948e4878d0cc255ecaac92010ee6189a276c4ef09da1ab2472c0f505ba602416e825110f522b61fc83fd07860dce3b98372912b178c0e9919880331b042c883f50c263b7c992953d00320bbc8fe87068ccb1994951488f802a239242ad4251615113642a88ed019a002c226442d882a119c216488982f24e5a440c03501ce20ba434c1492e66102242dc7df066e54e2428c44b1c99212607086ef08164e32416d1391f32135489d47ed8f561edca4f424581de09123a9c25306fa1ace1cc9623029d198e17082df21b918de7c48f8305ba3e62153c78f0eca4aca08ac3d704fe0cbc108875f0d6a25fc4be8977260a227c45b91b522fe0a9c98f82ab30ea0d541db847304ba069c0b281148c3f00543a492bb250518067f481ad1e8917f6014802d033d16de3b983eb06dd164e08094a28b1703ac0788eec8af705840af911a89af269c94644478ee60cec1ba441782c2052a06fc29301be028a1d5c8272a05084e00a810d237a4b243e3408b8d7a19acb4b404181da1354068403f834e57ba00dd13b1e8e12c489b40198d821b7c28786630e2100561098447002a27d4523801b0032022a00dca2b082e135c01f804106da0f54a619320803315ec20b84d70eb6006c549801907561b0c2ef85d9139a299453683df26ed15ee523821380362a4c2238337042615ae20788be80e73d6c7e782e91fa90066039881b003113967c682df219d111e505801b1526105c26b86b10eba177c2ec85e1111e298220bc07315190eae039801b1526297440d858a854743e479c82a321550e9e3f986cd07e501ce00b963b132901c63bd84f480df08d49184043880a00f614285b68037006c5468043082e01c401f803d008201cc03783d5053a0a841d380751dea282c1d5834b1e4501be2238a7d082e139441088250ad6282c108857b008200f4792803f1f8e01c403789a903e606b4834457b8fde24722b5c4e5104a208449644e5882e164c36d84e50af6282a272c44714fa105c10889a91f9a58ecacf4043882e010c1ea84e5088e0e9c03a856b05360054038803f008201ccc3f8a7d07560844851834b1f8915ae02183d509ca0e9c50544af865e4192021c01b151a17f42c9841704f61b6c3e986bf088e0a6c00a803d0082010cc3f8a0b14fa1ad4108856b1e42429424884af264517f62c984170db613942bdc3a707da291cbf48a2a882f006c20b8a8d0d7e17f42bd89cc8bfb164c20b801b0bfa2a341d38a0b150e0cbc3bb906507b226a22fec41700362a3403ac6bf0ec201d220bc01b082e2a32272c01b1519105e20b89cd002e0fbc1ea8a471416164c19790650eee2a1a20bc3d50b261b6c1f883ed138e0a14b5989c4874f1afc3b996a700eb20843fa4033880a1fb200dc91b082e0e9c00d8015006627b44e08a01042200544e089ed0fc200f4020899b07fa5af2019c3a7082e01d44ef89c300661f9c4bb917124e6271203ac41700ea187c8c5897722e249cc51c407580e201bc039807530aa09ec36d801b0fa601c4037807300ea1f9c92b897f260a139405484af22fe2672272c7e712ee45c4939897f113e006c13d86b7055608445034417874e005448d84170bfa13944e045fd874e006c48d84170d6e1b6c2fe89df14aa09ec1ef86b28bfb0e9c48d8417139a1d6c49085fd07d226922fec75b12421f9c4bb917124e6289a20bc773007e01048d183d5002a29f44fa87e712ee45c49398a2a874f00fc02083a70ee6105c1f591a2882f0e9c3618417148e010c9ee801b0d6e005453e894513e9105e3b987e1007e010402183d52f2e0db4b53874f00321f042a543a780361adc1d38593082e5aec50544178d86105c1ea857bab860a2c5234417882e164c36d83a700361adc9d587770f021e0c5198a3f007e010caf244178eb61d7430f43a7802a18dc4fa401b874e15ec52e803d00865dd400d89d51236105c2fe882c803700f402197750036246c53e86b1082e180431bc4071455180600a88488037006c35884d7923629f200dc03d00865dd400d8a1124a2105c50a401b807a01043ae801b0c02262441885bf07aa5ca4a3b401b807a010cbba803f0eee1e043bf84d72bca006c03a845b1586164636f98148af70e9c52e804100861644a6887e1007a15ec31b96a72e4a5ca4bb980188c6f1dcc1ea83eb0c6e1a0433c86b114aa5acc51c4637807a010cbba803f1112005431b8753050a21222bdc03d00865dd42fe857b13aa20b692889d88fdb0a14bd143a7874e1dcc35c829b007e01043f691a3066e0f54a7b8a5d002a00f402186c12eea15ec416884993f649444fe482d8fc200fc02186db2cbe135c00c87c10a8d1fb635c829b007a010c3f68a4b2eea15ec31b47ed8d72) (q (ReplayFast.packedGroup 6 0xedc95c89629a633ecc81a81ad1e19346e8448feb0342415a630c201048d31762008b20986b06344264c3380fe05145514bcfa44a1a5cb134bcd805605125e0c7830efe1e0462e4ba583be03842f14b5d8bce41725adc1a703463ef25a7c0f101ea03ac78d81c71dd52c9e840911d0bce446258cc2852d652b1e0298269010525960b48964876706341ec96dd0765251e4a38f19210606cc7de4947958e06bc4a34b0f880e2bf2586c78909e92bde01d8039006a3c9a575caeb196231d42008bfe95d72bac5e6840718652bae202840317792b9e8e1820495cb1e0c1c14ae388962e92570c2df25f52b6eb089613033d2b5e30d847325a12b56288860895a31dcc19b83ed2cd52b3e3ae83db23392b361ec84ae869b42d4884834d1fc52b1eba08fe2958b129c254803095870ce411543b5850a10141da4a59894e296255fc7510a8a2af6212801e95772094a9b4ab984560dba55bc33f03260f324a3cfbd03623be2449c3910efa1e8211dc24304ce09a43e340118c6219644a388e91126113c008823a9567480455291c8956309bc13a8372955b1adca8292de95571b4c8e74aa9a55e25da553c4430b212a9632e97ba9547607c2a44aa189c6178a065c29d06922dd2004c0eb115e22ac446884f0a9e002406545f1850e17c254ec36f0672090a15bc107056e245eb009648829b01240a6846b26dd19460b0846b0ca1163e0b0858f122e105a548c3d129c61d3419f8a4e928b0f6c4a24a8da8722eca488c0f70f421e7448893d094471a1434197ca93a34d5c5118bb690f74ecc394471d8e3a1c9c4e840b184a221ec42980cb000e00240584a8b86f6053a319c7430fba18cc9b287ad26e929ee202945e900b09ac1b74729a8821ca23f2c5630bc51ca64c7880515161f94394898f0db2200c4a7878114f52a2e394898f24d6253c63c47e58e521f921dcc335031a0ee23f2c98f28a226043f24729931e253c00b945118890ece0c683b284271d8433093252a7a5d1c94f87c50912060410946678f1a199c81943b3931e23541d9872f0e511f964018805129e1c7433c87e518f52a1e3c685910cc2110c3e2857f0aad29ee63092a718a9272e3c68661264a297c85e40ff87de1f7c37184990a0e06d48508273065201ec07f954b139613c4ad7967b078215ba394c84d076a1ca4c094951831a254253bc7d90dbe1afc3564a75a33e5882539d601017d297e13982652615296e5078750948b1dac2a549f3a5be0634b5449cb8932552c07f922709e1269e24d842293270514015822891fb00bc450ca0f08451d9e01c80371f951b268b691328cdf3d3479886311ea9175633587108a07140c53f8a850baa298c3378a6b002e2a2c3648a5b007200ec3b38a7b0ec6149c2cb93728d93005c5458a7511e623e493f897f308119be2ea85d314c517562ea8a7b14ee19ba2eac5d50cdf005c54545d594e6228453585d515224a644c4883111fa297c25189930d9219bc52d46c98d6e1b2247ec98d11fe262c9af88fd14b517564c985d514b61274337c43f26ea168c33748fd928653fc8b945d580761adc2ea8a5f2a4e23f49af48a1aa02296c53a922125bd1b2636487ea8a072a1c5468035007200dc4d38a7714f61b242818a5b0d6e29d447d88f910fa22844bf81b7272606140c68a09148a0cdcb8496e1139627cc13d82aa8a0729dc53d86c90a0529d635b8a748d93269c1ea83e707c20fa45048a451396089c8c7828b0d925becb844a9b8da648fa54cc78b0f912a56335940695270e749014a8d8b8e29aa281c03b0d8e1dbc21f850322552a1eb1d8a8a83df07bc0f88082950345cc922935294fb19ac98849f1880e27c253bc03900761d9a53ac0350076514a281c035007600dc21f918d1e963fbc163836b2a9e009c015850323a50a9644f82a494db1b2414583eb2e12089c8c796fa94cb057c1bd89cd2c46478a0ebcc8107b6303a00ac01503ad17ce00a85f294c3005494e4a5d802a613252cc0152da9295600a964694a700547284627802a189a4b8c01512e1083600a820c94a300548364a4f802a507222bc01508ad293600a91b68a6700542994a4b802a5d0a523c01525dd290600a92da947f0054b3f4a3b802a4b2251cc0152cd128de00a9586946b00548b44a33802a53ca518c015278928be00a93c28cdf00543374a2b802a5492513c0151d65288600a944a8a5f00542974531802a14c250fc0152691287600a93468b4f00542d34a1b802a4b8250cc0152575285600a9218942700548b544a1802a1282508c0152491283e00a9276941700549204a07802a479a500c01523d927f600a91d6806300540184083802a020a4fdc16123a1271636d89c493f33cdc88084b121fd27d62588f0093e308d44ec49ef8542499a4f6c15f28360c624f4cf45053e42e24f2cbc1080e101461a49e3814212aa4efc7db2f39277600a8749067e0cf4145941c93b348c4922981093ab09249f682690f9927469b085b0939b057c0a444ef89de521a11bc0eb046d04de08b8136938f1d5c9b549c58f0239ca319c76f0c65270e3ea91f293831b0cc21499d8dc626720cec7df033926f620196c08c871a7c32149b98db6496a069c46701a516de19b85b6894b09a4b1a40df894a037a43bc0e710ed26be3b993de93531dcc9e9436f8ee60dba1bac77306e9246e293891a8c47) (ReplayFast.packedGroup 6 0x3ac7cf505d87020df4888500ba03a402c1bc9012a08f05ec6ee50339dc2426a810d09b200f44d40d290629daf3b8476b90849f073e0c8804ff79fee41827ffc145023e3ad27fbc1a31ea93fbeaad81de9fbb15047734fd980da01a42d44fd58ee60d943e34fcf85825be24b9c69f0b81211e4b988469f9b416c7f981a121253f1e4b9909a9deb3fe484d81a120c5198e34f96268c6f198c31b8ef521f53f163f98fbbaeb20fe27dccfd90342411a7d8cff31e9e069c82d4faf9f2a06947ba435d86ba4e9a7d5c9a91cf53ea687b8f139e2641e27c3c4990d9613327c1d023222e438c7cf8f7982be02c27bbc49f01453db619b85c29dc33b847a181a320a53b860d28ee09ed3472463083729ecf3fdc0d68f549e733ce483c4f63adce0fea7adc04920413d6614b80e29ccb39947af4f399e6e06b47eb4f27abda0f4cbf98297141d3c9634986a3098d3c8e34986a3099d2b0e56191fe8e43284439088a09e4306f46fa4d7faaa62adc6bf4f1b852e00c2561cac306d93c5e849912f03623d3a789c1b11e6d3c361df83f89df72964b134ef794ca43da521c6a514853bd617490c8935706a481b47798ef61de466e42cba3fe0db43a682ca81630df405844d79356135a6e2cdc51c1136ee0248dba9de70ce41b94d7b8486593a161c2c3265525ce9428fb503463bea33ec9730cfa35ecbb58fae9dd70204a634ee780be0d7c73d48e3966e238c5854ee38932585a770c1b11e213b5e78e81ab206d3b4e78081ad1f5935766ae8e1a8cc7198c31b4ed183023b5c2d44ecf933e353a765c3d907ce3242763c14114393b160d68f4c9d8702dc05c965a9d7b0dac1694ebb859e3a9474f4eb982d2484275bc26518c13ad68f2975d07ed3acea7e88628c5b1dbc308853f1d3e18b2757d1993016589a162c2b3058a1ab2752c6930d4a0b5274fc17b0242525c02f4e99a1323d540d891329d23596c05e4e8f8d2e4fd2744c6912f8139865078e609beb37d4b8a81b1035e3bea6facfc12e1e3c726f5cdeb1be93a163ed949f1cfb1764be942c988fe118215ac2b5059139ee0bd937a9ce713144304e6781265812714c2b9098a38a246dc7db2e5a1b9c46d863e9ccb06b47764e618ede55a40184e55894213c21ebd2fd07ae2e72165c2cb2c95226634b8898914322840184e518f7a3772727cec704d60aec9d387509c3f558ca4c8e1e9b7701346dd4df59bea3e9c0af8fb89b0309341248d809c9700dc01c80351de9391e23f93129c1f383c12c8261218538fe1bd838121a138d62f091f690c71cec4314e338d324f621a0c6150681384e0248e129bcb03d46f24e2d8dda4e0a6e5cdcb1bc937ae0b18dea9c53109400f82c7059a0ae4314960f0d59372e07c8dca8837106c0184e1f8c2e1d4270cc25904c242a214ec29d172d385e023861a91b7107422d461b8072186c23988da9c2b220442794149c27013402590069c1f42c412d911e9c0301247004e0d808e3da2701c1cf0af938060238f628c9f35443274df582ca058c0ad8ffe9bdf0394079804f0105365608b8d949bc337847bb80e71e2503ce6f78df501e603b47714df59e36039c7bc4def81de03dc0748eea8437086c1b94deda69613c26f5c16902ba3ea26f4c22b06e5379670a8def1f0d378e135827106e5378607780e91dcd377e31296289bbb12342d4465f978248e222ec48708320dc432f845c9baf1a5435384cc9b9f1f9c3ad8e0093cf589c2f149db971a2e4c5568b9093af07ec507438d82c60e324e9c9d713a6279c55689da9b9b0974a0d830e9b9703ac7bc4dbda2ba179c8b04dbb808e3d9a6dac0eb01e23b8a6d6d3a508b6107e20f854c93f701244fd438d82ce056c80040cd819a213c1c64dab82ba05ac7d54da980d608aa6d3c4792b79368e16e82e11eb1367e3e585a30b2e055a532c11714c936764e88be4874b1b041d24d9782ea16a26cac37b072d363e3ed869d0d2a1f6441487bd0e2936363b983610ea136266c490ef04ae42c26c4c25904ba429a6c0cd811b12097c12890d29b133604863825521e13606129826104ba432a1a7d07104a641fa1a5c34b069e42b2462c2612ead222e1328242829309641bd95e911862314433888b2bae05226bfd401006125ce33e81b112e522d6a0f88b49afb0e4411a8ae49af706a40d58ef28cfb3c5c33e40b185be02c2044c089010e3db23a9c15f0ea535e61708381016135d67738f5b034e3dc2584d15f1eae12c48a84b07902e1e2c3b087f30d2220560e4881493d3081429742a385464d3c4f44b01968e248c5804b05965a4b7c5974b0396061afc39d87f29607208440c8b111ae6035c59b472b820e6032390c43300611a3e35c827b0fa2125c36e872b0d1e249c4bf92950e42503a395c72b0e3e487257fcb05160e2bfc5808b0312062c226b9c337164535c60cf951f006135b61ad91de9acf147c9c0843c9acb1e444ac476387be09fc35c96e50761189e3b186269ac717cc0ce4a539036294a26ec44b22e61e9426e42138f1a084a6afca112479223e0be810b111d356e2ee8b2a8c3f1d3430f467184fe19c26acd1b522e20cd42019512822b25fc98281152871355e35c97c29aab501493941fd8f6207f429e422983f608a26a9c73b0e9e15126a8c16702d605b47dc4d4f8d461a6c2784d4d8132027c1834d4b820e120cb164d39831a))) (q (ReplayFast.packedGroup 6 0x2cb459d8afd0fc71b6c02c41e78fbe0a2c36189dd152207549ea40cd8016079c066882883cf23b42f141d7a49e54d2066c6c10fbe178c371967b2eee49a414b899d2aaa42cc33092448017002c0668c90831f495439440cda646002c0eb9131210a179c2f19135225e134c274870f15423e5463e912d19da05ac06690170aaa3382066c1cf20a606340c780cc83af33b46708e6f27f24b740678c4680174c8c0058c85190e324cc279535191e1d6c64581d7155a540464041d79926321c64295350eba302c3ad8c8b0a3e1e0495788f3309e323c3f193072a022a542128c81092a612c25b400b801644c484285e702d644bc89a85e3154213a441484d3225a47442c88f950f321c24387846b0a0603a489990f704be4bec933883f25a20b844298dfd12c1002e1f08b3b07c22cbc1f0800b1052075c1f081e71659113e3c18c3a83cf0f841ef95350eb62bbc54a8b3283af0f6c60995350eb63064a8081d7126a100c602400ba136458c2f1816b0bce134c8af8aa109d245647d2846b01d203340f3800b011a21fc442893311d2113454d844ea6473f4498d931f99b2339428f8cf90f0233dca9a92af0eb625dc67894452a0232f298dcc89300633da989ccf5260733646728cf9309e33da7e8d30319e9193667b8c8907b6305a2d6cfd1195d10a65998b3516522ce426b864d085216b2080c10130514b5e37b92d6a4e31b0c93853118d2e1a7c38b530b803e186c4cb8e30a60730fc06b8c88a5ff31b406b8caaa5fb37cc6b5ce1d034635aa10dc33904353b4e7699002a5f32f6c31b82c1265a32c4174929c9ccb2f6c60b8cf92fa23222658ce651ef531d665880d718e94bbe1bb97fd23914bae5918b37042a2c42974c0a7190e30f410a8ceaa5cb130c38b529d9e623f4c0d69070a2db3fac82b81a71e8d32b66a18cad042a31ba7e8d29d1a911e1e60b8cf319f230fc5ed8391065a101c3c342dd9fa20b72772c25f04ae094484f42dda2da0b741708ee4a2db45b47744fd19b46069c7b7cfd105ba0b847b74fd19ee60b7c81f4da39b463f4416f8f5ca3d71b7c8f54f1b825a57b478d83d2a3d74acc8f552e1899a1bdc356517f931622dc4c69305042245fcb9f8354a5b71b84b6c52d9abe24b5e38186aca5a74e2c4494dcf9a92373c6a152cb891a122438a514788d211bc8a352c9a59241e40788f1ca59303d40778f36847b0c043728241047a4e0a95dc4892cf94ace24684890e314a8e00f847308ce3b0294fcc390722304294ec21518e54a1619e9283867e0f04527527786420c8c041526d87f2497e19283270105496e65e8b31199a2f6c60b8b9519e2124cb6452598d72541a92bd0a10f7a4912924d4b70e294916360978893871f9c35889c312fd49061ce8082a443100c61c4f0b98722f547858c82a32b493c8ca87e8980f0cd41978c0695a70b84569521f8d622e5a90ec6812725313e1be8c4ea3e747cc7f0521b961232f290cd5db19f13ade37682911d6e0c2a908c5950b3258427cdcf9b05ba0b847c2520b9196215a7a4cfed1e92069c82c4e2184ea58ca6cec9d11c4236728f9c1ad1e7d08ee100823a88a323a422851ed822e574a88cc5651fb927763a689dca1a71cec88c464fa7da434a0b1c1630c9d373e3588dce969f03e45a742138d7e084a545c15d151513be02984ee9113047c4444881808e220211bc251046d25c640d897094871a6c5214e1984ba38626d5c1631b5536be35f971c94ef184c53b4435893610d253ec82714f91b1636293ea8bdf0a6c2f740038072000a22bc79508ad292e3b98a4a94731f7c51c431d9b5e0c7470e51e7834635a28ebc2c70409474e0418a3f15614476b00911ca3a301340238f9c9eb701347ad51c583fe07ec13b51bd822e49628dbc56703bd46ce2b290f0a3470b84187c0eb01a24bdc1874a759ef63f048018f1d14ea25aa8cfc2db082542ae3ec83ef2156067a8c8c7df284146063ef83c314c21d42804c37b06f240228b6c2df1e5d3cb61748f2ca2d71d943e351698c6e2bf28a8c0932cc60fbc0cf511da146473288cc7490e9a3b9a7f8c6ef2f925a52299d7c90a6531f607480f51f1130063b794e693cb27946008cb5080231f2600c9e518013b167628ff09f6b0b1c8e9807904550c760d08df286370c7418d8082935744644d58fc1034a3ed24d5d119035e26aa88ccfe7210a0684829510182d20574808400980120c3a878cf251dce1a5435384c6a1c73a5c0d28df2a1a7521c125833906dd433e24c892d098d432e08e954d066e067a562cac52c4d247648e8f1ca19337240ef4f059bfa58847824ff39fe6424a863c05304021c827f9cff3035a3d3a118cac30461430e7af8eed034e3dd285ec02703fe46ca85cd09b1eae068c8314eb1a5fa3ac283dc11d033d3ee67dc907a9ecf0fe41fb82c706e537867b390988c03180484343a7874e1dac1fb402d805a11021d3c3a707ed2c065808b1284334b2c10c4db59b6a378277ec1b1035e3bf285ad0631ff2069c7ab50af87ba0f845ce50ad86c209bca4c43d7a5fa0f5c60f50ab885e527a854c903190141d6840900506fa41d2716d2b71c5942960ff8242a1471b3c15c86aca0ef056c0b29012a0d339b48344db581ea36d2739c73f1ce541b636782d49bcb05740b490129b9737946e550698a7e1322830c5f1290e0b4a7c1d1011f06) (q (ReplayFast.packedGroup 6 0x451483b837b01cd3ad63ee86970d3e1274b7e4b07a95e550c0de81c7269e4d543ed817f30d6202403383091fba434c5838a1d02823ad29aad30f0f164acca59534fa6aa4d3c987536b8f0a4d7e2258d66a6ab1ccc3a0878b27ad4d3ec35881b0611039e07394c4a69736ac1c68fbe8023095400845878b0e160466f5279941e49e29a4ca3107a53a96c1f9278859f3a946c682cea68f1cdc3a6874b157d4d066628ced25be3382544ca890b06299a99dcce1190a0f6c6095039803e10947914b5d96ba40e27a8cf1f0bce3d4299cc7370e7e1f2a4f7c25d13dd4cae0fd986c878f538c1e38297025a00c2992c08d1ce137b637186611bd94c8e34b869f0e294c7e1498f76a6374e948fe82f2a4931b049244487890e2b1a078c0f101d63ba28aec47908ea457247ad13511ea441a96ec591105141ee3dd87af0ea13a26744968e9a2f1a643508714939b0dec4e64d15941e4f840184c97812641ea5c5c11d00612bd60678d4895af2b5c89843dd95ea0f741f483e117150f765d883dd195d2d7e02c8d14819f34dc6978caf18e606340674b25992e345c10a8c4c95eb2d7c5928af4a5b3041c96c969a95e72be42c18af29f3f3e7c7d052d9a77e130a785d163205a15548ac40d3a06e425c8018f0b211e423408b80d3299e105a09bc0f7026d3e7e7cf85e71ef508a6aac82292d6d49061b88535244d487e7a996211f411cd639a873d0f9547ee3a0854491232244b1351d58a524664bd0515f82822b128a9d09b03623d5a88fd09b035e3fe258ac7810f062c523d9c7b30f4e1d42874c10728f142665e087fe923b247478e502b88da454a6decdbd213129fe01a866f14fd3e8e5e088028163441488f90e91f4602c481544498892555289dc6b9243d2fae3ff92990db21b6c5f5512f8eb21e7a896d13f2276179c84451018d320c123cfc77729da1e7a857c583138d42b6a8595a90e29000609a80009e271e043c18c5a9e17400c8478555212d000614080009ddb51fca3d8b749dc31dccbc94edb87b23042747cc1525be303a281c1d52331002e2018b108003002c28180009b7f1ac4a984db199ee2cc41f38c169a3f1d949d64ad7a25a155480b4aa1851e466a54dc6d91a3d0006000800b19ee4c6c442913119f2175c90c8ccd19b24494c0881db1312405c41885550fce44b467893a5260d00060008503001515ee880857b20052a4e1cf924088532dc41f48be282d7215459c8b9d07c6307a000c42900161f741ef9131210a05ac2f3912f226a1c3c38486f721ee44cc07a825f08f2135c0008ee127824b62000c1d5039e074c89290171f2a0b840248db100024bea1efc3df215e2e141f48c9087bf2c8c57783df1671292e1cf839d11c12856ba6836e942744c484285e7225d1ce639c87410f89275652e87c492f319043cb494b95264dfa470c5150a1e020a32cc07f2ba110a600584290a07066c5094429853610a48989085110a05ac2f38799225e44d4387870921ee44cc07a847904be0c6445788e10cb218bcb1b8503295a44b2251d68f0cc24722214c00b1296128c254849d0d3e1aac248842930ae1b0c3ee85bd1cde577c15b942d1dae23b459c8b2d16562c8c59493530d6e3b6c9b6496184b62b5a4a5c00b0fba5b0c2148e6f11da589c00585d703a607544a59163228a10146428583191d252e2dd87dd2d86615cb1c87650a8a4e94241859113aa18dc38689a524bd23b65e394ef17c510a60058429105216f42dc96390eca23b42a2491d8bce3d3a214c00b0bae1f74b6188290a521d94b138545039e074c0ea81991cde4e9448e842913a2422248ed627030a14a4b1c811d0fba5b0c390828925ae2472214c7990b22140c7ad96270332061429496390fba5b0c361829b08521a8437b86f10df2577ca498dbd05aa475412f91012b96521c78584fb1f0510a62c89627030a14a43b285450fba5b0c36186ad0512293421b84290e1e247678589d1105910a636187dd0d5a589c0c296c318fa10a4c068ecd00f25a3c8fd87bf0c6e3e0c78584f717a510a6b1385292c720b3c4a5910108521e9c856897a885336044e8982308512436144803091db14a42eb86c30fba589c34f84a911da243448e86c30fba2854b4785b929561e9c3d9866b215a1d4248ec31f269a36fa476cdc9023623b2486c70f2c863a3a476ca4b0f562962474c7dd12f1216614492e080172164005931f110b20a489a400b90b2002c066ccf7172a0fa4598400b90b203340058ce519f233dc65e92531999002e0f3800a90b3033400587df10b244c4842816b0bce44bc89a870f0e121bdc38185e309d2079c87b9133110a134c7ca825f08f23d0cb108881909e2202442c10714e52166066800b0bc6079c44288592136401c0d8979a90b3002c06685e303ce221437184d3105223a484b88ed2db6074c0ea8193032e3c747bd955321121284018962110ae2164458890d123a039c387907905420b8418a491d89a6424c23a80f309e21154913891d0a0123b63ef89ab1dae5d7cc068f6d03d2170c37e807707425d32474c88511d25be438781b11e2e179c7a9488596722214b7a885491d320a43cc85e3115222140d881a503c623b40f285e711d21c2455084e92d363a642c891d11e263b5c776825f08f2140c97d81d505c23d1a476cf532db6417a474cf172db6416a442cb29165e) (ReplayFast.packedGroup 6 0x178c387870b09a6293c42480e1045203cc7f98de10482392c23b81cf083e37ac6dd8e0f2601363e120879685c7328465483ed2a9a02cc0cd8309032645441df818501ce4cb42f18f3911522f6c1718d8e9af75c9c3cb4caf8dca47da654c0b31fa132860598cf51216066c981490b8166039c9b9890b07f22212485c8290d86242c9a78e6d0a7e05ec6508ddd160e131a485c6c310523bac1fb87731942242c8c78e670ee2318c2a684c123d61c5a650c829061251e4bbc8e6d2311318e736853f02f639442634c5b82f64b2c2d448598d861f740ca8199093a216439047b998b608542d687b918c5316e6508caf309e32a24eec17b1c8d26166d897090199242e83497788f73613c62d40b381661e2c3dc88172cee22fc03a83ff081e0f5459885d90bc200f66668ce519b232245ed84970a3e00f23dcc0b30bb222fc1ff840f0cb72cc46728cf719123de461f40b381662cc2282c7a921710ed6849905b03463d3a0f3d1990bc502ce00b80b2836b11dc32d890b0a0902ce0da80b30fbe0ed40f386c12332178c37192572eee2674aaa899f2c01079e0da80b3076a039c0f390b923aa57dcb4d80c32df203042f189850e3200a478c892c83cf1d942d085a30f7a1ea40f388470a720b5c240ceb51c350b5e3ef8faa83cf4754afb969b01865be406085e300f222a47288029004e35ecc1941b58166062436187df076a039c2d185a10eca079c16b85e30dc606d4423958d1cf647bc3d6981a836b464c37186c31a6206d4a7297f885af079c3b285a10166062436187df076a175c8cc8529252e589c34f94270f5a19ac3dc8e7b1d65079e2d085a301660ed407387c10f7a1ea416b85e30902079c6988ed6890306243ef8481108e56347ee44818dc60a2c0c486c30fbe34c416382c113ba5a3cbae84e10a1a4b5c041848104ed0b5e1da80e705ad02ce00b80b29e3319844a041ed83da386a059c0b326e64d5275ad1e71be138a6372831f2db134d67f4908703424152696c7810efe34b2059c3b501661b464108bce8167175c1da80e7016647541fc8ed68167589c25392970a5246642d087dd05ae42e469a80b31d690b5eb13869f0d561a5c94b852923321d942d085a30fba1ef43d48e290da23f74b068d8d2ae20b5a714c847135638a42a640b3864e019cac480b32db21c6451f93709a6b19341fb91349857009c90b830695eb0fbca354a7999ca336402c8cbc9073262441c88311a6924a69438c2a876b2cc467c8017076a24a406681d303aa4b0c6d8818915d63c6457a4929876a178c0c2857f1252339466c8cf7172a147c4b187810d72249c492925511f2244c4c085570fce110c678899d260e32f42128495287524a61da85e30b42168c0e981d5030a4b0c49486c30dc629e4644925f14c247bc2708e5092530eb46728cd915d624a21dac19b076a4dce67b8f1987c232221dac19b1912175c0c283b5199a336467b8b950d7209fc3c086d926a654c44c487232f610ed60cd85d703a607540c292c3199a33645ed8aeb076a604269ac7e71a693be63b881052d7251e20dac1051a62297492f81b52df134c6947957096b734c45ad8f1903423be290dc3f707f20ce410e8372a31314fc90d43b5a3120ed29b8c69b0f714db666c8cf919ca33dc60b878128154d5666c8cf919ca322490c940ca69f447c89a423b8eca168c76f83f50f1a08eca52467dabee19f28ded57114b1436e14a833d0409039ea5d95431c0e039c3e187c10e313fc63a7934881cf07240734e51a62239449914f79866a505a7a0c53d099d3bee0758f789bdb09749924d8f99b233e4bea8ce4960f1a5c34f871092e71daca1f49558ee647fc3a187c681cf381c07343dda09e3f8c0d38f4081cf039c0de81c7038605fc98e954300f601e407283090eca25cc5838e510f5a01d498793111dbe1bbc2f18ded130a464c34c975907ba2552583d31d06121e64a57954301ce06f40e180751a2e3a241e783dd02592556575939b12a925ceaa181bd02fe18fe31f8e512622589a4aad0d721ea442480a8f791f251bbeab289548da314a43ee8efb2c19198e25088a08a673ad42e04455b03660ca096d133224a414c88591bd202d039e7038b072a8606f40e394af01ce04b4299986b0612363c3da84550bc614a44b94455838e0c0402981bd11521bbc7f880df28560c1c20f83f303fe11545078a3f2c7d14ceaa181c70602014cab281bd0da2178c3ee86630a651b46aa181c72aca05fc45486ef1fe250ac72386d107f104b60e381bd160e436caa1817f0a7225cc2f1812d1fe24d3c72349738602014cab287dd12e614ca096d5650bc61bbc38b40e7838e06f458390db2a86039c096986b06124d3e6c787a91fb9436e94b8ecf0bc504b60de80e72a86070c0bf812d1ffe0d0c374d145205a44848838a6520c504b698e80170611039ea578b072a8606f40e381c302fe039cc358e5100f20c2409685e30c7f4c8cb13412d8f52363c09686e32d1e345c7dd412d8fe204b41248b3122da18dcb7790091779107e4a09227083d04b6b0386e92e9e13ac852863e81cf52bc58381bd0386039c2f19543263a01ec03c80670612589c3b291990a522f3c34b86ab0952129c2a68fbb29fa0b4c10f82272bfe00c486d812c81cf52bc0de81c70386039a83bc2dd2e2d039e2698ff91f4a3d5c816912120c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57b425449bdafda26244188cf70f7351149ff8c248abb10fc3dc4147abee58bc0ef9833028e15724a1c78122e21ffc36d8bf30a3e4aba485cbb1175a2ea43368b7a915b1e043ff864d131234dc41894708f731dbcaa7477997624ffc5bd476d8d96172222cc4592e3516d6672851f0b6a124424b8d63199912a625484a7071e00c2345c3ef112119f6672928719ed19b63ae95348cc726244188cf1279233da326d28716bd05d63698a9a819f322432680cf02e9196e97192308c9b033c67a8215187d191e0c68d390d0e5f5231fc32f0eb216b63eb868a89bb0634b8340cf802e033a242c4ef11310b8e39f9346819f32241718d491a5e02cc2d68c7319ea100c067863f0c8e12146a2926b131a262447f92a9230e5fac5d885d7063e352436986e509ba34ba323c6e50a5216b467a876518e60cd46a484031a5e1e04059864d068226f4bc18d452562250c36997e917620c7c2eb84dd9a4213744ec80c50466603a31fcc73066a35243c08bfd26e64192171c2e319f112163b285910cc21e3432387ca86831f742c886610f1a1f2c1a085d70a26116a195c23324610b8e19582e31a5a0ffc1f0863f0e465a8cbdb96c686570b8c1ff83e101663c4c1958cf5042a1d543dc8503164a1adc9d586d90bae3142195cf1307fe0f843b2865a85c712143b98f1307c20b8c90c832b19ea1e5c41487550f723aa4753866d0a524a92195d21905c6121478983e10c7e1c8cb51832b152a022c335930707f24724913912721ae448c31887eb18e235644bb432b8eb633c2171c4850ee63c4c17183e10166184c90c866319ea20a43aa87b91d5244a4336852907f20cacc0e957b0c761d42331c7731e260f8432dc3f50cc21e3411987cb071630fc19a876d15c9191e3c686130ee614a44bd85d706b64e942a544859e260f8490c8485233a5dec336463fa33a30fa242c75d182d0b8e1f08f1315d60b8c2428cf5042a2ef40198d570d6e1ac45c08b25231e32b2242c3e1090a18fc5de8bfb233a1b4c3ad97e917f22a545b9463f87c200cc83286b70d620cd4626950118dd12161fa948701162f6c01990650d6235da171c2e3065e0cd460442e3a0ca19b43ae8bb482eb31d467a40b3966202cc17180e78ed65e62059c2e301660c2477580e70c7e05d420784850dc21784bac869905220a5c20f80e32596365c0ef448585c605d4207863f2bda1f6c05983091fb2039c145946b07a61d0c3a6833f21a61b846af980d108d05d60ba83ff0cc6196a0bac63f05c61f6c059830901ce1de41fc81750b52122424286471dae030c79291ba82eb05d40bd867d03bd1de60598cf505c61b0c9b986e10fb63bac2bf963319b2191c143831f303a4b2cadd85a92d8605ec8fa8779048e472490d82d08ef31dec3c893a90c92271a323c6631215190e06191cd25b213143608097098d18fe17187db01663f647758cf501ce15fc0c28ae3081e17645308193032e1b840e985e11af6190c3bc8647052222941858eb7048e0f2c31f83fc8c8f0b8c2f080e701662b8c2078fd903a629840c98d7b0c863bac1848329049218dc5ed46438dc23bacb198309256e4e7c2d4817b0c860a44452870b0e0a236a321c7912cc61b840e78643005e554cb0c88ad290e191a321c791256e090cb2286432e5a363c9d286fd0e12132a6bdc6e11dd6073c67a83091fb20a2c9e392c31b6255346bd82491b1e357c97c95529b1f51e4996929d19623b4c1748381177935ee361857f273e236c3248cd90ef6271e67b87550f3a25a4418945a8c7f32a466c863f1a4235144e38d408c7f18fc6724ca9805e1af411086ad231a12aa571c1d515c52ebe762908e95c70b8c05986630dc2228c3ed83091dd6039c0e9890b2586290cb3183f915c6091c18586992fa604746fa4ae3a73e16a40bd8df49217196c6448bdb080230fa331c5d905c518fe28f87550b62249492a89131302155cbad8ae3175d0b8e59882e30502363a171c63f05c602cc1848fd91dd6039c4858ca90fb21afc2f1866307de0ca42f992852dc1198e07380b305c618fc4858ca9157a178c3b587d906123f647758deb07e60ca406f80e1108e39b429f817b0a720dac1af81411d9e29543a88d7b0cc537ae1ea8cf5063e0fc47324abd8d7e1f647e780bb0582555c04b870f08922af42634ca999520c247ec8eeb1f9e0b041fc820d0651318e35f83091fb2318a6c7c63f01664c4a650c6df0f2d242e31f82e30166039c48586bf1942178c37192cb0b5205ec4234ca192161afc3ec83091fb23284631c0c3239a4efc013802518c6018452785e29943242c3ec8309085e0ae4650967b0bc53286c0689858dc6178a485c829256616a40bd890a8c7f0b8c059863f112220a489a898526e518fe17180b323320c2477580e70c7e3f3c6c78ca907de0fb4650832902f60be40a24d8f85c602cc8cc863f1f9e175c3ee83091fb23bac0738ca9179e328437c92971fba363c18f84131bd5363e3a196270d560fcc194836b02822b146c782049bd71afc18f83f1269a4322654c829217118fe07380b306120b8c8cc85d7305218fc650ceaf108d242e4148ef48c7f05ec31f441f8522601a171c41f033602cc17182812625107e48586bf22de0b8e05983091fb23bac0738ca10fb21dac35f8ca914c2064c0cd83ef07da0f141df91511da2553417183290fe6) (q (ReplayFast.packedGroup 6 0x23e44c08e6f0fce250c6598cb50d7a19ac98388272a5e1c442128c9909e612ca227cc87190a22ec641421f843e113c671989d014e0f8466a843d24aa2604b5287e705cb2e7c1728cfe889f612410fc3e1043e06342278a9b1875113e1f0818d281a613c4b183ff0806249c92a88ff2d4a30e46228b7d0db2125c41397be85cb19acabd421f8b8e332c66b821f25d206d4c0889891062461c1f087630fce2e4c54a8ce6843f06d4c0889891062461c1f08c0707621a043f541b5880630f2063c92919d100ce0198c91006616fc2e380c7180634cc6928d3f09ba063449592ad12ae31fa063c0c719c21e0466984dd24aa263c53d8be2818f34ac5fa8781115a29ea019c5bf0b8e031c01981b51956329c64f8cb51cde250a0dacc87036a326c5e58ca513424944929868f07ce1ac464a8b89181a463c65141b59792613cc138c9c806700cc0da8ce307c2335421e925513025a943f38d090ef61d5431f9377184224fc5cf41b58066171c466403387c200cc8ca81b51a322f9c3aa8285080a25420dac3e10f02613c8d38bec80670f842e38ccb0db206d45f88d29050a10140198d570eaa1ddc40086b70d622e9c56689671a1e349c8c7821e836b2f641f086d90f0229ec4c68285080a26248c3872d133620c46ab87e70f0206d4673421f9846285c6168b79231a4ebc10f876c836b29e451b918f1725031e2df85c70f32113c4488bd11956329c64f86dd092e10f4493925511fe4aa44c08e6f0fce32cc98393a50b223234306844b22e648c4a1184d904aa0b94063899b036922462278c85089e2f242e38890889f171c2278ce307c224f44ff818d09ba470492a89812d4a1f9c5f2818d2f522e7c67f832f152a30824ffc3e1104e31b45fb93210eca167c46984b5255201bc69d493d9a3a2fbc28f818d127a255c62b493d87c223549569255130660643f38d0d2a02348a227c3e10b8e24f466486d913fe113c1f091a717ad27fe5f88b1918b124f64ff8ac1104e1d942cf84b5127a2f62560c3e1153f2744a06493d8db21e041f08285080a469c53d898d1312461c990872d18ce266c755893c95370cd420193f094f32b348d38c1493ff0f844ff4a379976469c5e949ff8f02332c8d38bd493b3311c4f88d029387097ca6542159876085466f49bda71e330a4d0d82d1066516a4a1c43d24aa2604a2d493d98ce31946258929a9fe2a02485d19d1875233697f8d3c915b26249268cd309ba33b2448d23f13124934641843d190d1c8ea9a87230c8d1ee665d936319cd1de66ac96a32d8d18fe28f818d0c7e13723b6c6cf1279183e30589c28b7f00f459840cd883a278a059c31f25866074b6196172392226201ec0b301ce33dc059803d081e0334059803d081e22fc67a87550bc21db42df403d81661784059876d26e600f43aa85bf99ca4d842df403d99ea22fc2f083ff082200f22dfccd9087a33321c7c51f071e4a522aec6c70ab903366d893c7019916c62df897724fe06342d985b10d1a1cbc46645218c1e14844af476d8bb202ca33ec8490482289a331c7430f9116d651b9786816702cc59844598f1226821c7d2552f5502ce0598cf8828f17cc2058e7f071e0832067c497245e10f2059c0cf028e02cc3b6845901661b040a38f13019e0cdc3ef8663019a19f42f982912dc259ec2da467d97b61b6c33e46639e264f1c53683ff0cc6200a326c52b27c11166067819b233202ce0a380cf08b202cc1f696f50ef102ce067814708b202cc19b864d019a1de4b70818519ee33646728cbd2a5225dca22464da78e5c241f583ff081606140dd800115822b2c4e289fe88b3066cb84845907da224222cc0cd0bae33dc66c8cbd199a5f84a224147819e1f7c32686bf08b253a40a385f30522102c73f967b071e08342dac18519b23334a9985b48f0f4a3c28386bf0fbe1dacaab96b905c63e1c4ce967b089242cc51883c1248a18e455f468b8d7e1d8441080752a2a03fa0a3c0cf0c9a116434594e90fa61f7c0598bdb19b2339436d923f131a005c67a96b905c61e1c66684992eee59ec1e281468f0f2e545ed8497248e33c49b298390c921e1a0a3c50719ca48fc4c589130a3e1e0414b8147077a5ae2345c3ef2d711166067868b0f721de460b8cd9172a29e46728cbd0f02147c1f186870db24abc666889d08b11ee632686bf019e0fbc3dc840b2dd51ee6345877997b61b6c53c468b8c9a1afc067819b0d1612a62f982f9081612a4b9c468b819e19342eb868b0f720f543bc47b9833622423bcccd90f025fb44c6889f17b62e5413d97810fa630fc65e8ccd24b627c48c18cf3040e36ba345c0cf03361a2c326c0cf0c9a0ff43dc87790be60be42058e7f2aa60e3c50847798c9a033c3bc8cf71b6224a23dcc64d019e1de448583fd1b6202cc3dc840b2ea654847a181bd01522a7c00047b9819e19343bc890b1b621ee46978bfd0db622b23dcc64d019e1de46d887b88ef33c4c1fe819b2ea636c42eb97ed131220c43bc947119ed193632689bd019e36c44a1892919ed250e361828b08161b9418f933f0c3e5d740c2936c925333643c0894312ee1fac9ff8679125119364de80cf1b622a6c3dc8d2f17fa34dc3c086db0c991ee63dc89d912ed2a6eb7185e293b3250c66c49bd819e066c8cc80cf1b62271c2eb8f131379271e0cd87df0be60be420596c30953) (ReplayFast.packedGroup 6 0x29720cec6db239d063e8d48bb2808703fc3e986e30bae063c02181b50ec21afc410807519ae304c65c8b9114d2272c1ea83f3092a02a466e86d3090a2f5c2f9840b05f222a4424819d09420c34aac95ed0116061466d85b304220a94493448581521aec24a827b2d92488c66d84f3055106d602185d703690aa635e85d4836b19f46708cd7182632e45c883fd0eba24d435b80a907fe16c47a195211909010e2eb82a900ea5aac0da8cd719720f546428bd7092a06344dc80428553175c103cce119ae304c65c89ff0eba1adc49b92870b621b6c64296e317ad063e07f85d70dc61f4c3c0818f0d7e208403a83d5090a0fcc103851f055222742f988a91092067418695590922022c4ad8927124a211444f88b3197e30dc2c68c0e91675c6c3438058913b147c5b88bd311724b7c27989270e224c14324866b151a2f72154c82104261afc1548b8d198209ec5af86db0f0248e44c692a9186e248c11a8649119e481a154c51f00ea0f5441086bf25be249c92a889f0e52101c5be86bb015222e413d88b30551081e03a85d7090a0fcc35f88210dc65e7c1ea8213182a32ec5c98ce90152081c44e8bd910925564795489d84f6460c44e917124d61f8e2038c3c840f081c0458a04890b01d41ea87812d5606d42428a9f19024b7c92a89d10e511d8e3b187e3178d1d8e3c086db234e01646404485990e29e45ec41b5885e1b8c3ec8821232660340709429063e1214c07418f81fe175c0c7816b119a24cc0b581b5268232445ce892b27f20cbc3b141b58f021d744ed95350d72321c0da9418926705ac1fe89f3126630545568c0e93e733149a08b9d015249547a1872907fe5482499c7810eba276ca9a86b91976506405483ff2a423d0a0c7c0ff0bae063c49989c59d96302c1f08c1e926723343c4c789125333b464887e3865e191a3c4c78127fe1d744bb953522e2321c40187c907fe0384961418f8bae5b8c3c4818f07ce305460787e317651e262eb8789119b30546078aad183d1e26b7185d70f11063e9a08963031d1e263c48ced198a1f8c5f14789958224a4571475f990a2b345eb467d9266233230cc1e5299513d617c867c85cb0f6491640ff8bae0b9405a8c2119c62e7c67786e309ea1d8435f882100ea084c1f98619198e126473f80fe8c33147c45c92df09e6249c38893050c9219aca1c8cfe89eb147c3ea8b9f18420f8c685875d23164ddc4be8cc7138a18643c4423b8eca08ec25a42e585362ed45dd8c931842338c1ec832f0dc620841098d05065618342eb955719de331c4f984f5050a1d7c1728be497772ed45dd45ad8b5a56ca5ded017221643dc77d90d881bb0374b2e4bbb9cde342c6498c2119c60cbc2eb8cef031a56cc8e09255076e260490e4bb5ad562ed4554caa91a152ed62eb828b0fbe02d46858c2119c633bc3ae93772cf6331a3cec79d15952ec62358d9a908b21145be4bad96be2f4a5d5cb7d080e2dc2285c0c10a16030a5d4d3a5098e127c8fe807b23992e9e83c904503463cda5c4d07f2e623f7a5c0cfdf20fe06b479e4b7ba5360754a364b79a05e06940d88f0696ef211c1df932c96e7554c25048458f061f545ba8b91171a2e5c196851f0c161d7c42292d496bf331c2038c36964b2e7c5c8805917192c662d28a3a95d7305461e839119d51cb63c0872c95831d749ff953515812b96a9a984f071d2b8e571927317b12b8e9b48bba9597137c0634ac192ee45c451bcc3b24e62f5a3c4cc490f1228da554c3e718412a6e3b287ca946f30842c68cfe818f16fc2e780c692af4af4231438f8eba3072063c38f1a160e3c67080c7071e255a4b1cbe3080e311a499c3e707d22dda1c7c0c700660e3c49989630065285e8d8956a938b540467f438f818e0e3c06389c5199246544ffc3e71825271645d95350eba30424a1c6b92455031e2df89430b7e031cc2449518a2224f636084cc818f16fc01980c70b8e332c0c4893d28e62e4a49ec5bf0b8e24f2063c0c7309216fa063c0c70b7d24a64c48831138a285a063c5c719ae27fc49485c712a24d4c4c488310fce031a4ffc9511252171c66b9353131220c44ff8a17a88a308a4ffd353131220c44e2d50f1975266e18f86e52efd033e3ea86d5019d258e66a8ce3087a49544c093c919fe29b4a398b9e926724cc4cd8b8f19920fa44b1499b892e465436c83e92dbe2e42499d3c72e120ffc2058185133624cc93e499b999227145ea4963a8e2147c3c08aa892af22ec669466d8cda0e3e66a8c21071e338a336d195182219b4664495187ce171c60a49438b8e33b2063cce719ae60e4063493fa8b64ffc616493d92ee45c49a98cd69253171c66548cd98520f8c5d548ad8dd60c1a448c3d52ffe3bb2400d7792a9a42e23e4cc15159a2f623ced63b0b7d1db635f8e788ec709fca31466987b219a2019c5bf2c7600ca396c7770f06317a334c77b0c7d196e8438f45034641520b9c77302e5137e2e685be847f08fc33496f689bb1e0456644b3880a06344e240338b7e1734019444f8eaa1e720b9ca930f91049e0b9812686571e043c28d04806716fc2e78032843f2f6461e8ce9046a196c99040338b7e171c019821f1a16113c64840cf8896183428f929509be033c49380c504f24aa4195830a889f33b46708cd32a66137210fc6e50b8e087c2278cab194e327c21e892724aa))) (q (ReplayFast.packedGroup 6 0x340c3b28a81059248c2195d29926a6333a172c3451d9633546858d0527fe25fc954917324621d94164c64904661b24161c2c912ad082611d8ecb0412338c6708c850eba242a104c043058608ec76583f7018e08241728cd30db24d4c4c6832b198a140c9769124865723fc19542e58f024ffc4bb917126a6200c9108c828413010c161820904763b2c0638cd51a16324c3ae93ff065e25fc4bb88ff236a0b940c283b70d0e09fc5cf982f198e0cae553952285cb14a43b2804319aa466466392f50afe0d0211dc20908160a44021823b05870b0c1728cd719c227fc33642e585ca334c45d8cec85cb1d749ff953512ee595466542c386fe33ba11dc19b138e5d62104c043018e08ec1a2832b05ca3b2c1a3866d27fe08244bb82c322e22fac66a844b1a090d166718ce119ba54749ff42e580860b94104837f15820d121bfcaa90cda342a172c043018e066c19582e504224ffc4bf8977255245c45f58cd518922f940378d0485cb0b947d1898910624ffc1a2ccd313b22f8a172ccd51a1634149ff844b05c908ee11d83f706890d1e6858be309ba3242161c97f12ee23fc8b891b5068e2f9464982c3065e5a221a2cecb08260a966ce91248477010c06385e50bc6066c15285e50cce14a411d42a5854a179496e8443068a4ffc4bf897711fe45c416183478f024d4c3ff86db17a90d166698d0b0db24d4c4c688ff2a46466466242e592fe25dc47f9171288e0b0e66a8be50dba548c8cc8cc6854b338c670946f146d08464b18d0a841333bc1088cec840f32340528ce8837330f461883d9014906de2c181b58eb2224a098c75919da30f4969893e8087178402140dd990e33b44cc8bd8814b147c197818d0b59010e06e804309be17942eb81b5014a5ae42838f870fb20fcc3c38abd18c5029626f804301ba175c0da86e30bca029c0528cb919ae337c5318a6718262e44054813105563b4418480c318263cf41c88c3a82631d643bb85890dc61f6435f876b0afe0f8c05486bb092a0b8cbaf81310a3a148c2a28549084a04bc6e484b71e0223dc47d88b710fa08240db818b830e062cb9e41318afe02a435d8495255e22e443c88f30bce06e4bef84b6814b137c02180dd0bae06d405387810ed602945ba8c15183a303c7478583092a1aec02c80a9124e249492a86830da623e44898729183612dc2ac8425180a2a941bf8c190eae01c2052c4df008603742eb81b5014e1e043e985e5054a081c28f92af12ce0b940528ed11dd63f6418480c30f02147c957892f0bda078c0f085e912ce21e435f87d90dc6134c8b7958d07e60eb416186ad0922256cb6f892524aa1b6c36989130e52156c2ac8131006a0d140548cc30eb224421a2cb7109ea2e62098cf3d06f604c44348187036d04c61bd8131068e191c43442e587c62e6c59287590f420d1451140a58f02147c957892f0bda17a427986bf0fb21b8c26982ab014a068c0d695b32faa21ec49286db07fe244c2ac855708860b941f983ad20be3fd40e991df243e446c42b837b11b21022172c6e31d2641447f2968303a6479409f983300d22dcc0cf420789be010c06e85d7036a029c15286e30bca081c1558ed10612030c5758f3c85871afc1e2841f108e4b2c0bd808285571afc3ec82e32ebe3d4a152c5870b0a160c5448a85198633ac5cd92df0d76016428f83e30152249c34386db1172227cb8d82ab09fa4242103cb93015232ea0dac5e507fa04560b5888481ff51fc7768c0a81bb045421787d901ba1b8c02184df036a1264478923d0bae03fc24c842f0dc648f43ec88f10f020b94152842f0fb223c424c86e3247a1e04172851f255e259c103875924ca1924b5c82c324890b963e48c86840f33ac64782e517c106d608a80dd0086137c0da85d7040e32e46428cd719be304c24a832f07b206343bb91ab2f5a22d2103c781040e0384a1492c309220ffc401939525d1081e1038c15054b302c2598bb2840f081c5ec8bc707b21d8a103c7810db62b346408059190d06d621787d90d861b8c2eb828b2dc60fbc8f7872d092206d466b8cdf14d22f5c54886db030a22d20dac1b5040e3054be68bb2840f160c3ac82070d061b6c5ec8bd3176e0cb403842078eb21ffcb6f898b187a239c44941b599d65f345f0419d8b06262c4c788e7106a49943d285e8822b037402184df0bca20a408a90a1063e175c0ce81b501ff337c07f8c12833b141c94786e3051649a4530890705825fea08ac04309be1794414919301ba1b0c37185d7040e3b7476f81152dfa160c8b1931d100104566838ae519d503fe3bb875e81bb029c021c0ff008603742eb819d022a0fcc6428cd7182601d41eb818d054a338208ac4ad07e601d408a8b75182a302c60f96a524aa490a08ac16b12524ffc3ae89772a6a45c45c98a6f190e4a6408a87b919d106762eb86c10932358c345819d19ae304c5608ce0833b1e0436084991ac61a2c0b5848516ea307c0ce8bb2890b1e043e9821117c633b436d851f247e262c623858d2a0233f2108c78127fe1d744bb953522e25f3c5ec40dd808603fc10885d701ba06d466b8c13190a338499d818d054b1c74a0542118dc612643ec882100ea10bc16190a0836b06d460a8c0b183e0f8439141b59d961e2206ec6c10a0e4a3c37187df051649a4530890701ba2a4405c82c11416495c92295b9027e) (q (ReplayFast.packedGroup 6 0x357a0cec4c50a8d063e32c968a82671b94b744131837a072457a40dd80ce4b32064c1a71fe9031eb8c920c80e3147c61a406f833612a2031c3a72bf1010e06380432c7600f2021c04300c633240638071103201bc2ec840f2536335c6b28959172233743a186d52aae32e427b86bb01524a4c91188f304f249fc10583d280df010c0318cc91826031c03888190d7e1f643b592252aae1fe466b83f300de10bc5eb96770f2206da038c063018e01c400b8cde80e301c40318ce300863324c168989249a262c473877718261d64063876b019253a4b5c8cd707aa0fbc24b85af17221474397917f275e336a064c0c700e2018c6718043199260b44c688f90d7e32e49498b9107de45ba038c06319c61e6410a8c8480df5124a1f8c8507aa0cbc16440638f3a01c406380dd00c6063c60a843d124e249449592a912264ab4064878b102e59dc5d98213183601bc60240c9983a214460d879112b2103c60586bf10321fe4b3b8c0507aa5f62031c0dd0f3a01c4063818f00c6205caab856b0f16205cb3b88bf00ea084c1ff83d5019210f449592ad2cca0d0464640c9843e321a031c18f01ba1e7403880c70ed6018c20780c910323594a2481310a3e10f44928913026621444818cc2826733045cc84f71171032606e819d018d018e0c780dd0f3a01c4063819d0fb21afc40c87f907aa0fcc2178345068e160c3bd8759040e06e43c892b707220cb4b3b83ff00c61f5428f843d0cd22494362889b1915018e3ac877b0b0629ac6438a6f19762f643eb849309ee1b744b688d311a2235447f88b711ce148441a84d909b60d441a983330f4617ac22280e90192096c0998062868f323c6758d01065e147c0c692b707fe21321a2c62f068206dc10f89030cd2330a0dbc4110165067640c9556831f176406ec1b70f3a01c406380dd18423074c1685831312194c9268c0f087a3054a748c0b184228343b596b9233222441f981850b6a063a06ec0c701ba1dac1a29793014e031c1f9842f074e0f54294876b0f3a01c402186d90f021ffc4c49187033a46649d19787032a30cc1a3837f095e323c8578c8a86ff2f848578bdc868f46640c2842f2f0e12741ea87d9068e292464686df21464c6c42c4347959a0cbc1db8bdf04f229da0cec7810db21ffc4c78835033a0dfc2578c8f068e32021bfc7810db21ffc4c7883517a60d1c5f0419d8f021b643ff86e5063e0dfc647875903390dfe3c086d90ffe263c41a8989230e263447c876b06fe45f44de437f8afe160c2a28cc3188a109427b92290d0259d21a3c58322f90d1606e8071068a33bc684866919250d1606e80710db21e043ff8989249a10f49744341a152321a109c8210dbe084a0dbc017018d037606380710f3a03741a080a726a6262c4c488e7249a10f467581b718790d060cd94e90662029c9a9898b11ce0cac66181b7186d0cae9a9898f106a263447c917d2526160c5cd40dd8f3a1794063804301ba178a098ccbb1726261c67440dd83361b42052cff5212e06b47a94071808630440988cd10ef61d641958ccb00e2320c76d80a480e3031c021832b199630440988cd10eb203742078819256e555c6678cb70c1a01c41968c388657176406e413181ba010c60880c70f16205cb3b8bd50bb2332caab8cb725be24ac956856b19063b6c09840dd808630443ce8cd50f020374665851f065633443ac8583255e259c94f87a08657010c06e8ccb0a3e33543c080c70ec22084aab8cb725be249492a8913131e2a1c19540dd818e0374104c76b179e1fdc0cd83a681bb1e7402180dd19a2160c063876b2f2614a410483f3253e53a45c785e5196e5e840548f531da217ba104ccd507de4e2206ec821018f037460980dd183e010c063834501ba0824506834718361e142258341182a10f46b392550b06260460e93c90eca25c460c4347868a037410485d9182a10f492a8981279230641a38c1d26b660e46074347941a294a1a2c04301ba3042172d2650b3a25a433f96b4859306348ee92b92f510376021820901ba3324670875d07ce0b2466f945b12fa25dc45b88e724fe0d0466b956b252a47740c2851d0e5e3214207975d0e7630ec44983910afe25241a942c981ba33841f3804314d20824664834119ae22fc529840f0822336c642860f17ad04c614293da81bb037402180c70592082409883f71d9632441728d070ef618fcb5f42e5917e206c2ec81d527f24152098c5d919da10f4492891311ce15ac683875910a239349328d030886192437340dd87ce010c06382c904124ffc4bb927f087a0b9406e81310683176410440dd8bb222fc1ff841101b90b961648043018e4ffc4bb927f087a0f9c104840f0bb222fc098cceb0b0604c2164c04319a6010c10493ff12ee49fc2ec8ccb0a3e256c33f868908b230e2104c2091826082460f820900860b246108c1103ae4d4c60a898910624f2460c950127450b2602180c7041230846088c0f26a61adc4c68989131e23e44188835235e51140d891ac84170614ab5406380c620ec4a6882b0416195211dc4f72a1108261048043014e08ec6648ce119be27fc4d0423b8412029c02180c70476334c68393530eb2160c4c588e71126311a11dc75d27fe25f44bb88e722e24d4c6688583112630e2104c0430476082476583f7068a0b94195898d13124aa441893ff19a6) (ReplayFast.packedGroup 6 0x1f642a883ff24fa2624926956b030e052c43788b106a20fcc20583bb00b656342af405b908e3724341815f0086154493e8989249a55ac0c3814b10da4a54291872f0e4e14744c588b7131a23fc0248497249e1b6412e812f157e1e542ba835500b612dc0c583b5100e13640fa87091df611ac236824b21cd0d560af8049294e4a2c1aa8a0886a30a6c198919f062507a601b882503d2040c0f98177008652bcc2941e9806e1cac3f787d9008607a41a8809329421d7c1f99663032662242af98528ebf528404987ef0fb210bc855855f29790d460f480430bba00dc39587ef10421f641bf835107e657dc3af91b730a51d7e1dd80610d93157c9f3435186620e8c5c480a70b0a0d420f4c72b006e07a48f2811d00ee45420f4c043006e1cac1bf81e91b9217743f787d903be57dcb0b91f7085e0ae4372872d098a42520f4cdc90bba1fbc41083a30fb207743af83f30a1607a420583bd07761d8c08386c9242247323b1cdc90ec614fc8d947638a4e372c256857b157e15143ca8249121e12847c185b512120cbe7c1832f09411d7e3f786bf0fb20cc421784130dca5b0cb00872d212a1d4e25e970c8e5b159473d472b850200de02185d3006d1c8e71f900920211c7688590f71f2a3d0c12e8ad2806f00dc1bf80430b96177441489390dbb1e3caa691df0a4e1d9470185450f961984907439192720474aa68c970a4e1d941c885448dab011c36a8e71010e3ca47a5861b1ea91b5685d91430c3644da368d8590ed22e5a362cf8921fe441470b90a68c7f2b4c7c7459b808e18fc89689648a273e2487f9105214e27e470b432fa92a3e7c2f3902721ca3bec88d41b7a73a5cec1254163820e245a01bc04306fe172c414878f0bba166c19783fd0b2e1b0c01b81c70392070cab795ad1ba25d74af681712e9a1d343a783f50de215f49a191ee806f010c1bf85cb1052166c197859707fa177436882c70d8a37240ec81db0aee5bc4961975d0b2248d40b187bf0a263b9401b86f7036e56220b1c79902c61c24ba646d187fa0a2c36180430f1e211c16986b32eba3ffc39d807d02f21f2c33594988d8b0dfc02185cb10520cbc2cb85dd0d8a1acc49c46c98dee044c261872a86831edc50583410ade1642362d7f303be585c10691f68d671f7c1dd878f0a4e1d942a282e30a750cbe3cc80430b961f7c2a8975329c61acc0e481c32ade3744a35824302d60cba359c0430f1e177476b89ab23ee37240ef87cf2c1a01f40bc824309423ebc2d881a5177916c62d8904a8b370fdc4e2804321ee414c2cd85cb038e07246e88f95224a37b4885459b87ee271482980430aa23b5c4d590851b92405c8f6886f11620fdc4e290851d2a3a5c1bf80430b961774414878f2c1a166c0bc910b30f20d2c14d868714251a2e8b69703218609749928e71010e3c42344d10b209606ac79e44cd8d821f7c24f829725c112ce37f84cd14320f4a01bc9ab07aa5bc48db803709651a1e37b92d88d07400c78081a31ff91a061bd879b2c4919f667a8cfb182d167605385690eee1e0c2ce46678cfa199c78a435195d615a40c68351181519f60d281b11e1119b6ab795ad02063b54c0646699b3a0f62333c1ab20611956293857c87b344241ec90f48ca70c04c0e95f68b1305b40b0858913ca403a323c7df2e890e366d5838c8c7f0b8497d452182be1482307c2b9059a1ab22f9c7610f1e165c55f45efadc20a4418088ad18c117ae2648e3323ae17aa10fcf43043e414a2f5c4c914223b0a2eacd9d22d916d68ae847722c116c67fe8f75208a3bec82045ad976e4de45f045618746156c31b85608b3b1dfc63b45878ad216163bb91a08ad32bac0538a17068915868048bb68ab743ec7cc910f20363bec86e455788ce11ac8a6452186f61aca1d0c153074113f682b84f5a112068c7a344dfa0be11167a981a3212d059e49c8042806f346c7e684dd212e3f040b381df0aee3f348e8803682c7346cb788b8904ba3f3407c81630aa2077c2bb91d1096e111401bcf9f05c200dc26ec5e71fea068482f4037a11e3f0484b8041006e5a72222c163088a259497380371fe9136e36686cb2db512de23a846922ad12ce180863717fa2fa45f9919517fd11160b18dcb20fe3f048499079212e3dec12e803708ea1112257c0610abd12a62b4856089433dec838900320fe3bec83c43e7806e00e47db4231846208bc03c802723990e361c6934b02c23e9a0b2c16507ce456c2399148888b011c613416588ea11120b1c1631aa20592242c24b0492009c03c80e288e3320c66880d7187105960b2907c88b32b9c169416582ca05a47df444588de11dc8a74409a90e485445243e788e211e48a543e38092011c7b243dda106413c0d08fe28767311c61e8c39232a31221a5cc17243233e46668ce5076632221a4c34b1f920d247ed43d99f26405477d90d68767125c1d941f983f242f21ebcbab173d0ede18081032c5e4efc61543a79b3a0f721c8c5970a4e1e3c701819714710dfe2ef804286a7436489282e91f290d46647839118610d1e6618391186d0d1694f8cd086834fb44f495488667554c451432fa02e43643a9910a80e30cd403842c98a5215220dbd7f3036d087e0d38fe6842b396c0bb920d0e2d081e88a91172022446c7c791130aaa135447541b982ee4dea0dbc3f707fa5d74af6874d067e)))) (q (q (ReplayFast.packedGroup 6 0x174c2ef80ff0b5b06142ced2e9014e11c42c28a1681ff00dc259811501fe34d2259c115006e46fc02185dd0ba6177c1e18b7b00ca12cc0ea91a48967029c2c294e30cb608bc5bc86670197032c2b481a520dd0f0e08a803700c503fe4b980fe876754ec1e541158086172c01b804326660f0c1d981c9037a0454aa184b325025d72259c043006e177c2ee85d309650ece02180370bbe17742e981150b3a447c1d9459d8a1611bc2b0877122190f0e08a9599008600dc2ef85dd0ba616b42ce83d50785167602180370bbe17742e9811522420ecc0b59021063e16722d6c3f7138a22122cec5dd0ba606140ea819703261674aa986df08ad12ce1fb84b2822b010c2e581148b0f0a2c9df4561a3e64202285d081035e3f8227dc3011b39045601b804326660452259c9c507664432229d617214232bc9724115822a010c2ef845288df4cd4840445380860f5401b85d30bba0f0e89083b3814e0d1457591951a0e60d41d94115822a00dc0de81c703920f0c4e2946b02d50f0e88690f920aa3e5c6f69128822b010c2ef81150d860a6c01b80430bbe174c2ee83c3138a36c455496cb0b0a114ca358185039e074c2b48409210244447c8901321e6435407a81e31af1114e01b81d520410f0e01b80430aa2421c88690f930f222bc43583c322522a2c80c8dc9039e34d21e1c1db03aa40648f690548367180477e8f1f03663f0a1c8cf5103462d721bfcff920c606a489a43718492092c03e8bcc86ab1f642a08da10e590d468838fa51eae2b4c8a2434f9f3643f486682e91f150d2e56c8aaf13422b721a0c6bf0e321c4c37198290a36120c5224331a17643ec14f8f4685b3194c8fb425b8d165bba0c5c18b048507b634c931883d33ba47978eff1df63cea0c5c665049504b681690eb2242441c77d8fa4815b068c7a94065aaae142a01bc037008601940c5812d037a07a46fa81ed015a074c1d19385104201a41fb83fd0326065c1e183c525860aec1a041ed831607a402185cb025a06f45c081850bba174c01b870b06fe07b42b287e50b2e59642ce41ed831607a402185cb025a06f45c08df5039e06142ee85d3006e1c2c1bf818303da1e3c54d41ed815a1c2c37c88290fde1674309879508a6297cba39659255649dc9cd856e83d300dc387818b0086172c09681bd0bba074c07981cf030a01942e987050e161be41bf91df0dba479408e954d1052149c3b5909500fe01f403480770fb245bcc4997d307de0f0c1e29181065215bc185879525de383c2ce907f2022445c79e911b222a16d401a85e713f504b60c580650086172c01b870b06fe07b44239543159204b4c2981e8825b00dc382916f0086172c0c581ed108e00dc56481c32a860194385837f10521e64ba6975d138a04b20f6c18b00ca010c2ee85cb006e1c14385870f0df20dfc6e495991dae5fcc0ef81ed04b63ffc0bc81e884b7026c0568dc90e0a1c2c37c87ef04b60fccaf683d32d3e1d0c3a790d3246e09f62be83710a89096e18f842f269907b6056903909664d3418f83f283d320a41fb85972e9a5d720c5c065008617742e5803706fe04140a6818b04e20e84a6081df23be38f42e581e88317010c01b85cb0316550c08281f302ee614c0c580430b9600dc08281f302ee0dfc0f4c9391051062e01b818b1df2062c3ec8037008617740a680650e0a1be40ef8dc9135607b4ad3418b806e010c2ee814d00ca172c2e9837f10520e4401b87050e161be402191b703be1cd499c8dc92b4e26aa0a6c8ef23ed046601d8039217d01960ea80370392019408c938502f2211a08cc0370e1e07240ee806501e6076c0ea83ff008617742e9870b06fe1544b808ed7108e02b40a688210fde2bac0538345092e1a0c1da927d02be262492692950b66147408c814b10da062c23785b5003e44620c5d70102be012476b94a70316393c7078f2905b23e020c5d7010f2a15d48e38a7f25160d3c1308ff6829b172cc0283f70b2e1aca032c1d5006e07240a683a3270a20840bc80651355053601b87050e1e1be40a680ad2b4e3f3c00f84251e4905360ed81d5006e072402185dd0b961c141bf916f300a165c08287050e161be499c87352e9a1124b0082b3063e0f44ae7411f84b6186a02dd291224900de02185d303d200dc41083a3104a1afc1bf805b2ade06f40e381c9038645bc08f96ef22da430cb81818b05c217bc2d6411f806e209402d817703e603940a2811f00860dfc35f882103d255bc0de81c7039245bc3f781c307461f640c583310bde0f4c4c9952b0d4a36242d885610ab6157c2b7911b20223cf488a81611c7e00d40a6418b87460fcc9619061030f36742ad405b808617740f4803710420e8c1bf805b030a061c5c08587014d061e02d81d503a600dc35f81e922de0dfc02185dd039e061c1f983c525820f0c0c287ef10421f648f2954d0a4e01f455f87750f2a09241d185690c6e156c8088e3f176d061e35f916f104220943ec842f07de4b0c0c38d9d2659061e45183a323ca0474aa6807d2fa6090c37b832f0695016e02185dd03d200dc41083a3104a0dfc2a88847174e5c046e4825d15d6029c1a286830db2125c964815f00b6077c27e8585018a0decbda8569145230fc4c6818704fa13ec962405b90420e8cb8088471b921a0c0af80430bba0d141bf80a704ba1afc8b787ef07aa) (q (ReplayFast.packedGroup 6 0x296a093ca0f0a9103267a980c920bd03d601b83f1000620a437086c30ee60fac4048e850fb6601414d80f505820b1c15c81630c1e5804b478131024e0d941af8ee702421d4421085df0bc200f4bf985610956050c05c85eb20e62b1c232816d03b252546c4857b02323d6cabe926701f2424a0b6d12d292a36247cf811923a255f49929036824f00dc1f8800310521b8440480f505721f6c307813105821b0c0b1968f2c021dcc1f58e85300a177c2f0856102da0d5c3a88421095602e409381df05b228040ce416d87d60fc44318f668263476c2dc91bc81eb00dc1f8800310521b84361877307d6202474287db300a211c1b2835f06d63b9cb8080f505a61ab4385870f063e177c2f0803d2fe64d346de81430a7603cc130926d15ee123c8b383b509be3e7c317816d0bce1e6c023932f0cad03d601b83f1000620a43ed877310121b8436183eb1d0a211c1af8751300a0a2414697f3141d000e01b83eb07e21d7c00194af02065e3c0f9817725023d9a001c0370ebe0b0416682b900060b1c1f5829b0ee60d0c07a83650bb2177c64b803d0262441c862909b1b12451400486e903b23e92004c0e905c20022098c7db102620440b187ee81eb1f6c01b87731dea17642ef9737007a527c3f2880f1ce5010e0c08eeb0751000e01b875f05820d0c00181bd2f1e070c0e486e8800700dc3af82c705820fac14d87730686010c1b2835f07e63b7c18785510ade157c883909b224243146c4906322b2458c01c846b026203d40b48003228a4d5c0534131a2b2458c235909b03b607746dd857b205a045c09895e28f4b418c8ac9163176240b2187c29b006e0fac3af82c1058e0b3415c804306ca0fcc76f87a50bc6134c27691071f4a36248d19145220e3e946c4919f061d1e9601e80370ee6175c29998571a964eb2299c539061214ca1f9c03700860d943af82c70f49010e77a81cf03a607543af8093058e0b0414d83f30fee178c2a880428fef1d7c16080371dea074c15c81d52582073c16687dd0b76174c3b186df0fee0ce41ab824b02591fde3b9982a8fcb51e487487b98612615a3afc75f006e1f9415d87b9241a2b240e4817706e61d0c98747ef9dce615a3e4c11d0f911f963af80370f7206f4ab781c3038e072471692b7216a0d94124812c8f7342e401b87b92ef11f263ed86e10d8639f23dcc36b2c061e9614d83430f491d7e3af87b90f911f5e6ce8f488f9342e49068177216904a63a481292fa51ee601b81bd0ebe0aec14d83432ef2580c3d2c1d5039e1e8e89090c5205a426c8a2878782ba05223b1c7dd23c11d7e01b875f0ec61e1c85a47898a86152a3c3c6c306d64c3410a4763a1721d7e01b81d303aa4b0c1f587539b3a4512397c01f084a5b6cb768f248e5b1bc437e96008e571b8497247278e86434a36ec7172db21b04b6d46cd8fbe5bb4874828b09851ace6a38d430c96373a345c6bd2a9d19f60af816d2001199e9658d968ccb1b8c35684e10e2d196e98d87208c7b20a430dd153226918064cb930b1d8117beac98e1a8b67138496b45ad939a3bba2c5c6f10dfa191a2c2c2e1196115f6013801d004a0a3452745698d861b84b7e81072b61158630796010ea5142e86f905d203913e6404880b1d09139e38c94d30e2d062e0ff818a810f39c499280871e1d12ce2c5831725f622ac42785571e9a50547ce44af8ed612bcc29427785f609da237cd170c7260ca229c07900fa571a0cec06103390fce8c990a101790f0e38e912487231e6ca27435589ce4b621a3ce5f1b0a39dc7228efb1b8d0d166bf819700610d063bb94890f4108c61c088e48367150416b41678a4e555cbee834080cb527cb9b4037806e06cc03291df02cd010e7fc8fa5213645148169107218a25ac63e82e1008506ce1d180648087095ca64886e806f010c2e580651ba2010c03280371dea0e8c0bc9577054d04c60f281e32edd04568248fdb03524422089c585014d019602185cb006e045499980650392070c0e381bd0bba0f0c09881b3022508361c090d4836757b406e95ad2ade0424aa18329083e1afc37296e1041a0c2ca1387430e9e18f42be4113aade57b42f78243025902b6053847125d21614bda8989131e493441a8fd123ba46b4aab8c8080cb019402185dd0b96174c2ef8115006e029c2c280ad030a018c5bd968d07e502b602185df014e161403285dd0b96174c08a803700c62dec1188fc70366372433e83450ad21afc36c97b5131a1fe4aab876b11fe02b40ef80c5068d02b602180371f8e372408a835502262dec2ee85d30fb207741de83bb081615bcb8c8145268a1c1c7be8391015908c6aab96f880cb00dc08a83c316f6010c03285dd0b96174c2ef80a70b0a08c40c283f388a60fccaab867d172a13e465e44538ad215821f9c185014e16141aa91e52aae19642b48b26868f4cdc1a38c0e846300dc03290b8836742040d9904c8227044cad541b383463cfa07fc40b01970a449604065822a00dc0658b7b00ca555cb6d4065806e04540658b7b00ca3bd2065c0430bba174c2ef85ad006e3bd40218037022a372406583f3057210bc36685dd0b96177c3ec845303be104c372957b25ca5fdcb6c40cb822a00dc8df80430bba174c2ef84b3036603fc5bd80a70462161406581850ad2142c88640cb814e16147dc846f019634d207fc0430bba) (ReplayFast.packedGroup 6 0x3f42003c7f107da12bc1ab94a102521be4003404183a60102095c003006e1dcc1fc88291012464207ad83308de58c468b4041806e05941f681750fe21dcc27c812b0006010404987712db6598cb7680670612073c2a4854527c20d941af811d0a7612f4018803d065e07fc53b8796808300dc0b283ed02ea1fc43b984f90256000c1ea8343008215142a4836506be0dac08e853b028600f407a819d19421d8cbe9419d839e1dcc27c86a12fa6175c9d2819d0e160bbc4bc419d8d4204e60878715090e0cba07ac1cf03aa13e437b870f0e12120cb4197d30ec618a42eb827900420a6416d830100a6196c2bd813901e90086241802f004247144708440827311c405386d92d6632141958c8081eb36d407a8db5027211ac87741399c320c3c1ca88c3109e12aa07ad0fb01ea443a020c03702ca0fb40ba87f10ee613e409580031dd60c247ec804106be04747ee814313ba14fc3178ddd19425a0cbe98d71112e1d8c1478328808307547ec83091dd6073c01b877309f204ac1a18cb1265a011c55185a902b206045c080070e161c3c37c83291bc203cc7f9968305b6098423b8041033e178c08884d301a23854429885f10d604e42d6404185b6011c0ca85d70ec636b41478baf1cc2010411588531c962312095c12b0b762614be94007800e2e020b2c1751052178401e81cf00060fe401b8809135216ec28e83371e1a0f543b9852b033a0d941b58fdd0a7624640b296db2dda12b4360912d175214dc341820706f6409a0b2c03d10521b841fc83c51e1a0f540b284ad0d82132438787090a1e36d407f88db1b021b440f186830d8a1b547d0416595ee0f144f1857b0b164b5c35681651c1e03cc8968f9f0e0a144c368859b08d506760ba88290dc2000c1fc83c506965b6cb31830903390d2e00183f9006e05d44148809135214ac2f0803d039e16ec37083c506960d541b186668d071a0c2c18cd71992338492c8b908d07341c6688ceb24b22e6a333ccb10a8e4e945d786670d824b8425c8ff309aa3b4c05285e70aaa29d2333c9e324f64e945d789e32b523b4c05286ad1fe6179c2aa870509aa61645d1435580060d541fc4537988e30f461c925916f90d565bb854717024e945d78ed3014a0dec2aa8c3a8697000c1fc803702ea20a440489a9039e0f1419b8f0d1dd60c2429b96330dc21dcc1b98b8115660c2c194800682eb000c0ba95f706950a7e1fc8fbb066e5b847ac417582ea00dc3b9829f03b60d548db85790ae21d441af928086ab0d5414f459d80ee055a1aac1752ab63bd214fc34b053e17742ce8175000600dc3b995570a4e0fe44d485650aea154484a8d4b30ae1e9214fc59d02ea077c0018667069616740ba8003006e4664aab83f9066e3bd414f83548ccf103caab83f88b3b05d40ef8003006e167420784db07f116760ba81df000600dc2ce866707da3bd41af90b901823f3c0618027012a01e4a9c824708261b94182466783be0fe419b909b21725e2c7e786e88b3b000c1a580c32d36195a26dc7732f31105e436841689a3134443294cc86a30d7ca1e434ba17205d601b81850cce177c2ee85d302ea0fb42ce41758cce00dc26d835f03aa174c2ee85df039e074c3b9855f00060fe40cb811d06d60d7c1b283430d060fe41e283d50ee650f4a9c90950eea10940ba98572dda0d420bad18d19ea0d2c0ba86b286a312e437987071cfe36041a8434ba31a33d41a586b31a2a1ffc102898d107208cc9548d452f663502341d6db0f45199e26d803706d60d941a181cf03aa199c2ec868307da555c64b87a28d07199c0ea803709b6073c1b5836500061dcc1a186828fef44f42f391408d070fe401e86830f4641a4c2b86e1261e1b043a08647097215123d1d1451eae448481687a306f602a461b46678cce1fbe01b87e58ee61afc3f9466783a6075401b84db039e0dac1b2800306860fe40cd85e309a61a0c86291451f4a3d5c84d91210cce40b23dccc3909ee30da3afd48f06e51b266d787968d07598cb76865689b7000c01b877309b60fe419b97792cc65bb4364865689b71fcc26d977889fb077cafb814886ab00f42f1835530ad0a7e01b87730a7214fc317855f13ba465c86785e282932e9cb8084fd0d06057c53290371e2240ec14f81488e031a7c34b8c5a8deb1bd438046e9a17204b406180c12d3601e432b80272a72091a106d00b06f6083233ec37b2059199eb10920b2bd1195e3dc803c8c8b1af4900463f84c2094c12c909e8c5f157c73645eb82f6391c6ee86448ac31a8434c8c5a89573cdc43b8f8888d7362431f8f3c81eb0aec187400799624cb479c82e101ea09740038e7088431aacb1343f38d521dcc1b989d70ea10fc60d18f30862f52c4779829883171a640c5430f84ba0c5c9788394857705a433e416d8ace199a07acf3904ba4cb46da8317115e21ac4e68ed2800700dc1f88003300a20a437086c30fb6202407a95ad038e17642ef85e1258605b435691f505761b0c3ed86e10d5a55bcad680dd07d60fc416081632f1e57d42b0932302ee4f7433b921b2c890aee1f886c310520aec1b5959905a50aeea5d80dd061e127c24d8a3f07e60aec564837287e71dcc44c821d024d0c3ea5d92c32ade56b40c7830f05762b249408372861f2264991821d044e591433b416da97603743b98289051a049c098c77306be))) (q (ReplayFast.packedGroup 6 0xc00d882907da02d434d86a5002a225c420802b0606021e4e88ea080571a6c35281dd0471005601b8003003620a41f6842f016a1d14384802b000600dc00d882907da1c24020869b0d4a1d14309861703ba104c18280151db2091c171824d00f200344cf8eeb2b9a1774c1484ad261501060208e0502be36da020c15d02d23702015c2e30043003400f803b0d361a943098617133e57349518021060e36044e8824b1cea39747048d831c8605a45704021803e109435186932bee13a4267810080371a6c34983d50e261c5c17e9899000f368408980b50c22184c6ec8e871cae0df46228c43188e31043aa86d31b7d000e0018021000e006c2ef8041105200acaa1959930a500ae01b80070036177c020882907da000c0e181c7039255bc9f195ad0056040c4f583b702ee03640c3402b800e006c2ef8041105200dc1f681bd0386071c0e4956f27c6096c1af81772a7200ac3729382805700ac0c34041800e07240de8003006e1dcc020810328ce4efc3608fc4808300dc0018007037a006c2ef85dd0ba655bc0f0804102120ca4ba880ad07f10106003801b0ba617742ef81c9038e06f40f08003006e01041af8e5b03da3eec1e980ac8083010437781ed1f760fb43eb404181ba042c7038167297a034a00dc0072976071cab795ad01ba06f400180370ee64f8c00d8109241a0ca40ac817723765d441fc808710321c2c3878041006e0b6c269977701be430c0648fb1008e03b48ae80d110a6026c3b98ea50442049a04dce4b1c1e20fa043c007037a000c00d81092ade0ca401b97510fca0fe200dc0070392071cab795ad01ba06f400180370ee603d41af8e5b0136006c404881901621d4200dc0370006001c0de80dd2b5a55bc0e381c901ea396c04d817703e60dac1af882907da1fc400d86e5060208f49c180d5112e18ec098401bab5a0374ab781772bea396ca5d81bd006e1dcc00d85e308425d8c043820522bd021e12482430dbe14d401790ad2759006e0bb81f301ca56b406e956f2bea396c9f1803d297607240e381c3037a175c37188970036156c31b85b113a233bc0c68bd080374f8c04385891b12092431d91d90a76367489c91370036265a04dc1772bea0dac1af86ef03da1c649888fbb14ee028cbeb809b0f2e081409840f5800e55bc9f181c901ba06f4001803701ea1784087880910320fe47dd8337052e0fca087c6e12ade4f8ca5d95ad0ee64adc987809b0e861d040c783730f1260ea07ac007037a000c07a810328ce4efcb3d91d50bc503d6ab793e30392071c0de825a808301042f1402b8492090c015965081b3521c7798242810f3624043913e81371b8427340879f42021c88140418a524f5c16440078006001c010c7d9259d001e001803702ea001c01095f70082026c4048351108d034e3b983f91f760cdc298409b8082000c01095f7009e001c0ba80370ee60d0c41487f1108e0d941af836b0abe07740ec85dd02921be49da809b269a081435680db0ee6050420d9094808305d4020880d00060084afb8007006e0d0c423836506d607642f088191f76026c27e40b1a6920fe2020c003004257dc0038175006e20a41f6884706ca0d7c1b580372bee211c0ec81dd007a5c041a181410082178c5d284e901b202c438583291dd644b46de89e50f36137a058c03706860522020d5f7009e2b142108205276a0522010c04102ea00dc3b9852700420cdc1f689df1051008601b8041000e05d4001877307f21fc401080b10d0e1124069835f0abe50f4a9c90950af2077c20991bb0dca01e4baf890f0e29034ec2984af236e158c19c833b082646ec37280672ebe580439040b18a4e1dcc40589df2ebe580419c833b06be218c2199765239900860ba800307f21fc401b80410a4e15440038773108e0d941af836b2e02157c2b7943d2a72277c2bc82bb1b760084385870f01e6077c8e3863f1fa20ed425b8dbd09be29fc1c84021806e1dcc84a88470282050c1a185dd03be104c3728fd102721b943848629016212e498f92d700420bec39085b10942068c3378a828163120c220851b005e01e41239701174e09746da8dbb057616c453f80b10942068c6d382aa8083001c0ba803700820cdc1f698051052202479389a8808305d400183f90fe2001c01b87730082202c4049771024a034cb00859d2399034e0ba8041000e5dc4aad8846808305d400183f90fe2001c01b80410d0e2af48ea85e318c61b8c698975f2c02126492e967b3002473451f80f50a7649e40fd875e8083001c4238fef000e05d400183f9006e211c1b297010282050c1b5835f007a1fc43b981db008215ec069870b0e1e18a46de80f304c2043c2f184d31f3e0ed426f85b50bce3c144408f1c821f4664b1393ad0842583c036807b01022b14b95832881a7076c01b8847028600f43b981290bc6134c371812b065e0ed426f810f112e09a42f3848713fa034a095d7770dc6134c2bd97010e1216cc271850d0a1218a46dd812b0e8215148568021004600a414c8277010504ae5d3825d0a76467c57b84b2825346642949627275a1d4434f84a70d9242b2020ceeb06123f742d480410df20ca417a85eb0f2d010696587010dc6279a003c1d3008205d401b87730a4e04ac1f687f109f207540e785d31146001c1b2835f023a157ca9c97d30dee1be4372824b065e) (q (ReplayFast.packedGroup 6 0x55c00f86130c2a04d42cb894100c200540048ebf08ce56341b5836500760034ae6804100ba1ef43878ed9049e02b441d88df085902b600f842530d101760308135001256341b280410c2618542cb89412b9a003400f80151d7e119c1b583430f321cfc7ea870d1b12007c01d883d11960e6c72c8e2b24cd002609a8061002a165c30986151282007c083805d2a9a3904aba82170246580c3b8947926a20d0c029829b07d6003402084ad01aa325c4cb85031c22361c7188e6300123a7202ec1351dba1ef4030817b002a122405885970c2618544a080370282017440d803d25464a5c083801f0076178c05685070e1e020c734969b049a0a6c70d91d12af9005609a85970c26185409a894100c2007c21280f51d5a1e64352874d021e1f0401b8113002a0ecc1b78d5d039e39040ea95cd148647246e288bf13a202d200ac01f084a00dc1a181350f82018407a8ead0f3200ec1b58481002a39040ea800d2b9a01045218e39107a3afc465899707362da2089c0610202044c092cddb1c35040600f8425023a0402089c6930d3603d409a80610e2a007c212873f0e6e43c47e7410f81ea1a6c349871082033c9490940f5826a1ef476e40df84de0dba06ac0d51c5e396206ac25704a2389a069c5e50b9600ca058c7450b3e0b8a042c003010a001c0e785df2ab626aa042c007039e000c01b87732f2620a48104007800e021405880030dc21f6c2f085df007a034c360960101aa55540a682b313565dc40b19289208e615a06ac007010a00dc00180b10bbe034c36087db01aa013c71a95f7277a5b0c50881411355035604287db000e1b8401b8773000602c42ef80d30d825804bb881df0e2e1cac40892d909820adc4ca89ab277a158468a8d5300d65b42069c6e10fb6585cc069771020e195a058c03700061b8403286cd0162202440689a9278e4824b318067146102c619b86e10ee61b74b468953064a36e42db406581261b843ed87730bb2325cb9b8065088e20244a986dd2dda47a415b4085800e000c01b808501621f7c19b970907a2170c350809525b255540f696b9105102c6042800301621f644148e251d3606946fc40d1857a5462064c6e52d865d7a058c085000e02c42ee80c9020a05340ef957f2376104a064c007010a02c42ee8037000626ac0a0877301a61b04068804f23ee03ecafb809103ba194c0fc80c91a290346042800301a65ae406881de81a7001c0428003006e1dccb0b81df2f260346c029020819300dc00193bd02821dcc4ee853f0abe0d84a5582d1012a2282058c003135602b4000853f0a660c242f186e3074a6032056cd3103ce55c2023c049008e0f8c70081a51ec1028e8718e1c810b001c00180370126021419b81d503260ecc0c495210d321a842c396ed2d1a1c5403380032aa600dc19b87df0ee6283c39089a90ade18e43cb4085810a001a043cda51d1606bc7054085812600dc3b98085192e1f742de85d3007a02b4b468ef9058a20a437d8087014502b60428c970ba600f401b81430126000c3b997931052028c95985a881474eb4b219856810f14fc1848e90810b000c01b87732f2620a49a740078006001c76b401b8d7e546a003c0a3000600dc3b98df5010e04743ed86e1003617640568333000e202438587052d065f4cb7a8337241226a4b8c86ab28d214ec507836f0c5636a200dc0370ee6000c04397990dc21f6c6fa80a31f52074c2ec85e10bbe00f419980ad000e202400d8337114a26a402f96530a3a18dc21486832261006ebcc8df5023a13e40cf83df0dfa021474c801b1f2a097c73840ad83121f22051c003006e1dcc043880d0c35021ebc9863c8037608489240078c36000e00381c3000e006c0bb95910006001c01b801b037a03740e38ec6805738ecc388b968037000c30880070e9a185c01b801b2f1e00aa00dc73f0e961d343a28773037a006a015c373058e55bc115401b81ba071c50f4007800e000c015801b157a0052015c00700061a9400d802b05821dc40ed8fba8057000c00a80068037001c00181350d361a4c0b64015839e1202003c003000e006c01b4007800e000c39f874b0d4a1d343a280370ee6005440c980500560f4c55f85df1fb24602015c03700061d34015986f06e6001c00a8819144a1c2c38783f90582007c21293171d5a0104006803b0c26185424081d3023a47e4417884f0bc2177c2ec8463033e3afc7648d91010a57ea015c0030e7e00dc00380151032601434d874b0d4a1d343498773010e1c5401583d32302026e036806b1da900ae1fc801f084a1a8c3a68693098e00acab896171ece55d40ef40878006005438480071032601400f84250e7e1a8c3a586a50e9a00dc3b985e10bb204ecae692a3010e0fac1e9819703261cbc8c0988900da5782043c041001a007c01d874d0c260fe414d802b1ece325c0ef82d9090a3b6473482db138500ae352869305a60dac2f740159dba000a003c003003e10943518693006e0054003836500561c3c2638fcf0bdd00ae7118db3034206b46fb87711add001e001801530de02d400f84250d361a8c352874d0d2600dc1b98a25000e20a4387870b07da131c7e7802b1d6a39040ea830b010d00ae34986a3003e109426386111c0a36dc9938921189e37fa003c003002a28941ea8006802b000c01b801500370d940304015806e) (ReplayFast.packedGroup 6 0xc2233c6db25e50016002857c88c700142d94453800a1bca032c00500c9032600280c888a3001437a4163800a058a224c0050e59111e002872a885f00142b44007800a001a042c005010910b60028664885700143234429800a12a2212c0050c1d06ce00281b2837300140dc4421800a133220dc0050d0d10560028ca885af001416b4407800a190a1f9c0051e8102ce00280b287c7001483d43b7800a36321c8c00515410e16002919a86c300143d942c5800a0b121aac00525b10d4600292d6869700144744345800a49c2197c0052a910cae0029282861f00149704301800a3f7217ec00522390bee00296fc856b001415a42f5800a5cd2177c0051d3d0b8e0028d5e83fb00140fe42d9800a5f4a15bc005056d0afe0028a72857b00143f642bb800a1312159c00509d90abe00282be855700144ef405f800a017a14ec00530190a6600295a6851f00145274279800a5ce213bc0052f0d09a6002968284c700148ed425f800a5b0a12dc0052da50956002853a84a30014b3d424f800a26a2122c0052c0108fe002960c847b0014a4f4239800a1c1a11bc0050ae508c6002943c845f0014a704219800a52d210bc0050a79081e00284c283f700144bd4121800a04820fcc0050add06de002855e835b00148f7419d800a1ab20c6c0050ea1062e5878b10830f1dcc110891882eb1b04a9e40598db601620b6c7770f062c720b3c6990d421c420b2c6e5070905363f18bd882932cdc06bcb2301ae2c4209dc6db0cbd04e6aa98344826b094412b909c82631b0c143831f1d7a50b2095c143030504a62f285cb159504960028179273241ea02ccb2f1652016459641238bca2b2a089d3c91665043e1348f6882031ddc5a840f58e76198a06acafd080a2c8a05acc3717a6355466040b1911606da025c32d0095007e014801e815b0944118409b85de062a030c5f52575015e375823e809b0abc995404b880e35f2020c7651b3d00ee01c8960803f008c47e40118d7219c2006c46d0021001600281350d361a4c0068edd103a0132006c0f5026a0014058931c800b386c020800501ea1d141718fd90aa2001404d8055254601440068053008a007c01d8dd31ca63afc76c815d04aa10543188451105d010609a80f5000a007c01d84251c36015c030817b015a3b6423980411e4a3c8c2448e6d020e55d42a880831be209342b38dd3009205749b791ec808304d4030817b015a3b6470d80f501aa122402581010081012e3878edc808335a400f813500c205ec0568ed908e6386c02b803b0c22185c734824f016a55847408169021e098c729804b24ce27bc14d80411d29043e03086110d26185c30a822d045605041b58a328203015c00f8425020e43a4ac496172d36020c6f884d31b220a6c1268453044637f41a19869043238da05ac01f084a61a405a40d5826a0184764817b015a3b6470d80f5000a007c308861301aa267c75f811309ee12c46b481012c2e043c6a78b471692192c5a24113803e10547648ed908e6015c21588df11ba2414425850109aa36440e996171be209146b440d59d923b6400f869b0d26035438a8113096235a40808fcf1bb5044e0028cf50c22184c688864b1a2502b670d8057000a007c01d84250c22184c6cc80b1091a044c7349609158e09341378e811ca605a4025812524ce4bec091987b05b602b41d291f6824b007c233899f1d7d048e729804b1cd2007c01d926725f60a6cc3d94610159044e0029882821f00140018dda81eb04d42fb8edc81ab00145ac40b1800a61f202ec10d091228ea026ce070e2900ae01b8b0a804351a41b74005826a0134703801f084a3c94010804f026a3b3c002859f136e26cc4d884f71d91008602681351c0e04d4026873f0e6e00ac05881350b3e008402680d50f7a007c21286a50d26185ca57956f05aa504c02e40d58d361a4c38b40b1903a25bc3e3402b8f861a6c34987c10e2100860268603026a03d4010804d0e7e1cdc3e38605295e241c3098597000a1a6c351874b0d4a61acaa1956f01fa595cadd8ecf060a02b457f402181ea04d43e08021009a02c4a579543005502d635286110d260b4cc3d8b96815b39a472982df1b210176352869305a2007c21286111d2a39a476c8e3730d20a72026c6130c2a04d42cb8941000a007c01d8e1b1d7e015c02684671dba1f043de8e811db209840b4928c80830dac117402b8d4a1a4c169801f084a18440154021803e109439f874b0e8a184439b826d06c6387a00ac06d00ce146a004c40f0bc5001600280b100c2396c0308009000a04d400a986b00ce03f401b8141037a287200ac693026a02c400295430d361c5a004c005026a02c4a574005826a02c439f869b0e961a943a687450c2200540308009000a56346ae8e4100821f043de870f06de0b3c90083051036073c05a87cf24120082020c0090c3600160048061024a55d448d8061001204d400a81251c8255340839479095a048c0068217053655d4029801f0e9a184c30a894100ba1f043de804106de4a8c27f8005132e254c4578d871c9208dc731405d826a018400a80b10c2618544a0810700120494a3c84ad02460034aba8053008a007c02e89530e1a13fc711803d03c6180202ec06100120494aba80530d361a94309933f145a2a0c4fb82351ca5002609a806102f6165c004958d0282))))) (q (q (q (ReplayFast.packedGroup 6 0xafc35e96a0800b1b0c00242af8c162c3213cc6bf04f109ae20187830e524954b56868d0d0a235c1dc4175806e2cea068c5cb0b9e09ac06886730cea1924413851102ea4c5476f81230b3e144415282af03de1822157c9bb136626fc54089b4854b1b0424c86e321420914162955484d7173c41385110b3e1bfca5b86c12e462b540ba931504d6014c48d81232b2a268c4dd89b3137e2bf44f889b484d7209c2cf8ad501a219cc33a81ee84cb58a41b94247963e2db45a98b4b13e22d9a113d7671671034612383ab104e14445838951020a1b0438886e504ca03441358227064a169c6e187cc81a30414068426b904e14441d586c10e221b945838951020a09943b9826b098e0a94a7d843915250a9616082278b3e089a135c7c516321f1a132d3151236048c4d64247904e14442cf86088453101462e42278f9a616c304421d8b2e24ea108cf8506fa3daa01dc265007507f63e88942831f177c2df417f89562b2a0bec2292ab209acbc8417183765c220acc003002904de3c787650a4e063208ac6df0cba2572058d255106a2454ad985ed0bd204dc2ac4097a6ea18b4600404186b6095200ac037097a00540e481bd038e070c020811502aa025c2ef85e12976063c0588ac9241a05dc94091fe816352ec37087db0d861dcc9de92db2d1e202433682d5051a049c50782ce812f05643618171277a55bcad6813328064f8c6ce8243068e025c08194af053a02f4afa86a10dc61b7c014817729ea196433b844123fe1c643a78a451051025e04b80b10356410c7fd8f731df640fa0b8d5ad0266500caa18ac9241a05dc1b691ff044e0874a4187490e9e36747a486f910520abcb078a4482b304cca018159159248340bb836d044e0874a4183a682b355bc09986c328064ef49f182430cd1055600a84bd01b9045600a84bd022a05f4020976c822b0054a338037039206f4a0181c7097a03241ef811502ee48341e14115802a06f410f40c99dc200da058cf351dfe3ba477d8f2e812f3cec0d5904880cb0f7c74d4041802a071c0de81c9097a00dcad6956f01ba01043618065012e0e7c54995f502160b5474487bf03d9025e01b84bd002a01940e481bd038e010404b80b123fe5d3470394af1d1102c606e956f2b5a396c0bb95f51d11025e00a81c9117e00dc0de9403038612f40e3804102663674ab780650d864ef40b8834701ba56b404b91ff1cb605dcafa82d5051a07b45078360812f00540e488bf006e06f4a0181c3097a071c02081331b3a55bc03286c3277a05c41a380dd2b5a1d0c3a7809702ee57d41674097897a0054ab7803700ca07240de81c70386010436193bd02e222fca0181330cd2367414d80dd2b5a01d408a80972bea5c5c16e88ec812f07240e381c3068e1e640de8037068601dc0ac817f01ea1c24378829d2e2e2d3c16e8dcc80cb550c564920d02ee47fcba6870b01e90106ab780412a862b249068177008f2b0c8ff866b2e990106a01807507be22fc152956f0dca4b049c186610b22345c271818e8077521c54e4015807612f40428075002a0194b6d821107be0104842881b200d00ee25e808500ea005403296db0146030c03c807b0182025404b80270052585cb4d96f91b9608443cc86e501924b0418286bd03b64804123844107be011c330912b210a405c85b913302ba00ea032c6c3002a585c25e808500ca028c058825f0dca0c7cc0794ab056e128a058c4bd010a005403280a30162010600a82112c2e104c02040b1903610ba020c0a3135612f40428075006e1dcc45f81df2ab605542bb85790ae216440c6864f06b64ccc020870b0c6e3674476912480cb00dc25e8085152a1b0c00a82112c2e55c403a81d5039e43a4a3c8065026601ec19393bd01620fd41a9866903fa367419041fd8fba175c2e98a4d0b7616f4230800108461f040fe91b886a751e403d81d5042255c473789d10642175c2e98a4d0b7616f42308001084614fc02d4321992e016a108c03703123db200ac4bd010a01d401b801506425bd40c48ed703aa22fcc10821107d20f5a190c015097a021403a835306423b5c0d881d51e8e22fc1ef8e6f285a27421a9c015097a021403a85d907be39bca168ed703aa2744c1043218642005425e808500ea3b5c6fa8e1d03aa047445f9089033e0f7c73780a104be2742190c037066e0eccb7a8189052a3b5c78e81d503a6073c8448f7b2006594c838838105d22dbc0548bb8802b12f40428ed71bea07540e981cf117e0d4c19085d70ba612cc019857f142600540004321917e0474451819f1d2e449490c809f014222fc6ce86e51a9a09a4185845104720c8c1908705048e26945098a550b210d4e01b88bf00ea0cdc1e593d50522554cb29835307ea4364892901707022f145b78bc3177e1dfc55544bd806e034c55d81288967171c2e9803d010a37d42ec85d70fba3b5c0cd85bb03aa074c0e79131224a05ec2598d9d0b423c5c372801524ee1c7418387c11ada0f8cc2e44b38f72449480b913506f61f0488544b1806e0fb401944ab806e2b4401944a9806e2bf2253c28d1219113625f84b9033903b607684d50899121e3b996d0835b1b0c0d64021ae3261b401044858db60042240c0f523fd11cec36836e88e31df4a21446f8f1e14bc127409981325a12236c3f702620fe2235cb2b165a27c459a415182a2) (q (ReplayFast.packedGroup 6 0xbe4b7095ed0e86051c1d5811524c2036a0a3d6e10e86102c266814705f209e41f6876b0fb230ccb07851081b7036c185451387da00dc28983ed006e14bcaab8819167514beb1d83ed006e2cc459d85e1165e2ca42ef8d6516562cb44818b348a3705b45948b11165e2bbc58791768a27103c59d451190c60c042a241738a9225d42a3407f82e601fc25f450f8eaa160c97a45018572081a141d03503523ef2047c08f050a0a0c00944ed83da13b4c2e44ff8dc206b227ed3c72ef9109e330878d084d13e63c782e785ce0a9a1d8c33507610866029821885cb1d5417242e78a4e1d9499981251271001e00382e6804b001c01243b9800e0ee21d5c0070755129e00384a688df001c2374139800e04e202ec00700b905ce003817289db001c44744e7800e457a267c0071ca9049e003812683df001c0f743c7800e0f1a266c0071fe1132e0038a4a898b001c68a44c3800e252a25fc00713a912ee0038a928003001c000448d800e2382195c0070655113e0039276889b001c92f431b800e0c6a221c00723a510ee00388a0886f001c39042e3800e0b8a21ac0070c3d1056003896e853f001c52e428f800e2962139c00714a509a60038a508443001c1474187800e29320aac007148d05460038a3e827b001c51840dd800e28ba041c007145501c60038a2680db001c510406b800e14ba034c0070a61019e0038a1a80ab001c50c4053800e2842028c007141d011600392028063001c0184023800e020a00ec007003a207c4068809049e177c2df8023037a3fc2011c007003a206c40f80850d822034404824f146a177c28e93c710321b843ed8a310a563fc4296920904a206740c2826900620f5424884150046014c0288b2f16561decaa089251226239c4288e4d008a110c373864924ca113c21b405196ae2d845b5805115f1014e579858316ae2d845b5805196921ad44434023969a2d4c0118b40808b2d9c5aa8023a276541a00ec01d0dc2008c2838511008a0ef44088263049e149c0044045800e0114011850f0a2a141c288801d07d654dc37083370fb622fcb3c930f0e82014404180550b52556c02983c5089a59c202acab11bc660ea028c07d256e58dc3a087730fb6050c02880430a91014e14f81de80a31d0419b837300a20f14226886080a3001c1f5833707a657b414f82970456077c21a8150808b001c011850f0a2a144400e83eb066e1b84ab78a411cb653042ef840f102a0dcc95b8741037a58dc78d95ed086a08aa011c01d07d61b8436087170e2209cc0118109065206f49314023866e1dcc3ed8023036e008c00e85cf008a001c37086c10e22123438b8273003a1f6c14c83eb117e4adc6ee8677121e5c640c384cb05f22842011c01d066e18240288023081e013a011c40f003a182402986c10dc21c5c38882730ee622fc98792b70e82243c2a5955b06ca008c59396410785014e2df833700a31f6c3c98230809f22fc00140458dc21f6c1de826300430944004401d8042177c00e4023a05240142f390248043177c00386e12efe428436087130e2e122c28a80210fb6103c98792b728b2554c3a094bf04d2074c0119609086a064c0184023800e122c19b86c123fe0dbc137854311c219dc9ee89a7027a0884018835504d20a5c7bb4021800e0cdc3b987db0f1622fc1278173036e28ac004401d881e1b848b29459013e4c3c3a09553256e4f1c45f83372ed2178400380212e3210eca34846123fe10d45c540078046037426687e1135a01a4033805500a6013c028806b00da007402284bf15b600dc0118071251e21240ea81550312001c2ee84bb07aa274c2c88bc10c6e13148e74071804626b425f807100a2178c48d8006897f26b425e8055135a01440038591003a01140c280370336174c2eb84c3131212fa261c4cd135a20c4a3993c90986295c54a89c8898720c48c383e129e250bc3f444bfa1324a6436c8ab4808b01c454b4023897a26b200ec071099a26b402a8051006e5fcc25e83ff000e164400e8ae9147a253c4c4883127922b7c54a947313c100764d68051009e12f40038799006e0d0cbf98071099a1f84034806700aa014c022801d004601ac03684bf017a0554267884706d60d9448d808b2e02178c220811909860fe485c87df2ea20ef423183291bde0ed42508d89228e3ae2267c9ad097e14a426687e102aa0f54bf9803709860fe41278775099a01c454b8aab139d130e03884c32e12104a25fc9ad00a212f4003928f135a12f40389199097d01c603885cf135a01a4033805103e6001a038c8bf07fe13344d6840f0bb2177c5248a69145a29c41f08070899b2a3c4d680370ee61afc00b87fb0eda000a262c6d31405130e143831f0dca4cfa25fc91b0bc512ee033806b083e0ca4029804f0dca0c2a259c7850b064d7a255d2df0faa125413d86d6817f041c05f44a398620f8458844378eae2d8a173c773147e0632162cb39138a0b1421b40ab8d6e1b643e8936712fe25dc47c88ff22e246bc99b927d0ffe02ac17387252f8910de4e28b0a880b254c6fa4025893e009425380b7061d0f0e3fb908a87732084313427d8a4e09f21d5c76f006210dc34543a78e6647ea1b0c47529b50d4e3719588868f1ec4b19432786be0632192c0910976097c2c9414d829a33ba190c23d2e6d0c16b0b82192bed0b161ed8b22857f) (ReplayFast.packedGroup 6 0x3ba01cc03703ba00ccafb93c701a6071c01c87db0fba3a8c5d28d9c8073077401995f7009e00dc0bf93c701a6000c3cc81c706860b0415c829b2c2e1b3c15991f705b6044401c8ffd200640340d081e503c63eb46e6803a807300ccafb804f0572585c36782b323ee0b6c0ee803701f605fc9e380d30006071c1a182c1185e00e41b284bb2de21d9c0568257207641ac0d08fca815b119402495f70536585c056815d0c3102b6232804905363f040ad80ad212603e4a6540ad895a13041928489211a423c2689096807300ccafb804f0572585c36782b323ee077401b817f278e034c0018799038e0d0c1608c2f1b1200e48228d9521dd00e601995f7009e0b046178d8905b60ae414d803902be29946e681e5206d00e602482db2bee0a6cb0b907f216205740f28039015a532c868846505fe08bc10382bb23fa451c88b4111868600ccafb804f0582077414d90892036346c87d815d03ca0d946e6910e81ef1dccb67830300d61a740c640ef9be639ac6ea8a651d0502066ce8ea2809f013c01995f703ba51ac0e381d9206e42248429003075e03bc04082ff20e20e046184081abee585c367803728d603bc07b81c71356028c0a08218809f00dc01995f703ba51acb0b86cf0122078487189ab009e034c07780e101021bb4182849b01ee050401840f7a77a0bdcb674081806657dc0ee946b009e03bc0f089ab2c2e02042f180010a72465a040d5f72c2e03ec0a1852701020442077ce351b390206040859504d1013e82b81a5224900ee1b290108067077401981c7206e086c01b8ed706ca412c0b4836b2076096478880ef0686415c07b83951192231c44181eb0bca07647fe803b294e1e1c2a885810152417c61b853f009e132207bc37b03b23ff201dc3430716057c0a7886f1196478c1ca82ad208a03dc01d904081ef094c12c825d208240ec3989044806707740ec803305d6086c0e38283022e13d40d1844502c204a40d5970102960dec4e68f1d10de219c465887f0d020e647fb8799037e07ac96480f70e1a0ed20dfc5e5000506ae1338e8c825309340948e8d2e01068e1858033038e086c6b5872700be1ea42fb80028297086c17580330616071cb8081290506045c27a89cd10ce057c0248361076a1c3c1758033038e086c1419701022e13d44e681290346052c43788b1174e4b24c2c831882970dac01b412984b2097415f8731174d03f608b815f0aa2052c438891f0ee604a40fc837b0ca244e2019ced7037e00dc1a1803305d606ac01dc2f7007500ce10d8ed702ee03f4175830b2982099c4448a07037e17943028369079a119413c803700660a0408b83670aa2163c3cc8db883571a2413c81f703563bdc892430d861a4372175c1c705d50c36391901b06fa443a175c03704363b5c17583652e020c341bc84f4861b086c01b8ed706d60afc1b2970104b204a40ec828282530d0c08b83970f32000c0698ad102510c2e0e390b885d70fc483842bfa0d6068c79442839e02068c80140618f1e4cc2027c4e900c2013c44a42819ea606ac89842799e0206ac80b421b838e211a0fbcf011e6e3c447a38a651e7903b623480ec80cb1f7c3ec83f900c906e60c084bb0b5106be2d184bb0436008a008cb1b16422bb4369801083231304241810706a60afa0a3c5d30b7d04fe14181a5035e3eca09cd7690d8210d208ac1d52259044618d82870d9e41b416880b90446008a071c5c7165d036e090937e8017002c59140c5956e04e204ec3ed2de90166595844b1669008618f82872f71004e14083ef07da00dc28980db15fa008400b8b2f00b2146c2ee83ed013a1e543ba87410e8658ec3b587d90aca12bc0fc85450c9a004c3558295052e0ef4018813f011e077c8fb96850dfd023eaa381f280270fb41b8843f002e0e8c01b8afd0db658ec598876b0ffe263495486bf0fe60fbc1d687d907a60ffc0ee81c9018a0c343858abd0e1e4afcb8c830f028a124408880f31b7a384c36d87ff131249344c688a70af629fc7cf8e0f279e16bc04685230322004c047887505d652b40fb90c0818b03143248709160252547cf8f8309aa128416f85e721c103160628d81083636f46e58f830af6128423b84d6818b0c3c25c9248813b37242b694bc80b358ec1f680370a26008406d8afd07de016404e87fd0bc5027635f9777133a2af485986392489008635f87d90ed600840c6833d06560eec0a3809d01b6144cb1d83ed006e2cc400b87f3186603142a48545028a045403b91f70372038a062c03715fa1b6c0b687fd031a0cf419587ff131e20d44c688ff028e30cc1dd83010a9a178c2cc8279236e03148fb8e47037210dc5949337165509e62bf81e10bd906e60148421088100863ec851307da00dc06d8afd0db658ec28e8527099a04f458a83ff2472262492680210371051e296833f031902761f6876b0a26036c3ec809d031a051c26641b996524b545974147806e1f643b5818d0a4e2bf436d8b1507fe48e44c4924d027a147459792d516520944bc28b2a813b1dac1f6803701b62bf4289963b16620fbc35f87d9067a0eec1e0832b0aba0eac04e801726ba051c37881450c5201f41ae409d806e58ec59886bf0ed61f640ce83b9013a04540a3cb2902da1b6c3ff898f165620d4940857f22f904566e481b903bd036e1f683ef0d7e1dac14886e50816))) (q (ReplayFast.packedGroup 6 0x554203ec77300ea01aca3486990d420ea413a83372bce0e2c1e483ff00d21e54145829715a218d405f8ed7014e2ccc59a948b166d01ae03a83370ee601f403b816f02e61aac14b829500d201ac3ca8153018a121c20f985d0a8601940bc818102c101961458064818b0cdc3b980690f2a0a5c14a806b05220a2c3558075018a07041b78211032107063ca86ab00ee01f43b98db92e220646c2e8543030315d42114173866e0eca0b7c0750ee61c0c2fd988a825b206c54c407580ea0e7c0a189ae812f0754a714083812e2c4203ac075073a26bc00f87730cea24ec3e6881b03f2020a03ac3370fbe04dc03a40839cb6000203ac155066e04b401184830a124c1c06f80832dea0ecc0c48329052a01d455c412d803e0cdc3b987df0216143406f8083040e063206fc5e3001222fa03ac3370fbe0f8c197985d076501b613a80de80bb050429f843a803f0cdc3b987df025a4f1c9049403018a1aac14b819b00ba05ec02f853f003e10a403687ad260e1ea4c2e87b100e901b624485f50b51017609692090d42554c9e38489066e1dcc8ff8375030201741368155045605bc2d4856500d905be3e0961c825b07542fa8489066e1dcc3ef970907a2538c35086ab052e04b40bd8539028214fc21d8429294a58da096c48923fe0dd4096805d04da08aca478dfb2c39052e1388804825b47fc1ba826d097658ca08dc33700ca07b41d94065866e102c207812d15fa01940e8811a825b0cdc1b7840b042244d409683d12dda06ec8a9412d866e0dbc0b987df0d321a841e4814f206607040e2812c80cb0cdc1b7840b042205cc4d78773081e01940a5811b87a2538c08d414ba20e44d4b7681bb15de2c44150907502963cfc0c88f3282370cdc1b7821130ba1924b1497c716762c446aa8b3480cb1f7c0e6816f0236055c1e894e3046e1aac14b985d1bbe10ea028d13507be05ac19b836f2dea084457e877300ca4824a019553052e08340e58051031a0d3c252985c84230434a8c420da26a0f7c0b5833706de521c07c8b108317040c17d400b80162cea092c18b167502463c782a70eca04dc2cb845d024a0242103c78b0001080e075831525ee3bc2100c527055507fe4be898b276d07e6413802d0f9906e63b987cb0f1a3da20d8c691220106be7b79042832b3f5c7e982df1ebd064677d82df1e0606c457e4173adea521a091c765031a14e43e5407582f6479419990cb08e501262e585e5024612c403a402d904e0124068802d0f7619ac0b94049904e00b40c8404580923832016c8271dbe03440bc80450c12146428b815504da022c0164045832a1d940bc8827008a07c425f4045904e3b7c06887af008906563b28179104e172c138810902aa0a7c25f835902ce3a34aad963b0b96048c3a18427074e071c0e483b30b9a489c5968ad707be0c7c6ce882d1655064639c9638808b1c6428c8517005a1d9435e933d2bce0114a5e402d89761d940b98179047e130c01683a6812f2cec2358afc809f087cb1789aa80772bbc5979199093a14a42ec80e30322555c01d85d32cae066c1fc80008077617c8cc853f0322555c21c84330bb2025c24e87dd0ba6140c0cd819903a6061c1c881950a2a00ec900820103fe085c13186df0f2e06bc3d88b0b07f63674027403b95fa00ec0dc831704720d3a0cad85f086646640c3839115fa074c0cd85030ba6175c0c895570d8217640c297632d1a598c38b80790dbe09241238b2309f645ec59d41919662617c21985d92332127429487dd0bae174c2819657033606640ca81d3039e061c9d2839115fa081c0c897632d1a598c0fc830902a2431c00b87c11ec63ac433441918d8212743ee835103221c240ff820307e619043d48796840f1b0424e87dd040e5d8c187870f03fe18da103c41b2d1a0454a4a82e11f3d07e610b81f90f520c220fcc565042d025e29487dd0c661b1c04b41f7826e0d7c49c41f59dbe0a920dac3f9003a0ff209cc6e1027102c64be88e713021dec2c181b5016107ae3aa82e50e3619249b2913a83cb100c19a87830ef1078e3c0851f255e25dc3f586790cfe5b7a05bc7730c9a1b3c3b993bd016e0a342538141024d02de36793bd05a20b5411180b70172014413441d98a52595a01dc3fb007506ce0d985851e7101fe3b9807e837f1f6c217413f827e0f720d9cb771be905861de816081ef103c07b41ab8eb20e1a0d2c3e12ecd068e29c81b2831f14e416b41838b9e063a0bfc28908b105a61808eba82c30f241e3415d85fa0bea0adc4250595053e15b8354829708447c84129958619ac4aa41118b42168c01140fd8d82131a07dd1450cfa448207cc20d0a1503de0de945881df03d439d8743082a1f1a069c723061902b69df840681231cec42e404f86920d3201dceb1226900e682c81a91fd900ce0ec81dd006657dc01b93c7009e0b0461781c701a6000c3cc80390bba177c2cb91f705b600ec82b8ea32036346c85d90fb022244fc1b2835f04ae03f4887403b806647dc16d804f0006165c3c795f703ba4f1c3b982c1057230bc14d809101f6585c01d80ad01de0d5c25d80f703f20bfc10382bb091e1efc77a40ef8b2e08740c1829e815b165c3c787990ee60d0c1b2835f1b12018410e857b031a4864384806b292a07d418888af118e22341cd854f216100ee1a180332bee013c160831d06ca) (q (ReplayFast.packedGroup 6 0x89a108c01308d9083600992c68413004c90d4207802623b20b5c01302d508160098f668403004c7dd41fd802639ba0fcc0130c6907be009882883d3004c1fc41d180262e720e6c0131989072e0098c78838b004c63541c180262f8a0ddc01315f506de0098b1e8363004c59c41af80262db20d5c01318a906460098c7a831b004c67041818026342a0bec0131741036e3ee87ab0f6e1f0406d82c8801f1554007417988ee11e481541738026089c0b5946b1645025600980bb058202547dd411188fe04442868dac82df004c1ef4153802633da076c1ed012a526a007c0ed001e105a0a5c01307f9051e24b918b12fe25dcbca81fc825f51c49e4945b288a2e5c5c1950116fd04369e3970907d606ec02840c98026043204ec013006e0fdc162913480372cb459d8b3116562cd411d8b28802f08742f14013802e1e64009963b0006032200bc01b002e027440c8d08813b004cb1d80170d7e04bc3b980030fe901fe3c7859700fd00ee03b807b07fe3674372844f2fcd006e00b963b002604bc042801b191e0fb40de81c92805006e01d8ceb002609ac62240138026006c59685df1675004e00987fd00362cb458585271606054c0a5401b82de051c59d803b165e004c585801b16521254b6f86db15fa0274005416f828e004c585801b2d720fb4005401b80762cbc0b780131616006cb378b22803705bc00d8147075a05cc410814882e74b7caab8b28828f004c26d8b0a8037051c0098b0b0ee624ac92a92ad0e522cec00d83d507da2c8c1d88b10828f051c5778013161609fc13d8b231ae62bf41f6937c82df051c0b781730e52495496f801316162bbc59486cb2d7217241ea8b23302e2c420bac1dd306505ce01d8b2e82df2cec0098b0b101a1f920b0c189006d051ea54814682a71f642f9403b802e00ec35f916f02c20eb4975815282c358ec0014147802600aa01dc1472c76175c00981611906054c00b8c8f305a263447c8c0b0d7e2c8ca54916f00762e149498c8082c30e4c0154147ac76051a0aac35701e9054e2ec8017014d052e1c98148807716ac001803a81cf008c2218de323950386766816281af0494ba8800a80d701ac0d740d588020cd4142883711820bb49198383071203ac12e89ec80c7183430e40138026018c0a54091865a2c42031c8210fde0d0c104809116561774aab8b2901222cac0318b3b165e1f4c1a18b2d160a147c3c0892524aa1ca41ff812501c24b0c0be808b162216345994091965e134c1a187d901aa10f494a8b2d0a3a555c2cb9333054e1e3c04882750742195206ac0631676249c92a93052552263c3949353165a03541098b3481ab1e3c1ff806316761d842cb87c5267a19245998901287208cc577981d2a7e0352031c0d700260d0c073881700c5052e1a180e6825f005c073c037166d035e0098343006e01c620788bf166d004e073801280df1f4c8b893e91085004e0a5877700de0d0c01b87590f3258ec59888e301ae2c44009876b032604bc3ec982d24e64a645958afd166a212435f8291048201c20a5c34302e901be2e98343006e1e640a4814b068600dc59685830f322cec3ac819b0bae589c59586970db2238c588806f161e0d020a5c343006e052a097c98b116e239c3d0857f0b065e4c1ea876b165a4f9c588812f2e15052eb1d8b30827b5c84889411b91ce22dcc1296f3035504361ef862081ef07a479a40dd806e238a062c6ed114902fe1b193ed0409026e19b959c813358bca33802727de091203ec6e50e2a5a3c32281b080eb1dcc193406d8ee60d5c0c6406b9ede40f41748f7080d32f949358bdf28a2200c93e8be10f022f549538bd680cb1bc437e819c80a3007c028833703da01ac1e84051803e01a40b3920900a20754032406980a20194335806900d707549044069866e1f7c09e804d07c60dba032c01f066e1f7c1e880dd0d42059c1f182a9009a0dba02fc3370fbe04da028c069066e1dcc3ef81b700a201a419b814b0612107c1d9405180a201a402f8337003e052c1d983370fbe1dcc0db811d0d560a5c14a841f02ce00c403d852b00ba063431c85cd08c1017e0348051066e052c00f87730fbe0f341e8853900be01941b7804d2a221594408879680d3007c19b860930ae2cc4034970907a23b5c14b955480d3007cc2b860916620cdc0a5861b12a6121a028c33706ea47fc0a5801f00a25c241e886a105220134b8c806880a30cdc1ba91ff0296007c02893c724125b5cb8c86a1009a01a615483a880cb0d1c0c64051879205ca00fc3370766007c03587df0d420a2c03e83c906aa0144276806480a33b5c47a8aee803f5bd4035806900a201d400f83372412500c03e809b00da000425e81d322d101b6c2e848b09da56741b78e5b04de07ba035c16f00d301a44048069066e5da43c8864f00ea03dc20785e10b9e4824a018099010a01f48b44069866e1dcc3ef818d027a103c9044051866e1dcc10083370766172c035968b0d421f7c145806906aa0cdc03580752cda20a403e985d00da0ea430d805080fb0cdc086814b083d01a619b85d305220a2c03a83c900fa0dbc1088069002620a408d40698d321a8419b807d06de1f7c0a7807500d60a440e483c90ee601a43ca8abb02aa3b5c1128afd16662ce459a8b3727e62c4203ec6a10d3201ac03a9469075209d4389807d0c0e) (ReplayFast.packedGroup 6 0x1aa403a41598f5a0c02008c0110015054601b8b230016177c2ee85d302a100463c7801082a32cac59781b1167606948ca40e19356211c28082cd01c1052620c960b153504c63aa838e80d3007c2b581c10fbe2bf401b8337029225dc8b8806907fe02945b883e9026204dc5eb414983822bf401b947327922dc45368bdc8263007c2b58be50382078c9a9924b17b1007e57e801f17ca03e60988036803f2bf425e815107fe05243fe8afd006e0cdc0f78159003e0f2c02881ed021203e20acc00315f905460a48afd03821ff45f08b710eaa5d6c41980688293058457e4131803a0442052d3c70951003e7f980a5175e003c769412f923a3d4a08dd55327aa0cfc17140739b4601ca012c6cf0049041e3ed8106822312f40ac40958ee20252062c40d018900960148024820f1b04223407580ea0b3a015c3e5005501be07d854c80b307fc3e8806f12be25dc02c40d5afae4fb48b540c987aa500c0b9409da24a3fac0d4905680cf010c207930e80af1f0c710401b90361e4c3ed82e680172cb402b8b2303622cec0058afd0036355c577401b80162bf459181b100ae2cec3c08a7b1312461c2e88b0b1062262c47393c91666501c324801b166202749328066813b06c43aa8067952a2cda02cc71f0cf5006e071800b15fa2c8c0d8805716761e0453d8989230e17445858831249a4b7c594918f0225002e02b812f00ae002c5978b3b0362078c0d880571676002c597831f0a3e1e0459183d504265f6c2928b328017015c2a8800b166204bc13b828700ce0d2c59b801b0f1a0042005c05716762c8c04e80d10022209c594878d00162cd430686d30b8a2cac02c84933022263447f971309b22bbc2798e28813b015c0a44067836209dc1438b290696143c5954057819217840d8806700ae2cdc5958b290a1e060a02bc0c900ce2cdc0c185d9165e03242f08b2b0362015c17281eb013a5cbc59940c98362173c598881b166e1dec2c185e11656176459782e526d6359c32493b11669015e3aa86b10e36176459740238b9e2cea010c31f0dca38a43d3968e8023019c40d8b23001606c401080110046128c5908b1b1d56046c6208a951615008e033881b036200840088b2302ce2b3c95a8b0b13122a5441881128023002c591816f0022079459d402180ce206c0648afd0cc216440a8816509c6059c2c880671036032457e866102a2059423e805707ea06c40058b2302362c2c06a818d0e920084083802309761cd40bd820480431dcc0b2802102620d8c0dc821d022106363b9816508fa0a1c36186e504be058c20e802108b60d8c10e416780ce206c59d415180ce206c097cb3b02de2c8c588981715dd0356361831f050e0b441118773285a1b94330859102ca11f40b181070e9212ec011957323fd03260d880c905361e645918b11025e0f6c0fe86db0f0649cc4c880d5046608d41fa8b34825f4c84956898313221f9c9398b652a02511459f40c980162c8c0b780c9025e2c842428aec825f4c84956899124e62cea064c1af037606dc36d97e880cf0324033827303622ccc358875b0bc22cac2ef85d9165a1c6c59740678d860a6c591806715fa0a143cc822903622c4459d878324e61b6c567898d1322229c06a9329046a2cd2033cedf0dca032418f817109de6114c07402d805a1f0c1ce85a51c0e019c38c411b928a26241ed8d8b2542461207dc33b0672054420c843681f307b493a81668087173c3c985bf02361e44021812f01f22c6c2ec85e1162e4dac58940f9808604bc07c8b7d0f161764001811b0f22178407d83e9039607149b581aa825f010c07c8b7d02361e2c2c18b1d03220fa4097897724fe06342ec8c68831b160c21e85e118a503ee404913481f3010c08d87910f1617642f0818d162e2c4c58d84b31639010e3c5880910221e4c3a180f928aa073402181cf01f503e63c5880910221e443c9874301f20f4cbd381a32fe903e63c5880910221e443c981cd00863bac0e780f8839b202408d87910f260e9ca5e92272ab63c2a0d1c7410e66556ca5e8aa31b2d063620793c7006d060635d84aa82371e4c08d85cf19b1046e3c9878b0e86046c5eb97690bca063208dc79302362e440c085d90bc2335c3478cc8823706043c9878b19be1e4466e8c3b0e861ccc0d18bd70d86046c40893d482370f541f58c13165a4ffc4be93f30236336a0d1c5e50f161e4c3a19769031b000c59641818f2606320bec14b02d644d20b8c6e50d860a1c7148163004105a60b893c682a757b4b8283cf079a1a8414b833f08ad039610d810302d2181429f83090f82042c0be813d021227e429c87bd0f6a1e64072857f10364c8cbdd818119e2054c66c875b26b207646724181838607840d18181031a1e042f68227125e057c8b888030ffe0dec23341a383c217b44988831308e4f24b2b8ce682fb05a4302853f0436040c08584c906121ef43da857f1972206c0e68cbd03c2331cbdd8781197e1d6c9dc4169843601ec0bb81690bf216a20b4c21b0206042c29f84c90a82042411581a316123b7c0b4830105de44d41518af1170e0f840be422b84361eb411540f9849203e2115c10902161c62113d02313ea407a112c6950d520b4c0f4421b8bf2565a10cc1ef2269085e3ed878b0601036e06d87c10f6e1eac0fd835b059106d62dc828e8027004c0da42138026)))) (q (q (ReplayFast.packedGroup 6 0x7a400a40198f161b843ed8019037e030200cc6c1003242cc06a80710a2a041438b40718ee6048405696cf086d008e01b877300e23b5c1b284bd0046025c001402380e242e425e81ef097a00dc0388ed706be4bf40119777026e079a038c4bd004605dc906803700e2396c047931102ee483472d808f03de4c8c6eb84c9093e1e9c03b407182ee00dc36087db00e2202472d808f0992127c03bc0fb04a901c63708214804712f401b877300ee3b5c1b292fd00e2000c04b802306be02348e18088812f085c096408d8cc21e340914089806601dc01b814325fa3b5c038800303ee05040ab81df0046104c1de836b06be02242f190db04421c1485c40898bb2139c0fd84130f1a471c86d4071897a01dc01b8ed706ca5c045d3825d00660dac97e87730046000c045808d0b7e556c0ef80450286025c038812d0af6178c20980890a1a13841de829f06a21f3204bd2fd1dae1414180408989be36d41da812f1f3e11d41b085e7006a022441f884f30b240dc4258dfd09ee02ba046c07725fa00dc76b84bd03ee000a03bc4bd00ed008e011803681071f7c112407580ea5eba03bc177241a01dc01980370ee604440e481c3002a22fc1b5835f011602442f180e5011a020c95e8e5b306502463c7859704f9023601b836506be0dac0e488bf02ee48343b985e301ca1b8c04195ad1cb613c422f960b0cc21f2a041c6ab11320f4c0f4407782ee00dc2e385d3241a0394088801506d6022c038c4e72c4e347c01786970d3e42b2031c64d0d9e130425382d280b3500c0b7404d82a21dcc4d583211be9010ebc782048057006c0b74023aea2084200ec385089e345a00dc25f0825004607a87cd06e619ac0268450801706c4021802b00861ae40058755166d002e00e801b00b2004400580430ffa07bc0118337020254d4597978d15fa1b6ca98819b07aa03240e4805080b30044596404380222cb400d801100161ff40218059165e54d40f1875b07aa215459996f52a02049449a8b2880b30044005819b0bae010c00d87fd15de2cac9a989891062462c58583372ea207ec3c680828087006c3c0801100161ff402185d722ea271c0928b0b10061d744c4883126ce2ca404b808280870044005828b00361f7c0218b2b068a5b8c2488afd0db65b7c59740438036075c597401d8022002c00d85c7003a00ac41380d115de0434585875d0b9a01640218b3d2fc62d0a02cc01100362d3465c92531681010e008800b003a00ac4138aef021a2c2c3ae9535003500ae008800b003e2bba00ecb110b8e006c3c1801d104e034401586b90022006c3fe8b2d165e2ca4595851f25be5e14492925507fe049448989810dca462c0678b0b166a1dcc543402b8b8e0074068882700361e0c008800b0ffa29f45968b2f16522ccc28f92df0eb6249492a93771226263c1ea802b0ee65bd45438afd024a04ea00ecb3701c6006c008984f1659004600885d3165d004600d87fd002200742f280430f321ddc3aa801f03de45e45778023030a1ae406b94188087006c5888b3700b21e0c0214059931248ec4188b2927925404599404380365ed46ad401d8b962cc2008c01b00224baa00dc01b1676177c005401b9676177c00e8b0b00362cec2ec8b2f165a010c59486c100b2052c577813921662bf44ce8147165501662b5801e80872cec2ec8b2f003a2c2c3ae801b166a0244031401d9676006c59a85d9165e173c598801d1652010c59689030bc22caa021cb3b00860eb46b987db0461006e00d885b1676176400d801d16522c1492a898127ee01c200dcb3b0b9e2cc42ec8b0b0eba006c02c801f02d601da02ccb2d0bb22cbc40d827300322c445998b29065a0aba00dcb3b00362cec2ec8b2f16161d7400f802315de052ca078977101a176c93f815304162caa02ac6610b22138c38c402380460542025c81b010900e601c9134804705f400fc189006e02942f28189075a03741d180a7003e008c09284fd03aa07240ed81dd209a42048098f91022e379404680e910e5008e0528189003e1f7c205899b063e05c4c0e80b32f8e0dda00fc0a5014e062406e8b0b003e1b9418f840b00a9007e011816d003e0494a19898b117a0164025823330c62c4202cc6db225e2cda025c023024a007c59b8649162250cc4c588e70eb205b43d088bd065a11c402581b1166a5c7c596855300b1029e2f28182814b02942f0818901ba0e8c0f79120814b2cc40c48b0b01ba0e8c05281ef0dc2176427f840f0bbe029c0e980c5003e02ac08d83d500ed02ae4f180cd005e3e3c887964504960ba486840a783122cc458580c900ed0296033818905362cac06e8b3103622cdc05381310db202acc16879f16522624324883126ca044a04bc6df04b501de0d88b37165e2cb409880b10fd101560c480dd074601dc02a95ed012e074c07f4097806e0494887407783de1b0c2fd871480ab06241d180dd006e2cec02a81ad05161f7c38480772f72025c07f82f905c6585a04bd39d014a049487684e51dc647da03bc64907460374163826f2d2608b4264813d0a6a02cc05a40558d86062414587df2f5e5b340a7968f04de015408d95530266090cb0b803722d1015604b828b2f5e5b343ef86c3029e5a3c12281ad03125a4c31181d507a21d3c19f8055017a01dc0a2854c818b0c7c0624161a44e118403d8e9080eb) (q (ReplayFast.packedGroup 6 0x6c0f4800303aa074c00fd32d2586367200dc0031e4205448ff874f0ee6000c049806f0029006600985a3002e004c0a8839f0006073c09540138026005e0de8002802712f4042401180ca1f2a004c003078a2e043b895f708124b0431b8068800712f400d8011002e002400980370d86000c16a94af016d000e00f801700120084012801b0022004c01b877302d200640118209000652bc093402386c65e3c41140218046006c00b8009002600dc0b480210022041c20987528047006485a401b8032006c1bf801b0012006416090b48037004c01b80092ade008400c8ac901b25b3caa180170ee6007c0128126802f005400b80038026008c00d800280470024009803702d2008400c84130ba9005e0048013006e05a400f86c30022006408194af0316530434f8111002a010c3a780f50b82005a010c01300221b940108008803f007c34e801300120044010c31f038e0724183401f8fb61d243ef8013003236742098da51bce06a40d38e8b00863582009c009010a004c40d80372e12007c18f8020803f0214009803700125c2440d8019003e009c18e825e802f1dcc40d874906ae01941a28016803f002400c884713560b1cb84881b0d4e1a7c07093230f7e1984087820504120cec029829d138200ec00f4013802600644d5800900320b04423402180120064abf80211b3a025409f401380523b7c0048019002600dcb84802280533b7c00480190dca038471440278032008e6ce801f8826346a009c00900321b8407092da801300640048847002600440114009802600440118009006e004c00c8105041a0cdcb708028801300dc00f801303d21f7c19b81370026004401b801f040207a402495f70f32006401e802706c600ac0168fcd1b9600cc06d87bf0f8200249918dbd09ba0e34178817508ee419c1f38e0124821da49684033b0ae015c38c402d89965a6a015c0130022076c1004027806e004c01381e9066e004410082db003257dc1b9948703b600640ca85b103421282013c037002607a4ba88068803f004c008801f00470724100401f802607a407c8019097a07bc77a4013803226ac25e8037003255bc009801f020652bca608046803f004401b940902de006410f401b8dc2206c3c58814802712f4ab78011006e50240b78019043255443ed86e106da026410f4011803200444d5801f0296007c00880130032008c0f48295066e006c42386a10d521a641aa82991a2d008e00f86a10d52008c1aa80ec8047004485c401f8022006400f82b9108d008600c84131b3a2d6a00fc011003226aa00dc7bf0cd60992008c0190036008c008816f03d2087a008c01b0046004c00c8011104e07240e3956f052201a485280c705ba01ac03990771aea069c796401b8026006400888270392071c0e1956f10361aac35086a9053606b412f85f11b3a006c15c82b505625c5c83b80f1026a0c4c45788ab10be213c00f80f710ee3d747b98f7f007e3e3200fc82729821efc085968e8037004c00c80110d561a840d6881b0d52097c6ce88272ade17c40e481c7038600dc00a801b003e132c3df968e803f1aa4355825f0d4206b400c815b07b241dc103401b95924fea008c6ab0d421aa434c801b035a0544008801f00422b2407791fe804307b42768e070901007e35586a1035a054435482b5056207b42768e0702aa0dca00dc6ab0d421aa434c80370022006c0f486a1052a0a4419b956f018e58742768de880371aac35086a90d32004400d8ac909d9006eab781288023481401685f90021004e35586a90032006c0108013004e007c144828d04be05446ce87730b9e177ca5d8126804f004c35086990046009c0f48033005604249024033803203e40f790b480570064013814b03d20f04148802900261a8434c92048053378c19440278026008c00d8019043e01640b5402382064efa009c0191356008c00d86a10d5200640f4814b07820a5414b802706e600a40608355012a3ed400981f90c4a38ca014c019108d009e35586a10d521a6400c948f02ba211a011c01b00421aac354801f04be36742e780848037006c0e48084803700642e780230036009c01b809b1355009e2e780230d561aa400c841300560a4c027401b8d561aa400f801a80470ef4209828703d1008600c8021004617fc68d40238006006404e4021803200e40018019013a346c35586a10d521a640f8815d21690066011801902ee040c25e81f2803312f401180190082556c042803303be00842f180270d8207d41d28507093214fcc1982f1216611ec3308148804f010400c80332ab6008c04281df0042178c37185bf006e00541b583651f9e022c6c4802705361b0c0c482b908260b6c025829d084a058c03d960f023200a2025cdf31cd6080c6c94029b01e0b6c14d80452db2372c0b287bd23b215eca4a80772995009e1b2835f0dc607a4b4d80c101861f7c0a0808d0052009c03d845f099d00868cc87dd006e008c00a91d50d86062415c84130dca097c0b1802103690106042804b0f1e00dc3b9802300ce04842938597212a04dc0fb83b700820ce450a8449098a005203bc4b70aae4552033c0190046028c01b877306ca0874330836b01161f7c0f48143053e02e401d809103b63a8a025cedf09f100662ef804b0dc21f6c011803700ce021445f84110032091436186c100e3) (ReplayFast.packedGroup 5 0x14fc2d0985f01fa113412f80b9091a132c6ce829f0446011400d401d802212f401180070006001464b85d3007a16f40ea87dd0126047400981510ee607a41b580bb04be367400e8d1f00c644b200ec0230006074c0e78007000a325c2e980190bae05443b987dd0026580c1af808d058636ec00881e901720a7c2de825f1b3a024c05d836b095a075429f801ba0363e6488790bb21f6450c89b815f01d6047a008c4bd0046001c0018005192e174c01e85d70b7a1f74049801302a243a4a3c96db002a01e412f835f2c063674046811502c20924b67805c800b000c003811d0032008c00981510ee600143ee8199002207540e981cf0ba616f400d81e904220d7c1b596030d86367404682c302fe10ec0c3824b086211342ad401b800600142de8023097a174c0de80070002005429f82f28023175c002c003000e04740cf80a1013e004400d8005068a01c2002c4bd000a000c003811d033e028404f801106a2114c00982a70046178a00dc0030026001c08e819f0142001404f801108a60d4415384bd00465ddc2f14011800e00140a8873d0e8e3b7c387801100ea05bc74b401186d6020a002c003000e04740cf80a1004624f400881d5002a07a410880810009004600d8003000e04740cf80a1127a004c0a8877300221cf43a3801d0b2e425449d845d1c05007601184bd0bc5004600d84bd0006001c08e819f0142027c011801302a21dcc2f1878f2666165c008401b8006001c08e819f014224f4b018014800f05440098023097a006c1ce80190ee6000c0de81d5000e007400a86c1091a007c01286e50dc636742f189470f1e0c82012c01302a21dcc00182d905ea0af43d78710803f0544009802300360e7400c801d002a123400181d303aa06f43a48edf010e0dd43df8d9d080a01f200ec0230006074c0ea81e9258636747518023097a000c0ea81d303d24b0c6ce86c3003605441ab801d000e17f40de80190026007c3d5878f007a178c1e19193000a1424073401f8046000c0ea81d303d24b0c6ce8151000e06f43b98321265900760038023097a006c00981510ee6000c3e087b11dbe08f40cf801d03d2165c00285e2803b000c00380130046006c3e08edf0f6206f402640078046000c0ea81bd02a2004c00d839d00321f740cc85bb0b7a007c3d8805700da001c02d801526123674246801c803f12f401185d3007a006c00980db000606f40ea81d302a2615c00084cb03d243a400f40238026000c0ea88be80430754001401b800606f400d8003039e07a4361820902a200843b8820529420ae43a487430e9e0cec110828f04be10946ce841323ee1b7c125855a8043))) (q (ReplayFast.packedGroup 4 0xcc4054820f0299002600b8005097a000c0cd800100a20f1406f879d001a0024c2b400d800a1f7c27082388013005c00284bd0006066c3ef800100a20f1406f82512db6073c0e983bf0ee600240c7960302b2050c3c684550b422504227802f00d2222c0698b7d1876310c61e8181186d002600b977880031e6400b8005097a000c0cd8193032e0cdc3b980210002093c00486f92d1a1c14385870f00261e74008842b03a6073c06f84eb09a61644007818f0f82378c6f08f69175e4a74069800c801f005c00187cb1f3e580c0074011800a554c008401380be0012004c005066e1f7c09b80010042005c00284bd0006066c3b981d301be032c0348009248a5b6c00a81b3031e580c3e54009800a032c33097d70c6d000600b8005000e12f400187730e821e343c787a70f5200041e280090a8a489c002800303361f7c0e980df0dc6118c49687148013005c0028007097a000c0cd80210f1e1eac3d4879d00265b6c00083c50f4e1e343ef86f90e0a1c3c0ce8dbd025e47c40e981cf01be05e401a8dbb01e63e7c2bd84d32c42214c41f8e0f04c20dac0044013800a000c00b84bd00020f143ef82510bc500462958030800f15ac07c4005800606f40038003000a325c3ee8019004612f4009815103aa074c0e785d30b7a0044256801d0002) (q (ReplayFast.packedGroup 2 0x1441e283bf000e11bc03f80610b2e01e425a80bf0dca0c8cbf24007800a001c0018017000201441df83c50f3212f40cd87df03a6073c06f86e304a25b6c00480cb085a0154b0e80690d5e18dcbeb91c927da1c646c084f3001e0cc45d683310152003479e85211e01003e5cb83d717322e7c93781d0801b) (ReplayFast.packedGroup 0 0xb006e00140c48017097a02140028003032e0cdc3b980170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39968 : (runProg 6 (evenMask 217) (s39968,get4 s39968 0) p39968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h106 h110 h111 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39968 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3233 u64 64),Z7197,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4230,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1564,Z5311,Z1564,Z1564⟩,⟨Z2497,Z6300,Z2497,Z2497⟩⟩,⟨⟨(R u68 Z173 68),Z3470,(R Z7443 u64 64),(R u68 Z173 68)⟩,⟨(R u53 Z1033 53),(R (R Z4450 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1854 68),(R (R Z5509 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),(R (R Z6518 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3686,(R (R Z7674 u46 46) u110 110),(R u68 Z367 68)⟩,⟨Z1176,(R Z4773 u78 78),Z1176,Z1176⟩,⟨(R Z2053 u56 56),(R (R Z5644 u32 32) u96 96),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2898 120),(R (R Z6760 u46 46) u110 110),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z592 68),Z3878,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1358,(R Z5095 u91 91),Z1358,Z1358⟩,⟨Z2247,Z6062,Z2247,Z2247⟩,⟨(R u57 Z3011 57),(R (R Z6955 u46 46) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z3301 120),(R (R Z7274 u46 46) u110 110),(R u65 Z26 65)⟩,⟨Z899,Z4306,Z899,Z899⟩,⟨(R u65 Z1703 65),(R (R Z5351 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6344,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z219 65),Z3534,(R Z7500 u64 64),(R u65 Z219 65)⟩,⟨Z1090,Z4490,Z1090,Z1090⟩,⟨(R u117 Z1909 117),Z5552,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2745 117),(R (R Z6586 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3733,(R (R (R Z7729 u46 46) u64 64) u110 110),(R u65 Z422 65)⟩,⟨(R u120 Z1215 120),(R (R Z4812 u78 78) u91 91),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u57 Z2097 57),Z5736,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2917 57),Z6794,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z653,(R (R Z3990 u78 78) u91 91),Z653,Z653⟩,⟨(R (R Z1441 u91 91) u96 96),Z5136,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u106 Z2282 106),Z6130,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3075 u64 64),(R (R Z7027 u46 46) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3355,(R (R Z7328 u46 46) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z956,(R Z4362 u91 91),Z956,Z956⟩,⟨Z1761,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1761,Z1761⟩,⟨Z2660,Z6410,Z2660,Z2660⟩⟩,⟨⟨(R Z279 u78 78),Z3579,(R (R Z7548 u46 46) u110 110),(R Z279 u78 78)⟩,⟨Z1116,Z4596,Z1116,Z1116⟩,⟨Z1963,(R (R Z5593 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6646,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u106 Z476 106),Z3786,(R Z7790 u64 64),(R u106 Z476 106)⟩,⟨(R Z1282 u91 91),(R Z4850 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2178 106),Z5841,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2937 121),Z6839,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4122,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1478,(R Z5219 u91 91),Z1478,Z1478⟩,⟨(R Z2346 u110 110),Z6190,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3097,(R (R Z7078 u46 46) u110 110),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3417,(R (R Z7393 u46 46) u110 110),(R u4 Z154 4)⟩,⟨(R u4 Z990 4),(R (R Z4426 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1816,(R Z5479 u91 91),Z1816,Z1816⟩,⟨(R u120 Z2697 120),Z6462,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u79 Z327 79),Z3635,Z7613,(R u79 Z327 79)⟩,⟨Z1137,Z4682,Z1137,Z1137⟩,⟨(R u111 Z2005 111),(R (R Z5623 u32 32) u96 96),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6710 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z555 4),Z3840,(R (R Z7844 u46 46) u110 110),(R u4 Z555 4)⟩,⟨Z1322,(R Z4891 u78 78),Z1322,Z1322⟩,⟨Z2217,Z5996,Z2217,Z2217⟩,⟨(R u121 Z2973 121),Z6901,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z758,Z4172,Z758,Z758⟩,⟨Z1510,(R (R Z5244 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6246,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3158,(R Z7127 u64 64),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u111 Z3243 111),(R (R Z7223 u46 46) u110 110),(R u1 Z13 1)⟩,⟨Z869,(R (R Z4261 u32 32) u96 96),Z869,Z869⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5320 u91 91),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2506 u110 110),Z6314,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u1 Z180 1),Z3488,(R (R Z7457 u46 46) u110 110),(R u1 Z180 1)⟩,⟨(R u117 Z1056 117),(R (R Z4459 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),(R (R Z5514 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2731 53),Z6534,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3692,Z7688,(R u68 Z377 68)⟩,⟨Z1180,(R Z4779 u78 78),Z1180,Z1180⟩,⟨(R u120 Z2062 120),(R (R Z5651 u32 32) u96 96),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2902 120),Z6768,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z607,Z3882,Z607,Z607⟩,⟨Z1367,Z5106,Z1367,Z1367⟩,⟨Z2261,Z6078,Z2261,Z2261⟩,⟨(R u57 Z3015 57),(R (R Z6978 u46 46) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3313 u96 96),(R Z7286 u64 64),(R u65 Z30 65)⟩,⟨Z911,(R (R (R Z4317 u32 32) u91 91) u96 96),Z911,Z911⟩,⟨Z1724,Z5388,Z1724,Z1724⟩,⟨Z2608,Z6354,Z2608,Z2608⟩⟩,⟨⟨Z248,Z3543,Z7510,Z248⟩,⟨Z1100,Z4520,Z1100,Z1100⟩,⟨(R u117 Z1917 117),Z5559,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2750 117),(R Z6600 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3739,(R Z7740 u64 64),(R u65 Z430 65)⟩,⟨(R Z1229 u96 96),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5793,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2922 57),(R (R Z6802 u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z658,(R (R (R Z3998 u32 32) u78 78) u96 96),Z658,Z658⟩,⟨(R (R Z1445 u91 91) u96 96),Z5158,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2293,Z6146,Z2293,Z2293⟩,⟨Z3084,Z7042,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3373,Z7344,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4372 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1777,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1777,Z1777⟩,⟨Z2666,Z6422,Z2666,Z2666⟩⟩,⟨⟨Z297,Z3585,(R (R Z7574 u46 46) u110 110),Z297⟩,⟨Z1120,Z4620,Z1120,Z1120⟩,⟨(R Z1972 u110 110),(R (R Z5599 u32 32) u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2786 117),(R (R Z6658 u46 46) u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3794,Z7803,(R Z514 u15 15)⟩,⟨Z1299,(R Z4856 u78 78),Z1299,Z1299⟩,⟨(R (R u106 Z2185 106) u110 110),Z5852,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2941 121),(R Z6855 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4136,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1487,Z5224,Z1487,Z1487⟩,⟨(R u111 Z2432 111),Z6202,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3101,Z7086,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3424,Z7401,(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),(R (R Z4436 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R Z5485 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2701,(R (R Z6478 u46 46) u110 110),Z2701,Z2701⟩⟩,⟨⟨(R u4 Z339 4),Z3642,(R (R Z7628 u46 46) u110 110),(R u4 Z339 4)⟩,⟨Z1146,Z4708,Z1146,Z1146⟩,⟨(R u111 Z2012 111),(R (R Z5627 u32 32) u96 96),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2844 117),Z6722,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3859,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1330,(R Z4897 u78 78),Z1330,Z1330⟩,⟨Z2223,(R (R Z6014 u46 46) u110 110),Z2223,Z2223⟩,⟨(R u121 Z2977 121),(R (R Z6913 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4186,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1520,Z5261,Z1520,Z1520⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6266,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7136 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u111 Z3256 111),(R (R Z7244 u46 46) u110 110),(R u1 Z17 1)⟩,⟨Z882,Z4270,Z882,Z882⟩,⟨(R u79 Z1599 79),(R (R Z5341 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6322,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3495,(R Z7473 u64 64),(R u65 Z202 65)⟩,⟨(R u117 Z1064 117),(R (R Z4465 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,(R (R Z5519 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6546,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z387,Z3718,(R Z7704 u64 64),Z387⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R u120 Z2070 120),Z5687,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2906 120),(R (R Z6775 u46 46) u110 110),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R Z620 u15 15),Z3886,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1398,(R (R Z5118 u32 32) u96 96),Z1398,Z1398⟩,⟨(R Z2268 u42 42),(R (R Z6086 u46 46) u110 110),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3036 121),(R Z6991 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3331,Z7296,(R u65 Z34 65)⟩,⟨Z916,(R Z4326 u91 91),Z916,Z916⟩,⟨(R u106 Z1740 106),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2623,Z6374,Z2623,Z2623⟩⟩,⟨⟨Z254,Z3550,(R (R Z7518 u46 46) u110 110),Z254⟩,⟨Z1104,Z4530,Z1104,Z1104⟩,⟨Z1937,Z5571,Z1937,Z1937⟩,⟨(R u53 Z2758 53),Z6610,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z446,Z3759,(R (R Z7759 u46 46) u110 110),Z446⟩,⟨(R u57 Z1244 57),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2125 121),Z5802,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),(R (R Z6814 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z666,(R Z4004 u78 78),Z666,Z666⟩,⟨Z1469,Z5176,Z1469,Z1469⟩,⟨(R (R Z2318 u46 46) u47 47),Z6162,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3088,Z7058,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3384,Z7357,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),Z4390,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,(R Z5457 u91 91),Z1789,Z1789⟩,⟨Z2675,Z6432,Z2675,Z2675⟩⟩,⟨⟨(R Z306 u15 15),Z3593,(R (R Z7584 u46 46) u110 110),(R Z306 u15 15)⟩,⟨Z1124,Z4642,Z1124,Z1124⟩,⟨(R Z1976 u110 110),(R (R Z5605 u32 32) u96 96),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2806,(R (R Z6674 u46 46) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z520 79),Z3801,(R (R (R Z7814 u46 46) u64 64) u110 110),(R u79 Z520 79)⟩,⟨Z1310,(R Z4873 u78 78),Z1310,Z1310⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R Z6873 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4142,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1498,Z5234,Z1498,Z1498⟩,⟨(R u111 Z2438 111),Z6216,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7098,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3430,(R (R Z7419 u46 46) u110 110),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R (R Z4440 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R Z5489 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2707,Z6494,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z346 4),Z3651,Z7641,(R u4 Z346 4)⟩,⟨Z1157,(R Z4756 u78 78),Z1157,Z1157⟩,⟨Z2026,(R (R Z5632 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u120 Z2890 120),Z6732,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z577 68),Z3864,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1337,(R (R Z5060 u32 32) u96 96),Z1337,Z1337⟩,⟨(R u111 Z2228 111),Z6034,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2981 121),Z6920,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z793 79),Z4198,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1544,Z5277,Z1544,Z1544⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6278 u46 46) u110 110),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3199,(R (R Z7154 u46 46) u110 110),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3292 120),(R Z7256 u64 64),(R u65 Z22 65)⟩,⟨Z890,Z4286,Z890,Z890⟩,⟨(R u65 Z1689 65),(R (R Z5346 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6332,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z212 65),Z3503,(R (R Z7484 u46 46) u110 110),(R u65 Z212 65)⟩,⟨Z1070,Z4470,Z1070,Z1070⟩,⟨(R u117 Z1900 117),Z5531,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2741 117),Z6562,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3727,(R Z7722 u64 64),(R u1 Z405 1)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4806 u78 78) u91 91),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u120 Z2076 120),Z5722,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2910 120),Z6784,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u79 Z640 79),(R Z3978 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1419 u32 32),(R (R Z5122 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2272 106),Z6106,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3052,(R (R Z7005 u46 46) u110 110),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3341,(R Z7306 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R Z4346 u91 91),Z940,Z940⟩,⟨(R u106 Z1749 106),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2647,Z6394,Z2647,Z2647⟩⟩,⟨⟨Z270,Z3568,(R Z7530 u64 64),Z270⟩,⟨Z1110,Z4546,Z1110,Z1110⟩,⟨Z1951,(R (R Z5589 u32 32) u96 96),Z1951,Z1951⟩,⟨(R u53 Z2762 53),(R Z6626 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3776,(R (R Z7778 u46 46) u110 110),(R Z464 u42 42)⟩,⟨(R u121 Z1270 121),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2166 106),Z5823,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2933 121),(R Z6828 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4028 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1473,(R Z5210 u91 91),Z1473,Z1473⟩,⟨(R u111 Z2332 111),Z6176,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3092,Z7071,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3390,(R Z7369 u64 64),(R u4 Z150 4)⟩,⟨(R u4 Z984 4),Z4402,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1808,(R Z5473 u91 91),Z1808,Z1808⟩,⟨(R Z2691 u56 56),Z6450,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u79 Z316 79),Z3611,(R (R Z7593 u46 46) u110 110),(R u79 Z316 79)⟩,⟨Z1128,Z4668,Z1128,Z1128⟩,⟨(R Z1998 u47 47),(R (R Z5618 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2820 53),(R (R Z6694 u46 46) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z546,Z3830,(R (R (R Z7829 u46 46) u64 64) u110 110),Z546⟩,⟨Z1316,(R Z4883 u78 78),Z1316,Z1316⟩,⟨(R Z2212 u47 47),Z5982,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2950 57),Z6888,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4158,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1506,(R (R Z5239 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6230 u64 64),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7117 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3451,(R (R Z7430 u46 46) u110 110),(R u68 Z169 68)⟩,⟨Z1023,(R (R Z4444 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1838 4),(R Z5501 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),Z6502,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3675,(R Z7651 u64 64),(R u4 Z353 4)⟩,⟨Z1163,(R Z4765 u78 78),Z1163,Z1163⟩,⟨Z2034,(R (R Z5637 u32 32) u96 96),Z2034,Z2034⟩,⟨(R u120 Z2894 120),Z6739,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z586 68),Z3874,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1346,Z5080,Z1346,Z1346⟩,⟨(R u111 Z2234 111),Z6046,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3001 57),Z6940,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4206,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5292,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2487 111),(R Z6292 u64 64),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R Z3208 u110 110),(R (R (R Z7169 u46 46) u64 64) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3234 u47 47) u64 64),(R (R Z7198 u46 46) u110 110),(R u1 Z10 1)⟩,⟨(R u65 Z854 65),Z4236,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1566,Z5312,Z1566,Z1566⟩,⟨Z2498,Z6302,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z174 68),Z3471,Z7444,(R u68 Z174 68)⟩,⟨(R u53 Z1036 53),(R (R Z4452 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1857 68),(R (R Z5510 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2726 53),(R (R Z6520 u46 46) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3689,(R (R Z7678 u46 46) u110 110),(R u68 Z371 68)⟩,⟨Z1177,(R Z4775 u78 78),Z1177,Z1177⟩,⟨(R Z2055 u56 56),(R (R Z5645 u32 32) u96 96),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2899 120),(R Z6763 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z595,Z3879,Z595,Z595⟩,⟨Z1363,(R Z5099 u91 91),Z1363,Z1363⟩,⟨Z2248,Z6066,Z2248,Z2248⟩,⟨(R u57 Z3012 57),(R (R Z6967 u46 46) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3302,(R (R Z7279 u46 46) u110 110),(R u65 Z27 65)⟩,⟨Z901,Z4309,Z901,Z901⟩,⟨Z1706,Z5355,Z1706,Z1706⟩,⟨Z2601,(R Z6346 u64 64),Z2601,Z2601⟩⟩,⟨⟨Z225,Z3536,Z7501,Z225⟩,⟨Z1093,Z4502,Z1093,Z1093⟩,⟨(R u117 Z1911 117),Z5553,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2747 117),(R (R Z6588 u46 46) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3735,Z7734,(R u65 Z424 65)⟩,⟨(R u120 Z1218 120),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u57 Z2100 57),Z5742,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2918 57),Z6795,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z654,(R (R Z3992 u78 78) u91 91),Z654,Z654⟩,⟨(R (R Z1442 u91 91) u96 96),Z5139,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u106 Z2284 106),Z6134,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3076,(R (R Z7032 u46 46) u110 110),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3357,Z7334,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z964 u91 91),(R Z4368 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1765,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1765,Z1765⟩,⟨Z2661,Z6414,Z2661,Z2661⟩⟩,⟨⟨(R Z280 u78 78),Z3581,(R (R Z7562 u46 46) u110 110),(R Z280 u78 78)⟩,⟨Z1117,Z4602,Z1117,Z1117⟩,⟨Z1966,(R (R Z5595 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6650 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u106 Z482 106),Z3787,(R (R Z7792 u46 46) u110 110),(R u106 Z482 106)⟩,⟨Z1288,(R Z4851 u78 78),Z1288,Z1288⟩,⟨(R u106 Z2182 106),Z5842,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2938 121),(R (R Z6844 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4126,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1479,(R Z5220 u91 91),Z1479,Z1479⟩,⟨(R u111 Z2428 111),Z6194,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3098,(R Z7081 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3418,(R (R (R Z7394 u46 46) u64 64) u110 110),(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R (R Z4433 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1817,(R Z5481 u91 91),Z1817,Z1817⟩,⟨(R u120 Z2698 120),Z6466,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z330,Z3637,(R (R Z7619 u46 46) u110 110),Z330⟩,⟨Z1138,Z4686,Z1138,Z1138⟩,⟨(R u111 Z2008 111),(R (R Z5624 u32 32) u96 96),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6716,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z557 4),Z3841,(R (R (R Z7845 u46 46) u64 64) u110 110),(R u4 Z557 4)⟩,⟨Z1325,(R Z4892 u78 78),Z1325,Z1325⟩,⟨(R u111 Z2220 111),Z6002,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2974 121),Z6902,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z771,Z4178,Z771,Z771⟩,⟨Z1517,(R (R Z5245 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u111 Z2448 111),Z6254,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3176,Z7128,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u111 Z3245 111),(R Z7226 u64 64),(R u1 Z14 1)⟩,⟨Z873,(R (R Z4262 u32 32) u96 96),Z873,Z873⟩,⟨(R u79 Z1593 79),(R (R Z5327 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6316,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z3489,(R Z7460 u64 64),(R u1 Z181 1)⟩,⟨(R u117 Z1058 117),(R (R Z4461 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),(R (R Z5515 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),Z6536,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3694,(R (R Z7693 u46 46) u110 110),(R u68 Z378 68)⟩,⟨Z1181,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1181,Z1181⟩,⟨(R u120 Z2064 120),(R (R Z5652 u32 32) u96 96),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 Z2903 120),Z6769,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z608,Z3883,Z608,Z608⟩,⟨Z1394,Z5108,Z1394,Z1394⟩,⟨(R Z2264 u42 42),Z6080,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3026 121),(R Z6981 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,(R (R Z7288 u46 46) u110 110),(R u65 Z31 65)⟩,⟨Z913,(R (R (R Z4318 u32 32) u91 91) u96 96),Z913,Z913⟩,⟨(R Z1734 u42 42),Z5390,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2609,Z6358,Z2609,Z2609⟩⟩,⟨⟨Z249,Z3545,(R Z7511 u64 64),Z249⟩,⟨Z1101,Z4522,Z1101,Z1101⟩,⟨Z1919,Z5565,Z1919,Z1919⟩,⟨(R u117 Z2751 117),Z6602,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3741,(R (R Z7744 u46 46) u110 110),(R u65 Z431 65)⟩,⟨Z1235,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5794,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2926 57),(R Z6805 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z660,(R (R (R Z3999 u32 32) u78 78) u96 96),Z660,Z660⟩,⟨(R Z1446 u96 96),Z5163,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2295,Z6150,Z2295,Z2295⟩,⟨Z3085,Z7048,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3375,(R (R Z7349 u46 46) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z969 u91 91),Z4374,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1782,(R Z5446 u91 91),Z1782,Z1782⟩,⟨Z2668,Z6426,Z2668,Z2668⟩⟩,⟨⟨(R Z302 u15 15),Z3586,Z7576,(R Z302 u15 15)⟩,⟨Z1121,Z4624,Z1121,Z1121⟩,⟨Z1973,(R (R Z5600 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u117 Z2787 117),Z6666,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3795,Z7806,(R Z515 u15 15)⟩,⟨Z1300,(R Z4857 u78 78),Z1300,Z1300⟩,⟨(R u106 Z2186 106),Z5954,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2942 121),(R (R Z6859 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4137 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1495,Z5226,Z1495,Z1495⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6206,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3102,(R (R Z7091 u46 46) u110 110),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3425,(R (R Z7407 u46 46) u110 110),(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),(R (R Z4437 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R Z5486 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2703 120),(R (R Z6480 u46 46) u110 110),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3644,(R (R (R Z7629 u46 46) u64 64) u110 110),(R u4 Z340 4)⟩,⟨Z1151,Z4722,Z1151,Z1151⟩,⟨(R u111 Z2014 111),(R (R Z5629 u32 32) u96 96),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2845 117),Z6725,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3860,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1331,(R Z4901 u78 78),Z1331,Z1331⟩,⟨Z2224,(R (R Z6016 u46 46) u110 110),Z2224,Z2224⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6916 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4188,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1531,Z5263,Z1531,Z1531⟩,⟨(R (R Z2476 u46 46) u47 47),Z6270,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7141 u46 46) u110 110),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u111 Z3257 111),(R Z7247 u64 64),(R u1 Z18 1)⟩,⟨Z885,Z4272,Z885,Z885⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5343 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6326,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3498,(R (R Z7475 u46 46) u110 110),(R u65 Z206 65)⟩,⟨(R u117 Z1065 117),(R (R Z4466 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),(R (R Z5520 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),Z6550,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3719,(R (R Z7708 u46 46) u110 110),(R u1 Z389 1)⟩,⟨(R Z1205 u56 56),(R (R Z4802 u78 78) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2071,Z5688,Z2071,Z2071⟩,⟨(R u120 Z2907 120),Z6781,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z3922 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1404,(R (R Z5119 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u106 Z2269 106),(R (R Z6088 u46 46) u110 110),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3037 121),Z6992,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨Z35,Z3335,Z7297,Z35⟩,⟨Z917,(R Z4334 u91 91),Z917,Z917⟩,⟨(R u106 Z1743 106),(R Z5424 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,Z6378,Z2634,Z2634⟩⟩,⟨⟨Z257,Z3563,(R Z7521 u64 64),Z257⟩,⟨Z1105,Z4534,Z1105,Z1105⟩,⟨(R Z1945 u46 46),Z5576,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2759 53),Z6612,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z452,Z3762,(R (R Z7764 u46 46) u110 110),Z452⟩,⟨(R u57 Z1245 57),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),Z5816,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2930 121),(R Z6817 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z669,(R Z4008 u78 78),Z669,Z669⟩,⟨Z1470,(R (R Z5195 u32 32) u96 96),Z1470,Z1470⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6166 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3089,Z7059,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3385,(R (R Z7358 u46 46) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),Z4394,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1799,(R Z5461 u91 91),Z1799,Z1799⟩,⟨Z2681,(R (R Z6434 u46 46) u110 110),Z2681,Z2681⟩⟩,⟨⟨(R Z307 u15 15),Z3594,Z7586,(R Z307 u15 15)⟩,⟨Z1125,Z4648,Z1125,Z1125⟩,⟨Z1977,(R (R Z5606 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u53 Z2817 53),Z6682,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3803,Z7818,(R u79 Z526 79)⟩,⟨Z1311,(R Z4874 u78 78),Z1311,Z1311⟩,⟨Z2193,Z5970,Z2193,Z2193⟩,⟨Z2946,(R (R Z6874 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4144,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1499,(R (R Z5235 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u111 (R u79 Z2440 79) 111),(R (R Z6218 u46 46) u110 110),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7103 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3441,Z7421,(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R (R Z4441 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),(R Z5492 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2709 120),Z6496,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3671,(R Z7642 u64 64),(R u4 Z347 4)⟩,⟨Z1158,(R Z4759 u78 78),Z1158,Z1158⟩,⟨Z2030,(R (R Z5633 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u120 Z2891 120),Z6733,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z580 68),Z3866,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1338,Z5066,Z1338,Z1338⟩,⟨Z2230,Z6038,Z2230,Z2230⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6923,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4201 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5285,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6280 u46 46) u110 110),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3205 u110 110),(R (R Z7159 u46 46) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3295 120),(R (R Z7261 u46 46) u110 110),(R u65 Z23 65)⟩,⟨Z892,Z4290,Z892,Z892⟩,⟨(R u65 Z1692 65),(R (R Z5347 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R (R Z6334 u46 46) u110 110),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z213 65),Z3505,(R (R (R Z7485 u46 46) u64 64) u110 110),(R u65 Z213 65)⟩,⟨Z1076,Z4478,Z1076,Z1076⟩,⟨(R u117 Z1903 117),Z5533,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),(R Z6568 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3729,(R (R Z7723 u46 46) u110 110),(R u65 Z415 65)⟩,⟨Z1209,(R (R Z4808 u78 78) u91 91),Z1209,Z1209⟩,⟨Z2078,Z5727,Z2078,Z2078⟩,⟨(R u120 Z2911 120),Z6787,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u79 Z641 79),(R Z3982 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1420 u32 32),(R (R Z5124 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,Z6110,Z2278,Z2278⟩,⟨Z3072,(R Z7008 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3351,(R (R Z7316 u46 46) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨Z941,(R Z4350 u91 91),Z941,Z941⟩,⟨Z1750,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1750,Z1750⟩,⟨Z2648,(R Z6398 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R Z275 u78 78),Z3570,(R (R Z7535 u46 46) u110 110),(R Z275 u78 78)⟩,⟨Z1113,Z4552,Z1113,Z1113⟩,⟨Z1954,(R (R Z5590 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u53 Z2763 53),Z6630,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z466 u42 42),Z3778,(R (R Z7783 u46 46) u110 110),(R Z466 u42 42)⟩,⟨(R u121 Z1271 121),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2171 106),Z5831,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2934 121),Z6830,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4032 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1474,(R Z5214 u91 91),Z1474,Z1474⟩,⟨(R u111 Z2334 111),Z6178,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3093,Z7072,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3412,(R (R Z7384 u46 46) u110 110),(R u4 Z151 4)⟩,⟨(R u4 Z986 4),(R (R Z4421 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1813,(R Z5474 u91 91),Z1813,Z1813⟩,⟨(R Z2692 u56 56),Z6454,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u79 Z321 79),Z3613,Z7597,(R u79 Z321 79)⟩,⟨Z1129,Z4669,Z1129,Z1129⟩,⟨(R Z2001 u47 47),(R (R Z5619 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2821 53),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3833,Z7835,(R u4 Z548 4)⟩,⟨Z1317,(R Z4884 u78 78),Z1317,Z1317⟩,⟨Z2213,Z5986,Z2213,Z2213⟩,⟨(R u57 Z2951 57),Z6889,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4160,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1507,(R (R Z5240 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u111 Z2444 111),Z6234,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7119,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3456,(R Z7433 u64 64),(R u68 Z170 68)⟩,⟨(R u53 Z1027 53),(R (R Z4445 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),(R Z5506 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),Z6510,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3679,(R (R Z7656 u46 46) u110 110),(R u68 Z361 68)⟩,⟨Z1166,(R Z4766 u78 78),Z1166,Z1166⟩,⟨Z2035,(R (R Z5638 u32 32) u96 96),Z2035,Z2035⟩,⟨(R u120 Z2895 120),(R (R Z6744 u46 46) u110 110),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z587 68),Z3875,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1347,Z5081,Z1347,Z1347⟩,⟨Z2235,Z6050,Z2235,Z2235⟩,⟨(R u57 Z3002 57),(R (R Z6942 u46 46) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4210,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1551 u78 78),Z5293,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 Z2488 111),Z6294,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨(R Z3209 u110 110),Z7179,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3235 u47 47) u64 64),(R Z7201 u64 64),(R u1 Z11 1)⟩,⟨Z859,Z4252,Z859,Z859⟩,⟨Z1568,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1568,Z1568⟩,⟨Z2499,Z6306,Z2499,Z2499⟩⟩,⟨⟨Z175,Z3472,(R (R Z7449 u46 46) u110 110),Z175⟩,⟨(R u53 Z1038 53),(R (R Z4457 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R (R Z5512 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),Z6526,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3690,(R (R Z7683 u46 46) u110 110),(R u68 Z372 68)⟩,⟨Z1178,(R Z4776 u78 78),Z1178,Z1178⟩,⟨(R Z2056 u56 56),(R (R Z5646 u32 32) u96 96),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2900 120),Z6764,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z599,Z3880,Z599,Z599⟩,⟨Z1364,(R (R Z5102 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2249,Z6068,Z2249,Z2249⟩,⟨(R u57 Z3013 57),(R Z6970 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u120 Z3304 120),(R Z7282 u64 64),(R u65 Z28 65)⟩,⟨Z905,Z4310,Z905,Z905⟩,⟨Z1712,Z5356,Z1712,Z1712⟩,⟨Z2602,(R Z6348 u64 64),Z2602,Z2602⟩⟩,⟨⟨Z228,Z3538,Z7504,Z228⟩,⟨Z1097,Z4506,Z1097,Z1097⟩,⟨(R u117 Z1913 117),Z5556,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),Z6594,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3737,(R (R Z7737 u46 46) u110 110),(R u65 Z427 65)⟩,⟨(R u120 Z1221 120),(R Z4819 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u57 Z2102 57),Z5752,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),Z6796,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z655,(R Z3994 u78 78),Z655,Z655⟩,⟨(R (R Z1443 u91 91) u96 96),Z5141,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2285,Z6136,Z2285,Z2285⟩,⟨(R Z3077 u64 64),(R (R (R Z7033 u46 46) u64 64) u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3359,(R (R Z7339 u46 46) u110 110),Z88⟩,⟨Z966,(R (R Z4369 u32 32) u96 96),Z966,Z966⟩,⟨Z1770,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1770,Z1770⟩,⟨Z2662,Z6416,Z2662,Z2662⟩⟩,⟨⟨Z281,Z3582,(R (R (R Z7563 u46 46) u64 64) u110 110),Z281⟩,⟨Z1118,Z4610,Z1118,Z1118⟩,⟨Z1969,(R (R Z5596 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u117 Z2784 117),Z6654,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3789,(R (R (R Z7793 u46 46) u64 64) u110 110),(R Z487 u78 78)⟩,⟨Z1289,(R Z4853 u78 78),Z1289,Z1289⟩,⟨(R (R u106 Z2183 106) u110 110),Z5845,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2939 121),(R Z6847 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4130 u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1481,(R Z5221 u91 91),Z1481,Z1481⟩,⟨(R u111 Z2429 111),Z6198,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3099,Z7083,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3420,Z7398,(R u68 Z159 68)⟩,⟨(R u68 Z1002 68),(R (R Z4434 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,(R Z5482 u91 91),Z1818,Z1818⟩,⟨(R u120 Z2699 120),Z6470,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z334,Z3639,(R (R Z7623 u46 46) u110 110),Z334⟩,⟨Z1141,Z4690,Z1141,Z1141⟩,⟨Z2010,(R (R Z5625 u32 32) u96 96),Z2010,Z2010⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6718,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z560 4),Z3854,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1326,(R Z4893 u78 78),Z1326,Z1326⟩,⟨(R u111 Z2221 111),Z6006,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6907,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z773,Z4182,Z773,Z773⟩,⟨Z1518,(R (R Z5246 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2454,Z6258,Z2454,Z2454⟩,⟨(R (R Z3179 u46 46) u64 64),Z7132,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u111 Z3247 111),(R (R Z7234 u46 46) u110 110),(R u1 Z15 1)⟩,⟨Z877,(R (R Z4264 u32 32) u96 96),Z877,Z877⟩,⟨Z1594,Z5331,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6318,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3491,(R (R Z7464 u46 46) u110 110),(R u1 Z186 1)⟩,⟨(R u117 Z1059 117),(R (R Z4462 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),Z6538,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3696,(R Z7696 u64 64),(R u68 Z379 68)⟩,⟨Z1182,(R Z4797 u78 78),Z1182,Z1182⟩,⟨(R u120 Z2066 120),Z5662,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2904 120),Z6770,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z609,Z3884,Z609,Z609⟩,⟨Z1396,(R (R Z5115 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2266 u42 42),Z6082,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3027 121),Z6983,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3321,(R (R (R Z7289 u46 46) u64 64) u110 110),(R u65 Z32 65)⟩,⟨Z914,(R (R (R Z4320 u32 32) u91 91) u96 96),Z914,Z914⟩,⟨(R Z1736 u42 42),Z5394,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2611,Z6362,Z2611,Z2611⟩⟩,⟨⟨Z250,Z3546,Z7513,Z250⟩,⟨Z1102,Z4526,Z1102,Z1102⟩,⟨Z1924,Z5566,Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z6606,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z436,Z3756,(R (R Z7750 u46 46) u110 110),Z436⟩,⟨(R u57 Z1239 57),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5797,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2927 57),Z6806,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z663,(R (R (R Z4000 u32 32) u78 78) u96 96),Z663,Z663⟩,⟨Z1447,Z5165,Z1447,Z1447⟩,⟨Z2313,(R (R Z6154 u46 46) u110 110),Z2313,Z2313⟩,⟨Z3086,(R (R Z7049 u46 46) u110 110),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3376,(R Z7352 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,Z4378,Z970,Z970⟩,⟨Z1787,(R Z5447 u91 91),Z1787,Z1787⟩,⟨Z2669,Z6428,Z2669,Z2669⟩⟩,⟨⟨(R Z303 u15 15),Z3589,(R Z7577 u64 64),(R Z303 u15 15)⟩,⟨Z1122,Z4630,Z1122,Z1122⟩,⟨(R Z1974 u110 110),(R (R Z5601 u32 32) u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2788 117),Z6668,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z517,Z3799,(R (R Z7808 u46 46) u110 110),Z517⟩,⟨Z1302,(R Z4868 u78 78),Z1302,Z1302⟩,⟨(R (R u106 Z2187 106) u110 110),Z5958,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2943 121),(R (R Z6865 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4138 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1496,Z5228,Z1496,Z1496⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6210,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3103,(R Z7094 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3427,Z7409,(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),(R (R Z4438 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),(R Z5487 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2704 120),Z6486,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3647,Z7634,(R u4 Z341 4)⟩,⟨Z1155,(R (R Z4753 u78 78) u91 91),Z1155,Z1155⟩,⟨(R u111 Z2018 111),(R (R Z5630 u32 32) u96 96),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2847 117),(R (R Z6727 u46 46) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3861,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1335,(R Z4903 u78 78),Z1335,Z1335⟩,⟨Z2225,Z6022,Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z6917,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4190,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1533,Z5265,Z1533,Z1533⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6274,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3183 u46 46),(R Z7144 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3259,Z7248,(R u65 Z20 65)⟩,⟨Z887,Z4282,Z887,Z887⟩,⟨(R u1 Z1663 1),(R (R Z5344 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6328,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3500,(R Z7478 u64 64),(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),(R (R Z4467 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),Z5523,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),(R (R Z6554 u46 46) u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3722,(R (R Z7714 u46 46) u110 110),(R u1 Z392 1)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z4804 u78 78) u91 91),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u120 Z2072 120),Z5691,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2908 120),Z6782,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u79 Z638 79),Z3950,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1415 u32 32),(R (R Z5120 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2270 106),Z6094,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3039 121),(R (R Z6997 u46 46) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3337,Z7298,(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,(R Z4338 u91 91),Z935,Z935⟩,⟨Z1744,(R Z5428 u91 91),Z1744,Z1744⟩,⟨Z2635,Z6382,Z2635,Z2635⟩⟩,⟨⟨Z258,Z3564,Z7522,Z258⟩,⟨Z1107,Z4536,Z1107,Z1107⟩,⟨(R Z1948 u46 46),Z5585,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2760 53),(R (R Z6614 u46 46) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z461,Z3763,(R (R (R Z7765 u46 46) u64 64) u110 110),Z461⟩,⟨(R u57 Z1248 57),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z5817,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2931 121),Z6820,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4016 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1471,Z5201,Z1471,Z1471⟩,⟨(R Z2320 u46 46),Z6170,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3090,(R (R Z7064 u46 46) u110 110),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3386,(R Z7361 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),Z4398,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1803,(R Z5462 u91 91),Z1803,Z1803⟩,⟨(R Z2689 u56 56),Z6442,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z310,Z3595,(R Z7587 u64 64),Z310⟩,⟨Z1126,Z4654,Z1126,Z1126⟩,⟨Z1984,(R (R Z5607 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z6684,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3806,(R (R Z7819 u46 46) u110 110),(R u79 Z532 79)⟩,⟨Z1313,(R Z4878 u78 78),Z1313,Z1313⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨(R u57 Z2947 57),(R (R Z6879 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4146,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1500,(R (R Z5236 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u111 Z2441 111),(R (R Z6220 u46 46) u110 110),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7109,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3445,(R Z7422 u64 64),(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),(R (R Z4442 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),(R Z5493 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2710 120),Z6498,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3672,Z7643,(R u4 Z351 4)⟩,⟨Z1160,(R Z4761 u78 78),Z1160,Z1160⟩,⟨Z2031,(R (R Z5635 u32 32) u96 96),Z2031,Z2031⟩,⟨(R u120 Z2892 120),Z6734,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3868,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1339,(R (R Z5075 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u111 Z2232 111),Z6042,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z2999,(R (R Z6928 u46 46) u110 110),Z2999,Z2999⟩⟩,⟨⟨Z811,(R (R Z4202 u32 32) u96 96),Z811,Z811⟩,⟨(R Z1548 u96 96),Z5290,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 Z2485 111),Z6286,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3206,(R (R Z7163 u46 46) u110 110),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3296,(R Z7264 u64 64),(R u65 Z24 65)⟩,⟨Z895,Z4296,Z895,Z895⟩,⟨(R u65 Z1698 65),(R (R Z5349 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,(R (R Z6336 u46 46) u110 110),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z214 65),Z3527,Z7492,(R u65 Z214 65)⟩,⟨Z1087,Z4482,Z1087,Z1087⟩,⟨(R u117 Z1905 117),Z5539,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2743 117),Z6574,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3730,(R Z7726 u64 64),(R u65 Z418 65)⟩,⟨Z1211,(R (R Z4810 u78 78) u91 91),Z1211,Z1211⟩,⟨Z2083,Z5731,Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R (R Z6789 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z644,(R Z3986 u78 78),Z644,Z644⟩,⟨Z1435,(R (R Z5125 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u106 Z2279 106),Z6114,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3073 u64 64),(R (R Z7018 u46 46) u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3352,Z7320,(R u68 (R u65 Z62 65) 68)⟩,⟨Z944,(R Z4352 u91 91),Z944,Z944⟩,⟨(R u106 Z1752 106),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2649,Z6402,Z2649,Z2649⟩⟩,⟨⟨(R Z276 u78 78),Z3575,(R Z7538 u64 64),(R Z276 u78 78)⟩,⟨Z1114,Z4590,Z1114,Z1114⟩,⟨Z1957,(R (R Z5591 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6634,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z469,Z3780,(R Z7786 u64 64),Z469⟩,⟨(R u121 Z1279 121),(R Z4841 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2176 106),Z5836,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2935 121),(R (R Z6835 u46 46) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4042 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1475,(R Z5215 u91 91),Z1475,Z1475⟩,⟨(R u111 Z2336 111),Z6182,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3095,Z7073,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3413,(R Z7387 u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z987 4),(R (R Z4422 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1814,(R Z5476 u91 91),Z1814,Z1814⟩,⟨(R u120 Z2693 120),Z6458,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u79 Z322 79),Z3620,(R (R Z7601 u46 46) u110 110),(R u79 Z322 79)⟩,⟨Z1134,Z4672,Z1134,Z1134⟩,⟨(R Z2002 u47 47),(R (R Z5620 u32 32) u96 96),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2822 53),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3835,(R (R Z7838 u46 46) u110 110),(R u4 Z551 4)⟩,⟨Z1319,(R Z4886 u78 78),Z1319,Z1319⟩,⟨(R Z2215 u47 47),Z5990,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2953 57),Z6892,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4162,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1508,(R (R Z5241 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6238,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7123,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3458,Z7439,(R u68 Z171 68)⟩,⟨(R u53 Z1030 53),(R (R Z4446 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1851 68),(R Z5507 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2723 53),Z6514,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3680,(R Z7659 u64 64),(R u68 Z365 68)⟩,⟨Z1172,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1172,Z1172⟩,⟨Z2045,(R (R Z5641 u32 32) u96 96),Z2045,Z2045⟩,⟨(R u120 Z2896 120),(R Z6747 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z589 68),Z3876,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1349,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1349,Z1349⟩,⟨Z2239,Z6054,Z2239,Z2239⟩,⟨(R u57 Z3003 57),(R Z6945 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4222,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5296,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2489 111),Z6296,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3211,(R (R Z7184 u46 46) u110 110),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3237 u47 47),Z7220,(R u1 Z12 1)⟩,⟨Z864,(R Z4254 u91 91),Z864,Z864⟩,⟨Z1571,(R Z5319 u91 91),Z1571,Z1571⟩,⟨Z2500,Z6310,Z2500,Z2500⟩⟩,⟨⟨(R u1 Z176 1),Z3475,(R Z7452 u64 64),(R u1 Z176 1)⟩,⟨(R u117 Z1053 117),(R (R Z4458 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),(R (R Z5513 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),(R Z6530 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3691,(R (R (R Z7684 u46 46) u64 64) u110 110),(R u68 Z373 68)⟩,⟨Z1179,(R Z4777 u78 78),Z1179,Z1179⟩,⟨(R u120 Z2059 120),(R (R Z5650 u32 32) u96 96),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2901 120),Z6767,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z606,Z3881,Z606,Z606⟩,⟨Z1365,Z5103,Z1365,Z1365⟩,⟨Z2259,Z6074,Z2259,Z2259⟩,⟨(R u57 Z3014 57),Z6976,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z3307 120),(R (R Z7283 u46 46) u110 110),(R u65 Z29 65)⟩,⟨Z908,(R Z4314 u91 91),Z908,Z908⟩,⟨Z1718,Z5387,Z1718,Z1718⟩,⟨Z2607,Z6350,Z2607,Z2607⟩⟩,⟨⟨Z243,Z3540,(R (R Z7508 u46 46) u110 110),Z243⟩,⟨Z1098,Z4518,Z1098,Z1098⟩,⟨(R u117 Z1914 117),Z5558,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2749 117),(R Z6598 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3738,Z7739,(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),(R Z4821 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5790,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2921 57),Z6798,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z657,(R (R (R Z3997 u32 32) u78 78) u96 96),Z657,Z657⟩,⟨(R Z1444 u91 91),Z5157,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2287,Z6142,Z2287,Z2287⟩,⟨Z3083,Z7038,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3372,(R Z7342 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z4370 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1771,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1771,Z1771⟩,⟨Z2665,Z6418,Z2665,Z2665⟩⟩,⟨⟨Z291,Z3583,Z7567,Z291⟩,⟨Z1119,Z4614,Z1119,Z1119⟩,⟨(R Z1971 u110 110),(R (R Z5597 u32 32) u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2785 117),Z6656,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z493,Z3793,(R (R Z7799 u46 46) u110 110),Z493⟩,⟨Z1291,(R Z4854 u78 78),Z1291,Z1291⟩,⟨(R (R u106 Z2184 106) u110 110),Z5846,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2940 121),(R (R Z6852 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4134,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1484,(R (R Z5222 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6200,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3100,Z7085,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3422,Z7399,(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R (R Z4435 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R Z5483 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2700,Z6474,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z335 4),Z3641,Z7625,(R u4 Z335 4)⟩,⟨Z1143,Z4692,Z1143,Z1143⟩,⟨(R u111 Z2011 111),(R (R Z5626 u32 32) u96 96),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2843 117),Z6719,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3858,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1328,(R Z4896 u78 78),Z1328,Z1328⟩,⟨(R u111 Z2222 111),Z6010,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2976 121),Z6910,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4184,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1519,Z5259,Z1519,Z1519⟩,⟨Z2472,Z6260,Z2472,Z2472⟩,⟨(R Z3180 u64 64),(R (R Z7133 u46 46) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u111 Z3254 111),Z7239,(R u1 Z16 1)⟩,⟨Z879,Z4266,Z879,Z879⟩,⟨(R u79 Z1595 79),(R (R Z5340 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6320,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z192 1),Z3493,(R (R Z7470 u46 46) u110 110),(R u1 Z192 1)⟩,⟨(R u117 Z1062 117),(R (R Z4464 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1865,(R (R Z5518 u32 32) u96 96),Z1865,Z1865⟩,⟨(R u53 Z2736 53),Z6542,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z384,Z3716,(R (R Z7701 u46 46) u110 110),Z384⟩,⟨(R Z1203 u32 32),(R (R Z4799 u78 78) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u120 Z2068 120),Z5672,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2905 120),Z6774,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z619,Z3885,Z619,Z619⟩,⟨Z1397,(R (R Z5116 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2267,Z6084,Z2267,Z2267⟩,⟨(R u121 Z3028 121),(R (R Z6988 u46 46) u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3323,Z7295,(R u65 Z33 65)⟩,⟨Z915,(R Z4322 u91 91),Z915,Z915⟩,⟨(R Z1738 u42 42),Z5407,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2613,Z6366,Z2613,Z2613⟩⟩,⟨⟨Z251,Z3547,Z7516,Z251⟩,⟨Z1103,Z4528,Z1103,Z1103⟩,⟨Z1931,Z5570,Z1931,Z1931⟩,⟨Z2753,Z6608,Z2753,Z2753⟩⟩,⟨⟨Z440,Z3758,(R (R Z7755 u46 46) u110 110),Z440⟩,⟨(R u57 Z1242 57),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z5800,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),Z6809,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z664,(R Z4002 u78 78),Z664,Z664⟩,⟨Z1450,Z5173,Z1450,Z1450⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6156 u46 46) u110 110),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3087,Z7053,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3382,Z7353,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),Z4386,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,(R Z5448 u91 91),Z1788,Z1788⟩,⟨Z2670,Z6430,Z2670,Z2670⟩⟩,⟨⟨Z304,Z3591,Z7579,Z304⟩,⟨Z1123,Z4638,Z1123,Z1123⟩,⟨(R Z1975 u110 110),(R (R Z5603 u32 32) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2789 117),(R Z6670 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3800,Z7810,(R Z518 u15 15)⟩,⟨Z1305,(R Z4871 u78 78),Z1305,Z1305⟩,⟨(R (R u106 Z2188 106) u110 110),Z5962,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2944 121),(R (R Z6870 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z4140 u32 32) u96 96),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1497,Z5232,Z1497,Z1497⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6214,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3104,Z7095,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3428,(R Z7410 u64 64),(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R (R Z4439 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),(R Z5488 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2706,(R Z6490 u64 64),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z345 4),Z3649,(R (R Z7639 u46 46) u110 110),(R u4 Z345 4)⟩,⟨Z1156,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1156,Z1156⟩,⟨(R u111 Z2023 111),(R (R Z5631 u32 32) u96 96),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2848 117),Z6731,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3862,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1336,(R Z5058 u91 91),Z1336,Z1336⟩,⟨(R u111 Z2226 111),(R Z6026 u64 64),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6919,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4194 u91 91),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1535,Z5267,Z1535,Z1535⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6276,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3197,(R (R Z7148 u46 46) u110 110),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3291,(R (R Z7253 u46 46) u110 110),(R u65 Z21 65)⟩,⟨Z888,Z4284,Z888,Z888⟩,⟨(R u1 Z1668 1),(R (R Z5345 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6330,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3501,(R (R Z7479 u46 46) u110 110),(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),(R (R Z4468 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),Z5525,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),(R (R Z6556 u46 46) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3725,(R (R Z7719 u46 46) u110 110),(R u1 Z398 1)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4805 u78 78) u91 91),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u120 Z2073 120),Z5692,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2909 120),Z6783,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u79 Z639 79),Z3954,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1418,(R (R Z5121 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u106 Z2271 106),(R Z6098 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3050 u91 91),(R Z7000 u64 64),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3339,(R (R Z7303 u46 46) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z938,(R Z4342 u91 91),Z938,Z938⟩,⟨(R u106 Z1746 106),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2639,(R (R Z6386 u46 46) u110 110),Z2639,Z2639⟩⟩,⟨⟨Z264,Z3566,(R (R Z7527 u46 46) u110 110),Z264⟩,⟨Z1108,Z4542,Z1108,Z1108⟩,⟨(R Z1949 u46 46),(R (R Z5587 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),Z6622,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3775,(R (R Z7772 u46 46) u110 110),(R Z462 u42 42)⟩,⟨(R u121 Z1268 121),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2164 106),Z5821,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2932 121),(R (R Z6825 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4024 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1472,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1472,Z1472⟩,⟨(R Z2321 u47 47),Z6174,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3091,Z7068,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3388,(R (R Z7366 u46 46) u110 110),(R u4 Z144 4)⟩,⟨(R u4 Z982 4),Z4400,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1805,(R Z5463 u91 91),Z1805,Z1805⟩,⟨Z2690,(R Z6446 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u79 Z315 79),Z3596,Z7588,(R u79 Z315 79)⟩,⟨Z1127,Z4666,Z1127,Z1127⟩,⟨Z1990,(R (R Z5617 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u53 Z2819 53),(R Z6686 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3823,(R (R Z7823 u46 46) u110 110),(R Z543 u91 91)⟩,⟨Z1315,(R Z4880 u78 78),Z1315,Z1315⟩,⟨(R Z2210 u47 47),Z5978,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2948 57),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4156,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1505,(R (R Z5238 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6226,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7114 u46 46) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3446,Z7428,(R u68 Z168 68)⟩,⟨Z1018,(R (R Z4443 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u4 Z1837 4),(R Z5500 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2716,Z6500,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z352 4),Z3674,(R (R Z7648 u46 46) u110 110),(R u4 Z352 4)⟩,⟨Z1161,(R Z4763 u78 78),Z1161,Z1161⟩,⟨Z2032,(R (R Z5636 u32 32) u96 96),Z2032,Z2032⟩,⟨(R u120 Z2893 120),Z6738,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z583 68),Z3873,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1340,Z5079,Z1340,Z1340⟩,⟨(R u111 Z2233 111),Z6044,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3000 57),Z6934,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4204 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5291,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2486 111),(R Z6290 u64 64),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨(R Z3207 u110 110),(R (R Z7168 u46 46) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3298 120),(R (R Z7268 u46 46) u110 110),(R u65 Z25 65)⟩,⟨Z897,Z4302,Z897,Z897⟩,⟨(R u65 Z1700 65),(R (R Z5350 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,Z6342,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z218 65),Z3531,Z7499,(R u65 Z218 65)⟩,⟨Z1088,Z4488,Z1088,Z1088⟩,⟨(R u117 Z1907 117),Z5541,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),Z6578,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3732,(R (R Z7728 u46 46) u110 110),(R u65 Z421 65)⟩,⟨(R u120 Z1212 120),(R (R Z4811 u78 78) u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2095 57),Z5733,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2916 57),(R Z6792 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z3988 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1436,(R (R Z5126 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u106 Z2280 106),Z6126,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3074 u64 64),(R (R Z7023 u46 46) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3353,Z7323,(R u68 (R u65 Z63 65) 68)⟩,⟨Z950,(R Z4358 u91 91),Z950,Z950⟩,⟨(R u106 Z1755 106),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2658,Z6406,Z2658,Z2658⟩⟩,⟨⟨Z277,Z3577,(R (R Z7542 u46 46) u110 110),Z277⟩,⟨Z1115,Z4594,Z1115,Z1115⟩,⟨Z1962,(R (R Z5592 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z6638 u46 46) u110 110),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u106 Z470 106),Z3784,(R (R Z7787 u46 46) u110 110),(R u106 Z470 106)⟩,⟨(R u121 Z1280 121),(R Z4848 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2177 106),Z5837,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2936 121),(R Z6838 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4048 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1476,(R Z5217 u91 91),Z1476,Z1476⟩,⟨Z2339,Z6186,Z2339,Z2339⟩,⟨Z3096,Z7077,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3415,(R (R Z7388 u46 46) u110 110),(R u4 Z153 4)⟩,⟨(R u4 Z989 4),(R (R Z4425 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1815,(R Z5478 u91 91),Z1815,Z1815⟩,⟨Z2694,Z6460,Z2694,Z2694⟩⟩,⟨⟨Z323,Z3633,(R Z7604 u64 64),Z323⟩,⟨Z1135,Z4676,Z1135,Z1135⟩,⟨(R Z2003 u47 47),(R (R Z5622 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z554 4),Z3837,(R (R (R Z7839 u46 46) u64 64) u110 110),(R u4 Z554 4)⟩,⟨Z1320,(R Z4887 u78 78),Z1320,Z1320⟩,⟨(R u111 Z2216 111),Z5994,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2955 57),(R (R Z6897 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z752 79),Z4166,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1509,(R (R Z5242 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6242,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7124 u46 46) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3469,(R (R Z7440 u46 46) u110 110),(R u68 Z172 68)⟩,⟨(R u53 Z1032 53),(R (R Z4449 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R Z5508 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),(R (R Z6517 u46 46) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3684,(R (R Z7663 u46 46) u110 110),(R u68 Z366 68)⟩,⟨Z1174,(R Z4772 u78 78),Z1174,Z1174⟩,⟨Z2052,(R (R Z5642 u32 32) u96 96),Z2052,Z2052⟩,⟨(R u120 Z2897 120),Z6755,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z590 68),Z3877,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1353,(R Z5090 u91 91),Z1353,Z1353⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z6950,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4228,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,Z5297,Z1553,Z1553⟩,⟨(R u111 Z2490 111),Z6298,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7191,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39968 ok39968)
