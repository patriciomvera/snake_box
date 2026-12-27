import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s33372 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227913) (lf 990895278423507004) (lf 286725)) (node (lf 34636696838159) (lf 100062001020956) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558541550600218) (lf 1035945568885276758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353229) (lf 6051252709085342334988) (lf 16980353229) (lf 16980353229))) (node (node (lf 1646737) (lf 3178809) (lf 1646737) (lf 1646737)) (node (lf 56628540203047) (lf 10603986974) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940561512800755716) (lf 137998239514638) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500755045) (lf 747675609777618958) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604689) (lf 3539307) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 9371909855430677545006) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480325) (lf 1022438072430329888) (lf 15906480325) (lf 15906480325)) (node (lf 16980484325) (lf 7010501420816051503126) (lf 16980484325) (lf 16980484325))) (node (node (lf 14563942553) (lf 13691297868) (lf 14563942553) (lf 14563942553)) (node (lf 3959873587) (lf 139651802185806) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1130531062436134972) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 8117360113933724549152) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 7010483411371519295630) (lf 981896874993221660) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860061) (lf 1080990361923141728) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232909873183) (lf 8117315066942334484492) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 11476885643) (lf 3260741) (lf 11476885643) (lf 11476885643)) (node (lf 1384489) (lf 8412697169198452523038) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 1044959918052671508) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388457) (lf 5903651739295679725588) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 26941189316623) (lf 138550679928886) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197967) (lf 1044959919126413348) (lf 13893197967) (lf 13893197967)) (node (lf 7449731119) (lf 972859989193064470) (lf 7449731119) (lf 7449731119))) (node (node (lf 120407194820747) (lf 16912523388) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685090981) (lf 16643981408) (lf 12685090981) (lf 12685090981)) (node (lf 1777753) (lf 1022438074980466758) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 855771896439357472) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1613957) (lf 3522845) (lf 1613957) (lf 1613957)) (node (lf 10625756950164884652048) (lf 1135026961187029020) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216672799) (lf 1022413881831981068) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510288929) (lf 882782499087351820) (lf 6510288929) (lf 6510288929))) (node (node (lf 918813498284261508) (lf 3424599) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416524453) (lf 119858310889516) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 137998776385558) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 8560009907512451268628) (lf 811051) (lf 811051))) (node (node (lf 84023517438318590189256710) (lf 125351036682247) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015105904783) (lf 117660227125306) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080977173958426768) (lf 1044959919260631078) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 132507192074417) (lf 7969786158045244817434) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 33537051025421) (lf 1135026961925505114) (lf 33537051025421) (lf 33537051025421)) (node (lf 93696104730988573316399126) (lf 139654620758136) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117012018962432152) (lf 6051171644292049518604) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523735135) (lf 990882084283973668) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 204817) (lf 3309863) (lf 204817) (lf 204817)) (node (lf 12013887651) (lf 7600842271570151194654) (lf 12013887651) (lf 12013887651)) (node (lf 1144019321196232862) (lf 1130488178395004942) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1062977070778040484) (lf 6936651389728249266190) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 113810124972175) (lf 3514795) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550758563) (lf 8486322024702932336686) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 1130524463084568602) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 882786897133862932) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3825410071) (lf 11678048302) (lf 3825410071) (lf 3825410071)) (node (lf 11216124826914795094032) (lf 8486529196882861523002) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564352197) (lf 1022425979412856888) (lf 14564352197) (lf 14564352197)) (node (lf 2056403) (lf 6789140497428692369440) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454295) (lf 837756396002066460) (lf 18144022454295) (lf 18144022454295)) (node (lf 1405189058262908968) (lf 9150548944137946316878) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1126020317460381850) (lf 5682272791614206427148) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8389599329) (lf 972874282844225584) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 891817186132803646) (lf 548871)) (node (lf 86441664369572614550798358) (lf 1144016568389681180) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105016045559963) (lf 8486529212276024311894) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 6936696424625011425292) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 7379454317793767374980) (lf 3309881) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 88859811120685952419553286) (lf 138549069316126) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15369576645) (lf 1022405086275698708) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642341) (lf 7010609502809062080526) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187983) (lf 3391859) (lf 1187983) (lf 1187983)) (node (lf 130304812884133) (lf 1080959575597514798) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480269) (lf 1044959918857977888) (lf 15906480269) (lf 15906480269)) (node (lf 16980484269) (lf 792716004097916950) (lf 16980484269) (lf 16980484269))) (node (node (lf 32437673631771) (lf 14630838362) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466515) (lf 136353804124246) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 1022438074443595838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66527500640313) (lf 7969822190140798730272) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597579) (lf 3162391) (lf 1597579) (lf 1597579)) (node (lf 855771900802154638) (lf 1117004865827602460) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139100906021037) (lf 1144052852273938528) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418591) (lf 8117360102938608271372) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 24740957921293) (lf 3211591) (lf 24740957921293) (lf 24740957921293)) (node (lf 7046766631) (lf 1144001175227203614) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 1022408384944848918) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063176) (lf 7010456383720266088468) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (node (lf 91276186993368266130636814) (lf 8486466144289054965814) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 113813078204559) (lf 1130504672680280102) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 6493974574551758274586) (lf 16175194287) (lf 16175194287))) (node (node (lf 837756402512576650) (lf 17046683655) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103366442500260) (lf 131956697071716) (lf 103366442500260) (lf 103366442500260)) (node (lf 12691792317210438467608) (lf 1044959921408114758) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072701) (lf 8117540257918819696672) (lf 2072701) (lf 2072701)))) (node (node (node (lf 319495) (lf 3244321) (lf 319495) (lf 319495)) (node (lf 88521290481808) (lf 131948912312348) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911309471) (lf 1022424876948422668) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876195) (lf 8560280119092047478796) (lf 1876195) (lf 1876195))) (node (node (lf 1171471) (lf 3227993) (lf 1171471) (lf 1171471)) (node (lf 15637881001) (lf 136350985551916) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 1022407285701640218) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 6936768486617095995412) (lf 1941731) (lf 1941731))) (node (node (lf 100615985488019) (lf 131948911755271) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010555477762724118670) (lf 131953878499386) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 1022424879364341808) (lf 1728595) (lf 1728595)) (node (lf 16175145137) (lf 7010609509406131847194) (lf 16175145137) (lf 16175145137))) (node (node (lf 33537319477269) (lf 139647037456480) (lf 33537319477269) (lf 33537319477269)) (node (lf 105015777091735) (lf 8412697194487219961932) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961290) (lf 7010402336126691033100) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114808558) (lf 8117423167627042734118) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 598057) (lf 3440943) (lf 598057) (lf 598057)) (node (lf 88255274378863047984037892) (lf 100066161770526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 1022408384407977998) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 5903651735997144842254) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 113811198828687) (lf 3457381) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538393350181) (lf 112161863598126) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698537163) (lf 1022407286104293408) (lf 14698537163) (lf 14698537163)) (node (lf 7584194637) (lf 5903651740395191353366) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893717) (lf 1144009971924451374) (lf 5972893717) (lf 5972893717)) (node (lf 132503030849709) (lf 119860458373196) (lf 132503030849709) (lf 132503030849709)) (node (lf 14161584277) (lf 124806918553656) (lf 14161584277) (lf 14161584277)) (node (lf 1728691) (lf 8560027928508030550048) (lf 1728691) (lf 1728691))) (node (node (lf 18144022421519) (lf 86867861291036) (lf 18144022421519) (lf 18144022421519)) (node (lf 1405189058262794264) (lf 8855419053356566134862) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332555816989) (lf 7010438364923710062604) (lf 53332555816989) (lf 53332555816989)) (node (lf 1729451534465302624) (lf 855785090578890808) (lf 1729451534465302624) (lf 1729451534465302624))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 8560280146579838173246) (lf 286739)) (node (lf 105014166282395) (lf 14630469660) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029098) (lf 1080983764853325914) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690001951) (lf 720652912501719052) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1812062219) (lf 3440955) (lf 1812062219) (lf 1812062219)) (node (lf 100617059360931) (lf 927828391100006430) (lf 100617059360931) (lf 100617059360931)) (node (lf 56630687899719) (lf 1022418280415428628) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404901) (lf 855762000834707470) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488486564) (lf 102266795671606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 1022420480512458788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523751535) (lf 7305757412386998288406) (lf 8523751535) (lf 8523751535))) (node (node (lf 50031738707979) (lf 15301927012) (lf 50031738707979) (lf 50031738707979)) (node (lf 12550824099) (lf 126458467762266) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 1044959920871243838) (lf 119311441748119) (lf 119311441748119)) (node (lf 16711876792) (lf 7969840204539308245024) (lf 16711876792) (lf 16711876792)))) (node (node (node (lf 7158066364012550996100) (lf 3293463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 18144022470673) (lf 981897974504865820) (lf 18144022470673) (lf 18144022470673)) (node (lf 34638576148527) (lf 9372063007504822370404) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338141) (lf 7010609501709550452748) (lf 6510338141) (lf 6510338141))) (node (node (lf 81000833945388945089052676) (lf 3342663) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825606697) (lf 9372026940224896368670) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 1022420479572934678) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150666052579047833768) (lf 8559982885914686996500) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10182728842672787832836) (lf 3342721) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 97318524510375) (lf 1135007169977778230) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174932173) (lf 1130507971215212582) (lf 16174932173) (lf 16174932173)) (node (lf 17114718415) (lf 7969714100451206758426) (lf 17114718415) (lf 17114718415))) (node (node (lf 981886983751221386) (lf 1080977167783411719) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103366442385556) (lf 131956831289446) (lf 103366442385556) (lf 103366442385556)) (node (lf 12691900407449987383320) (lf 1044959922616074328) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389369917) (lf 7969786163542802956324) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1368199) (lf 3195173) (lf 1368199) (lf 1368199)) (node (lf 10805772432) (lf 1080989262411497500) (lf 10805772432) (lf 10805772432)) (node (lf 140200551866527) (lf 1130524462145044492) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 6493920524759159963662) (lf 1876069) (lf 1876069))) (node (node (lf 81604190059559036492267526) (lf 3391835) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959808043) (lf 963864884700430380) (lf 3959808043) (lf 3959808043)) (node (lf 1777865) (lf 1022420479841370138) (lf 1777865) (lf 1777865)) (node (lf 1958115) (lf 7969822183543728963604) (lf 1958115) (lf 1958115))) (node (node (lf 6715326495144419672198) (lf 10604290078) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8781505959783715618958) (lf 8043708259921224646714) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728707) (lf 1130524464560963632) (lf 1728707) (lf 1728707)) (node (lf 974947) (lf 8117423161029972967450) (lf 974947) (lf 974947))) (node (node (lf 51131384602653) (lf 1144039658738401380) (lf 51131384602653) (lf 51131384602653)) (node (lf 105015642742935) (lf 1080976068271931468) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825607806998102042) (lf 6493920523659648335884) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204511707326) (lf 8117396151526836600880) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1384583) (lf 3211569) (lf 1384583) (lf 1384583)) (node (lf 11611185315) (lf 837756398552432670) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 1022420479036063758) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 6493974567954688507918) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7600842271574581174406) (lf 3457383) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 90673421238059478307651596) (lf 11677728814) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 1022418281220735008) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 8117261029244364079126) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268893333) (lf 1035927978913873974) (lf 10268893333) (lf 10268893333)) (node (lf 132503030833297) (lf 138552156323916) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832672917) (lf 1022424880169648188) (lf 14832672917) (lf 14832672917)) (node (lf 8523817079) (lf 7969741125347505913888) (lf 8523817079) (lf 8523817079))) (node (node (lf 52229017165839) (lf 94564442800156) (lf 52229017165839) (lf 52229017165839)) (node (lf 136901614297241) (lf 1135020364117311566) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725987057741) (lf 6493947545257412608012) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326211) (lf 8117423179721670639676) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 87421577519247) (lf 16107044892) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227823600260169882) (lf 9372081016405773746266) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938767) (lf 738667311011233804) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 13624254603) (lf 3309887) (lf 13624254603) (lf 13624254603)) (node (lf 8486285992611741450374) (lf 963857188119035934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 1022425976996937748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 6936651393026784149524) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 12214599734) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879339946054) (lf 1022435873675477028) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449927759) (lf 8117423158830949711894) (lf 7449927759) (lf 7449927759))) (node (node (lf 85232590957989897477251082) (lf 16107044871) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416606357) (lf 139652607492186) (lf 12416606357) (lf 12416606357)) (node (lf 118761685926038) (lf 124807723860036) (lf 118761685926038) (lf 118761685926038)) (node (lf 1024123) (lf 7231979448788838760480) (lf 1024123) (lf 1024123)))) (node (node (node (lf 565253) (lf 3244315) (lf 565253) (lf 565253)) (node (lf 53328528777233) (lf 117654187327516) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216705583) (lf 1022401787203895308) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338081) (lf 8560136003903971360780) (lf 6510338081) (lf 6510338081))) (node (node (lf 95117487743115) (lf 3440975) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879653543) (lf 819749696624312364) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 1022435872735952918) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 7010483405318030360596) (lf 909411) (lf 909411))) (node (node (lf 1253525) (lf 1089564) (lf 1253525) (lf 1253525)) (node (lf 97318524477583) (lf 9150620988537844842550) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174915785) (lf 1022438072832983078) (lf 16174915785) (lf 16174915785)) (node (lf 7584210993) (lf 8117306067439661121562) (lf 7584210993) (lf 7584210993))) (node (node (lf 51129505521691) (lf 1035945571099918422) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638441930775) (lf 136355548954736) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043081) (lf 1044959922884509788) (lf 136903762043081) (lf 136903762043081)) (node (lf 139105000063164) (lf 7010609514903689986084) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 204807) (lf 3162407) (lf 204807) (lf 204807)) (node (lf 11476967587) (lf 1117024657037197340) (lf 11476967587) (lf 11476967587)) (node (lf 140200551768223) (lf 1044959917515800588) (lf 140200551768223) (lf 140200551768223)) (node (lf 130307766132933) (lf 666610816484802574) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81605370723245044522893318) (lf 3539291) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11611234443) (lf 1035922479141093420) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 1022424877887946778) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 846758100114833428) (lf 1859787) (lf 1859787))) (node (node (lf 7896026205551422750854) (lf 11543085063) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62125695672337) (lf 981886979791339578) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 1022420481854636088) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 990876586725834778) (lf 811059) (lf 811059))) (node (node (lf 51131384569869) (lf 1144046255204073479) (lf 51131384569869) (lf 51131384569869)) (node (lf 855785096552431766) (lf 963883576398102606) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1126020867820241098) (lf 7969660049559096819724) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8523817073) (lf 846773493277622320) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1384581) (lf 3408183) (lf 1384581) (lf 1384581)) (node (lf 15369347237) (lf 112160789856286) (lf 15369347237) (lf 15369347237)) (node (lf 55530505183301) (lf 1022425976594284558) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071984270166999206) (lf 8117288046444081840142) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 2214731791) (lf 3309929) (lf 2214731791) (lf 2214731791)) (node (lf 103915460059301) (lf 139649654702126) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832738507) (lf 1130507970812559392) (lf 14832738507) (lf 14832738507)) (node (lf 16175177957) (lf 7010483406417541988374) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805780629) (lf 12483338298) (lf 10805780629) (lf 10805780629)) (node (lf 1080961229026328720) (lf 13825212494) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 120960373522580) (lf 1022438074309378108) (lf 120960373522580) (lf 120960373522580)) (node (lf 8523800631) (lf 6789194540624220913696) (lf 8523800631) (lf 8523800631))) (node (node (lf 52228882915351) (lf 11677319196) (lf 52228882915351) (lf 52228882915351)) (node (lf 1531963) (lf 981902372954128470) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406604316) (lf 7969687071156861091852) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3547567) (lf 7969885255928744820796) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3260681) (lf 8560280145480326545468) (lf 90119)) (node (lf 52228882882575) (lf 1144014369366392860) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178115550791936065562) (lf 1080981565830070358) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553297944780) (lf 6125039685380314759180) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 1384601) (lf 3211577) (lf 1384601) (lf 1384601)) (node (lf 88858040197222780681601030) (lf 126454441230366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758931139) (lf 1044959917650018318) (lf 13758931139) (lf 13758931139)) (node (lf 57731273498697) (lf 7969786151448175050766) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9731956877) (lf 3285391) (lf 9731956877) (lf 9731956877)) (node (lf 103915728511117) (lf 981880382721572910) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758931085) (lf 1130524463487221792) (lf 13758931085) (lf 13758931085)) (node (lf 15906676941) (lf 738672808569372694) (lf 15906676941) (lf 15906676941))) (node (node (lf 14564139161) (lf 13825515598) (lf 14564139161) (lf 14564139161)) (node (lf 1499315) (lf 119861129461846) (lf 1499315) (lf 1499315)) (node (lf 48934106488855) (lf 1022424880303865918) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121032793) (lf 792721501656055840) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1597575) (lf 3227925) (lf 1597575) (lf 1597575)) (node (lf 720663361889681550) (lf 112156629106716) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723570745373) (lf 1135033558256894048) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364451359) (lf 6936768482219049484300) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 13624369291) (lf 3293509) (lf 13624369291) (lf 13624369291)) (node (lf 2751782949) (lf 8855419026968287068190) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 1022401787874983958) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835899593) (lf 6493947549655459119124) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 34637904994319) (lf 139650191573046) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714439) (lf 1022413883576811558) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 990874387702579222) (lf 16175194343) (lf 16175194343))) (node (node (lf 120409073901723) (lf 16912539772) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685090965) (lf 16912449632) (lf 12685090965) (lf 12685090965)) (node (lf 66526963769431) (lf 1130524466037358662) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089211) (lf 8560145022098342395936) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1105927) (lf 3408159) (lf 1105927) (lf 1105927)) (node (lf 10625756950164884619280) (lf 1144034160575987740) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216607263) (lf 1022418279878557708) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859683) (lf 8117540246923703418892) (lf 1859683) (lf 1859683))) (node (node (lf 7527046280383705464964) (lf 3473751) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15637749925) (lf 11543511084) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 1044959918186889238) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 6494001592850987663380) (lf 614443) (lf 614443))) (node (node (lf 84023517546404981246148614) (lf 125353386082332) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015105872015) (lf 119859250413626) (lf 105015105872015) (lf 105015105872015)) (node (lf 131955221430416) (lf 1022418282294476848) (lf 131955221430416) (lf 131955221430416)) (node (lf 16175194289) (lf 8117360110635189665818) (lf 16175194289) (lf 16175194289))) (node (node (lf 51129237069837) (lf 1144034161180262490) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015777091763) (lf 139654889193596) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 6124958620587021942796) (lf 1794139) (lf 1794139)) (node (lf 8523735103) (lf 8117360117232259432486) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 335889) (lf 3375405) (lf 335889) (lf 335889)) (node (lf 8338730055520019054755) (lf 8043564129339985739806) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1144019320927797406) (lf 1022405085873045518) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1044961022799544484) (lf 7010438366023221690382) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 96217938911371) (lf 3375461) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550758539) (lf 102266258800686) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 124804905287706) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 8117540251321749930004) (lf 1941613) (lf 1941613))) (node (node (lf 5972893719) (lf 95666572099630) (lf 5972893719) (lf 5972893719)) (node (lf 11216124826914660876304) (lf 9372026955618059157562) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564352149) (lf 1022435875017654328) (lf 14564352149) (lf 14564352149)) (node (lf 2056371) (lf 6936714450018637217824) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454287) (lf 10603446300) (lf 18144022454287) (lf 18144022454287)) (node (lf 1405189058262908952) (lf 9298122896727891165262) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1810525) (lf 5903633720499123699724) (lf 1810525) (lf 1810525)) (node (lf 8389533793) (lf 990888681353740336) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 155659) (lf 3195149) (lf 8117540274411494113342) (lf 155659)) (node (lf 86441664369572614550798350) (lf 13690830876) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 103916399648923) (lf 9150611998930776129622) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034719) (lf 7010483400919983849484) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1138699) (lf 3326265) (lf 1138699) (lf 1138699)) (node (lf 96218610196643) (lf 139648580960286) (lf 96218610196643) (lf 96218610196643)) (node (lf 15369609413) (lf 1022407285298987028) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642313) (lf 846754801579950094) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805715085) (lf 3424627) (lf 10805715085) (lf 10805715085)) (node (lf 130303739076749) (lf 1116988373153349678) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 1022408385884373028) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906480301) (lf 8117396137233185439766) (lf 15906480301) (lf 15906480301))) (node (node (lf 50029859676187) (lf 1089632) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550856883) (lf 138552827412566) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 1130524465500487742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136904835801273) (lf 8117396142730743578656) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1335443) (lf 3211543) (lf 1335443) (lf 1335443)) (node (lf 855771350710796430) (lf 1135019264605519900) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091053) (lf 8855473108646722584676) (lf 16980091053) (lf 16980091053)) (node (lf 69825364353055) (lf 792710506539778060) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 42333143965709) (lf 3227975) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288670245) (lf 8486529181489698734110) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 1130494776001740822) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063144) (lf 7969687075554907602964) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161240211) (lf 3473791) (lf 14161240211) (lf 14161240211)) (node (lf 91277957943850287122169894) (lf 9150548930943806783542) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 1022420480646676518) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 6789122479731647971354) (lf 17114718439) (lf 17114718439))) (node (node (lf 981871590588432522) (lf 17046757502) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103366442500244) (lf 136354743648356) (lf 103366442500244) (lf 103366442500244)) (node (lf 12691900407449987498008) (lf 1022438076188426328) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8389566557) (lf 972865486751203360) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 581639) (lf 3277089) (lf 581639) (lf 581639)) (node (lf 10805821592) (lf 136347495694364) (lf 10805821592) (lf 10805821592)) (node (lf 140200551866551) (lf 1022425976460066828) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892579) (lf 5682263785514463297550) (lf 1892579) (lf 1892579))) (node (node (lf 25840603766799) (lf 3277145) (lf 25840603766799) (lf 25840603766799)) (node (lf 1400875) (lf 138550008840236) (lf 1400875) (lf 1400875)) (node (lf 1646789) (lf 1022408385213284378) (lf 1646789) (lf 1646789)) (node (lf 2056429) (lf 7010555462912068419604) (lf 2056429) (lf 2056429))) (node (node (lf 118208171532435) (lf 136347495137287) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 136351925076026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 1022425978875985968) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587504) (lf 7969840201240773361690) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 51129505521685) (lf 1035953267547095140) (lf 51129505521685) (lf 51129505521685)) (node (lf 101717107859607) (lf 9298140910026889052236) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 8117206980551277395980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204511707326) (lf 855775194974240806) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 79791760605869320014184452) (lf 3457327) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 10773348921001831055364) (lf 819742000042917918) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13624713411) (lf 1130494775464869902) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 7010456380421731205134) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 6420178585566483398790) (lf 3359079) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941055082509) (lf 113261375242286) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 1022408385615937568) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 6493947550754970746902) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825475609) (lf 12214902838) (lf 3825475609) (lf 3825475609)) (node (lf 132503030849705) (lf 13690994764) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832836805) (lf 138001058086968) (lf 14832836805) (lf 14832836805)) (node (lf 137454121795762) (lf 6494001599448057430048) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 34636831121431) (lf 1026907583170199580) (lf 34636831121431) (lf 34636831121431)) (node (lf 12416639145) (lf 9371927887421373104206) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605901) (lf 8117243009348296425484) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 972878680890736696) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548899) (lf 3326221) (lf 990899676470018116) (lf 548899)) (node (lf 88521357582479) (lf 786460) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029082) (lf 1135026961187078234) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701903) (lf 8560009903114404757516) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 9597722763) (lf 3473723) (lf 9597722763) (lf 9597722763)) (node (lf 127005338427555) (lf 8855364983772758523934) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687948871) (lf 1022420479438716948) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 972855591146553358) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (node (lf 8707655931444491223180) (lf 837769592691966006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1022421580024102948) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 7969840199041750106134) (lf 7584211023) (lf 7584211023))) (node (node (lf 85231410240267290920763402) (lf 15436128358) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550824083) (lf 131956025983066) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1022425980218163268) (lf 119311441649815) (lf 119311441649815)) (node (lf 136904768684216) (lf 8117414157129253093408) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 106501) (lf 3326231) (lf 106501) (lf 106501)) (node (lf 53328528793629) (lf 113256140750876) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638576148511) (lf 1022395190134030348) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690051105) (lf 7969840193544191967244) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 81000834017446539126980612) (lf 3375437) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046832169) (lf 95669054717996) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 1130507970141470742) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052578913616040) (lf 6493974571253223391252) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1243006692703223812) (lf 131950321729543) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015240155307) (lf 1144014369366736950) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893214353) (lf 1022424878693253158) (lf 13893214353) (lf 13893214353)) (node (lf 17114718383) (lf 8117288053041151606810) (lf 17114718383) (lf 17114718383))) (node (node (lf 18143888236565) (lf 981902375571374166) (lf 18143888236565) (lf 18143888236565)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 120952923603036) (lf 14564384969) (lf 14564384969)) (node (lf 114852565098911132447113276) (lf 8117360116132747804708) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1630343) (lf 3227941) (lf 1630343) (lf 1630343)) (node (lf 1335331) (lf 1117018059967332380) (lf 1335331) (lf 1335331)) (node (lf 105015642808479) (lf 76972458491916) (lf 105015642808479) (lf 105015642808479)) (node (lf 57731139018789) (lf 6936642382528994508814) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81605370651179753903570950) (lf 3440987) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11745468587) (lf 9371909854331165917228) (lf 11745468587) (lf 11745468587)) (node (lf 1908937) (lf 1130506870898262042) (lf 1908937) (lf 1908937)) (node (lf 2056431) (lf 8117396136133673811988) (lf 2056431) (lf 2056431))) (node (node (lf 7895918115861830975622) (lf 10604306462) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959233624260750) (lf 927843784262795322) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728659) (lf 124806381682736) (lf 1728659) (lf 1728659)) (node (lf 974931) (lf 855768597904474138) (lf 974931) (lf 974931))) (node (node (lf 33537050976269) (lf 1080990361923141639) (lf 33537050976269) (lf 33537050976269)) (node (lf 855785096552530086) (lf 1135019264605683788) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 121510733439179) (lf 6789068428839538032652) (lf 121510733439179) (lf 121510733439179)) (node (lf 8523849849) (lf 7010609521500759752752) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1646727) (lf 3244337) (lf 1646727) (lf 1646727)) (node (lf 15369281699) (lf 8412553054010376405022) (lf 15369281699) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 1022421578547707918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 6936696425724523053070) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574514024582) (lf 3506535) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318390292645) (lf 131953073193006) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458639373) (lf 1022420480244023328) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501005) (lf 693636812295585814) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805780631) (lf 1080963973643681799) (lf 10805780631) (lf 10805780631)) (node (lf 797232803100295312) (lf 139651667968076) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 120960776290500) (lf 1130512370738184252) (lf 120960776290500) (lf 120960776290500)) (node (lf 8121147479) (lf 8117315077937450762272) (lf 8121147479) (lf 8121147479))) (node (node (lf 52231030448159) (lf 1035922479140667420) (lf 52231030448159) (lf 52231030448159)) (node (lf 16711622825) (lf 1144027563506270286) (lf 16711622825) (lf 16711622825)) (node (lf 53332555702301) (lf 6789095450437302304780) (lf 53332555702301) (lf 53332555702301)) (node (lf 3416479) (lf 855787289602146364) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1335429) (lf 1335429)) (node (lf 105014032031895) (lf 16643981340) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548349) (lf 1035953265466703968) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 6494001588452941152268) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 10403045515) (lf 3350935) (lf 10403045515) (lf 10403045515)) (node (lf 8486322021408760414342) (lf 8412679154799943008286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768226848774) (lf 1022438071625023508) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835915977) (lf 7969669061156398088212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339945998) (lf 1022438072698765348) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927727) (lf 855766398881218582) (lf 7449927727) (lf 7449927727))) (node (node (lf 102815008776339) (lf 16107233392) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685041829) (lf 15301640288) (lf 12685041829) (lf 12685041829)) (node (lf 972895731106496662) (lf 138001863393348) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1040507) (lf 7305766425083811184672) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1155205) (lf 3277083) (lf 1155205) (lf 1155205)) (node (lf 10625473221738958618640) (lf 1035945568885194780) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216705567) (lf 1022405085738827788) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321753) (lf 7231979437793722482700) (lf 6510321753) (lf 6510321753))) (node (node (lf 112711552835723) (lf 3457359) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416524455) (lf 102266124582956) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 1022438071759241238) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 7969714097152671875092) (lf 909387) (lf 909387))) (node (node (lf 1237015) (lf 1105948) (lf 1237015) (lf 1237015)) (node (lf 105015240155279) (lf 9371981917422762115126) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174915729) (lf 1130524463889874982) (lf 16174915729) (lf 16174915729)) (node (lf 7584194609) (lf 8117315074638915878938) (lf 7584194609) (lf 7584194609))) (node (node (lf 15944730714125) (lf 1117010364392734806) (lf 15944730714125) (lf 15944730714125)) (node (lf 31339772698647) (lf 138554572243056) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043033) (lf 127558583386206) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104999932092) (lf 7969840206738331500580) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 335879) (lf 3211559) (lf 335879) (lf 335879)) (node (lf 12013838499) (lf 1144050653250650140) (lf 12013838499) (lf 12013838499)) (node (lf 860289795624386718) (lf 1022398488803180558) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108474179749) (lf 5682272792713718054926) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 87420906365067) (lf 3342685) (lf 87420906365067) (lf 87420906365067)) (node (lf 11745452195) (lf 1144008871808598060) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 1022425977399590938) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 7231979442191768993812) (lf 1859755) (lf 1859755))) (node (node (lf 1253401) (lf 11543830572) (lf 1253401) (lf 1253401)) (node (lf 11215841098488869093392) (lf 9371927876426256826426) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 1022421581366280248) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 8560280126788628873242) (lf 679987) (lf 679987))) (node (node (lf 85837127663781805736280076) (lf 1144052852877934716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 855784546461073558) (lf 8412679181188222074958) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1126020867820241050) (lf 8117234002149041668108) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8523817057) (lf 7969849220534656024624) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1646725) (lf 3424567) (lf 1646725) (lf 1646725)) (node (lf 8412490009117514285188) (lf 113260301500446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953832472922519257092) (lf 1022435872199081998) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1071983720075411622) (lf 720654012013346830) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288473615) (lf 3359083) (lf 3288473615) (lf 3288473615)) (node (lf 95119232770189) (lf 927837187193028654) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980237) (lf 1022424878290599968) (lf 13758980237) (lf 13758980237)) (node (lf 16980517101) (lf 7969714098252183502870) (lf 16980517101) (lf 16980517101))) (node (node (lf 12416393365) (lf 12483354682) (lf 12416393365) (lf 12416393365)) (node (lf 1080961229026295952) (lf 131955220676686) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 120960776175764) (lf 1130524465366270012) (lf 120960776175764) (lf 120960776175764)) (node (lf 7986798679) (lf 6936768493214165762080) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636696870927) (lf 95663954444316) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638710399003) (lf 9298140915524447191126) (lf 34638710399003) (lf 34638710399003)) (node (lf 12839492374438441746460) (lf 8117261023746805940236) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3383707) (lf 891816086621175868) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155655) (lf 3293449) (lf 1044938474623057980) (lf 155655)) (node (lf 52231030431767) (lf 12482723868) (lf 52231030431767) (lf 52231030431767)) (node (lf 94905178124557991190806554) (lf 1135024762163822678) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690034775) (lf 6493974566855176880140) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1646745) (lf 3227961) (lf 1646745) (lf 1646745)) (node (lf 88859811084653856798556166) (lf 131951999451166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369543875) (lf 1022399588717477908) (lf 15369543875) (lf 15369543875)) (node (lf 57731273498665) (lf 8117360104038119899150) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805715087) (lf 3482023) (lf 10805715087) (lf 10805715087)) (node (lf 130304812916909) (lf 9371927869829187059758) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906611405) (lf 124805307940896) (lf 15906611405) (lf 15906611405)) (node (lf 15906676909) (lf 747680007824130070) (lf 15906676909) (lf 15906676909))) (node (node (lf 7969822190145161576596) (lf 14362386518) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1532083) (lf 14362083414) (lf 1532083) (lf 1532083)) (node (lf 52232641470535) (lf 1022425979815510078) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121032761) (lf 6936804522011184791584) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1204363) (lf 3277077) (lf 1204363) (lf 1204363)) (node (lf 855771900802187414) (lf 1026932871938015260) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12685107373) (lf 1117024657037197408) (lf 12685107373) (lf 12685107373)) (node (lf 69825364418639) (lf 7010555458514021908492) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288670247) (lf 9371927861033094037534) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 1022405086409916438) (lf 127007486173379) (lf 127007486173379)) (node (lf 136905372803273) (lf 6789095454835348815892) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 61027123601455) (lf 8043708257722201391158) (lf 61027123601455) (lf 61027123601455)) (node (lf 13893165199) (lf 1130500274633703462) (lf 13893165199) (lf 13893165199)) (node (lf 17114734831) (lf 1044917583902130198) (lf 17114734831) (lf 17114734831))) (node (node (lf 120409073868947) (lf 17046683653) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416491669) (lf 17046683744) (lf 12416491669) (lf 12416491669)) (node (lf 66526426882121) (lf 124807858077766) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056411) (lf 882793494203629600) (lf 2056411) (lf 2056411)))) (node (node (node (lf 122887) (lf 3178785) (lf 122887) (lf 122887)) (node (lf 10625756950164750401552) (lf 125351037239324) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11732412989545260630046) (lf 1022420478901846028) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 827491) (lf 972854491634925580) (lf 827491) (lf 827491))) (node (node (lf 918828891447050372) (lf 3490135) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416589993) (lf 125355869110316) (lf 12416589993) (lf 12416589993)) (node (lf 1646791) (lf 1022405086678351898) (lf 1646791) (lf 1646791)) (node (lf 109412288176133264657432618) (lf 6936723450620822208532) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 84023517546408279848181766) (lf 126450682527751) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 131403384938639) (lf 12483035194) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955221397648) (lf 1022420481317765168) (lf 131955221397648) (lf 131955221397648)) (node (lf 16175177961) (lf 792718203121172506) (lf 16175177961) (lf 16175177961))) (node (node (lf 51131384569883) (lf 126452897726560) (lf 51131384569883) (lf 51131384569883)) (node (lf 101717107957911) (lf 963882476886474828) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189211) (lf 6493893502061884063756) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523604031) (lf 792724800190939174) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 598033) (lf 3457325) (lf 598033) (lf 598033)) (node (lf 1351717) (lf 783713203023888414) (lf 1351717) (lf 1351717)) (node (lf 9371806279240076607646) (lf 1130491476929937422) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1062975421309026468) (lf 8117243010447808053262) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 113810124955787) (lf 3391845) (lf 113810124955787) (lf 113810124955787)) (node (lf 1417261) (lf 837765194645454894) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 137999044821018) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 972858889681436692) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214797333) (lf 1035923580867362862) (lf 2214797333) (lf 2214797333)) (node (lf 97318524526761) (lf 113263388508236) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832787653) (lf 1022438074040942648) (lf 14832787653) (lf 14832787653)) (node (lf 1859795) (lf 7010501426313609642016) (lf 1859795) (lf 1859795))) (node (node (lf 34636831121435) (lf 927828389891653660) (lf 34636831121435) (lf 34636831121435)) (node (lf 11511308765289750265880) (lf 9371909873022863589454) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555817037) (lf 6124994649384040972300) (lf 53332555817037) (lf 53332555817037)) (node (lf 8121098337) (lf 7969849224932702535736) (lf 8121098337) (lf 8121098337))))) (node (node (node (node (lf 286731) (lf 3244301) (lf 972881979425620030) (lf 286731)) (node (lf 88521357615255) (lf 13825064988) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399583387) (lf 9372081014206750490710) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001999) (lf 7969714092754625363980) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1006739467) (lf 3359035) (lf 1006739467) (lf 1006739467)) (node (lf 100617059377319) (lf 7896134291938117009438) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 1022408384810631188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487591464) (lf 7969849201842958352398) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11879456909) (lf 3252619) (lf 11879456909) (lf 11879456909)) (node (lf 130304812884109) (lf 1144009971320225838) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793800333) (lf 1022413883442593828) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 828744801116946454) (lf 1957999) (lf 1957999))) (node (node (lf 50031738724379) (lf 1106016) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388643) (lf 139652339056726) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038389123694614) (lf 124807321206846) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712007896) (lf 828750298675085344) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 1597587) (lf 3227927) (lf 1597587) (lf 1597587)) (node (lf 1318945) (lf 1144026463994478620) (lf 1318945) (lf 1318945)) (node (lf 138551150198956) (lf 9150621013826612281444) (lf 138551150198956) (lf 138551150198956)) (node (lf 105784551419033653416149022) (lf 6936804511016068513804) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 42334217805837) (lf 3260743) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825541157) (lf 9150611968144450551838) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 1022413882503069718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855486620552901755048) (lf 8117261028144852451348) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91277957943850287122137102) (lf 1026920777310273590) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071970524325265550) (lf 1130506871703568422) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911055) (lf 6936696432321592819738) (lf 16040911055) (lf 16040911055))) (node (node (lf 981886983952621714) (lf 963883579015348302) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101167016476820) (lf 138553766936676) (lf 101167016476820) (lf 101167016476820)) (node (lf 12691900403601495359512) (lf 1130524467245318232) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389566525) (lf 990879885260718112) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1171591) (lf 3293473) (lf 1171591) (lf 1171591)) (node (lf 10805821584) (lf 138546787385372) (lf 10805821584) (lf 10805821584)) (node (lf 105015911243935) (lf 1022435872064864268) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 5903624714399380570126) (lf 1859779) (lf 1859779))) (node (node (lf 43433863553039) (lf 3293529) (lf 43433863553039) (lf 43433863553039)) (node (lf 3154485291) (lf 139649520484396) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 1022413882771505178) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 8117360107336654782484) (lf 1941707) (lf 1941707))) (node (node (lf 118209782145171) (lf 139646903238684) (lf 118209782145171) (lf 118209782145171)) (node (lf 8781442908838841073806) (lf 138550948364346) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761491) (lf 1022435874480783408) (lf 1761491) (lf 1761491)) (node (lf 958563) (lf 8117414153830718210074) (lf 958563) (lf 958563))) (node (node (lf 33537319477261) (lf 1035953267681312868) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015642841239) (lf 1026932871938179148) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357895706) (lf 5682263784414951669772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114808510) (lf 972868785286086694) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 1187975) (lf 3506479) (lf 1187975) (lf 1187975)) (node (lf 10773348923201055662084) (lf 8412535039611866890270) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 13624729795) (lf 1022413881966198798) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 8117261024846317568014) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7600770206283894702214) (lf 3408231) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538393350157) (lf 117659421818926) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 1022413883174158368) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 6936669408524805292054) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972959257) (lf 12214919222) (lf 5972959257) (lf 5972959257)) (node (lf 132503030849681) (lf 131955086458956) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832836757) (lf 1044959920468590648) (lf 14832836757) (lf 14832836757)) (node (lf 8389599349) (lf 6936723457217891975200) (lf 8389599349) (lf 8389599349))) (node (node (lf 52229017165847) (lf 1144001175226662940) (lf 52229017165847) (lf 52229017165847)) (node (lf 16711622839) (lf 1035941170838765646) (lf 16711622839) (lf 16711622839)) (node (lf 51133398229021) (lf 675616916227932172) (lf 51133398229021) (lf 51133398229021)) (node (lf 3195139) (lf 990893079400251448) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162383) (lf 990910671586295896) (lf 77978150488493595035746308)) (node (lf 105014166282391) (lf 15301640220) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150619963546) (lf 1144034160576036954) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332689936415) (lf 7969732107153134878732) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 10403029131) (lf 3506491) (lf 10403029131) (lf 10403029131)) (node (lf 127005875364007) (lf 9371873817837565493278) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 1022421578950361108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659625) (lf 990869989656068110) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1450129) (lf 3375485) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486540) (lf 112162400469046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 43435743043599) (lf 1022424878559035428) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 846759199626461206) (lf 7584210991) (lf 7584210991))) (node (node (lf 85232590831888008332066826) (lf 15436144742) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685090995) (lf 136354072559706) (lf 12685090995) (lf 12685090995)) (node (lf 118211661586583) (lf 1022435875822960708) (lf 118211661586583) (lf 118211661586583)) (node (lf 136904768684216) (lf 846764697184600096) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 172037) (lf 3162395) (lf 172037) (lf 172037)) (node (lf 53328528793625) (lf 1144027563506122780) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823216705591) (lf 1022398488668962828) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338137) (lf 8117414146134136815628) (lf 6510338137) (lf 6510338137))) (node (node (lf 81000834017453136196747268) (lf 3457357) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7046897705) (lf 783720899605282860) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 1022424877619511318) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 6789122476433113088020) (lf 893003) (lf 893003))) (node (node (lf 1243008891927830532) (lf 95666571690012) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 97318524510351) (lf 8486529194683838267446) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174932169) (lf 1022425978204897318) (lf 16174932169) (lf 16174932169)) (node (lf 16040714415) (lf 720660609083113498) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143888236557) (lf 117656804655190) (lf 18143888236557) (lf 18143888236557)) (node (lf 31339772796951) (lf 138553901154406) (lf 31339772796951) (lf 31339772796951)) (node (lf 16711885015) (lf 124809334472796) (lf 16711885015) (lf 16711885015)) (node (lf 139104127525053) (lf 792723700679311396) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 57349) (lf 3260709) (lf 57349) (lf 57349)) (node (lf 2617548835) (lf 1080990361923141660) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833775) (lf 124803965763596) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076773038304280644) (lf 7010429358823966933006) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81605370723237347941498886) (lf 3473755) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11611234467) (lf 981879283209945132) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 1022421579353014298) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 7010609506107596963860) (lf 1958091) (lf 1958091))) (node (node (lf 7896026202252887867526) (lf 963857190736281630) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1450033) (lf 8043744288718243676218) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 138000521216048) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 8117459189826991996954) (lf 974899) (lf 974899))) (node (node (lf 51129237020685) (lf 1135033558995271782) (lf 51129237020685) (lf 51129237020685)) (node (lf 855785096552530070) (lf 1144026463994642508) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 121510733439131) (lf 6936642381429482881036) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523849841) (lf 7969840213335401267248) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1187973) (lf 3260721) (lf 1187973) (lf 1187973)) (node (lf 11611218085) (lf 8855274911780210950174) (lf 11611218085) (lf 11611218085)) (node (lf 1613893) (lf 1130507969604599822) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 7010483402019495477262) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 3539303) (lf 1187857) (lf 1187857)) (node (lf 103915728511147) (lf 136351119769646) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124504285601153036) (lf 1130506871300915232) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8389500973) (lf 6493974572352735019030) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416393367) (lf 1135007170716205110) (lf 12416393367) (lf 12416393367)) (node (lf 1080961229026328744) (lf 117661569302606) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 120960776290452) (lf 1022435875286089788) (lf 120960776290452) (lf 120960776290452)) (node (lf 8523800679) (lf 747685505382268960) (lf 8523800679) (lf 8523800679))) (node (node (lf 17044242358287) (lf 1135001672419213340) (lf 17044242358287) (lf 17044242358287)) (node (lf 16711622809) (lf 8486529207877977800782) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 6936669403027247153164) (lf 68725987057693) (lf 68725987057693)) (node (lf 3482023) (lf 8560145037491505184828) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 1597573) (lf 1597573)) (node (lf 105014032031887) (lf 16912449564) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064438813) (lf 1080989262411497568) (lf 33539064438813) (lf 33539064438813)) (node (lf 52232909938719) (lf 6936723446222775697420) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 11476787339) (lf 3547567) (lf 11476787339) (lf 11476787339)) (node (lf 8486322024707362447494) (lf 9371909846634584522782) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 118211393167559) (lf 1130524462681915412) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915945) (lf 8117243013746342936596) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (node (lf 26941189349391) (lf 131953610063926) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644899552838074382) (lf 1130524463755657252) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 882787996645490710) (lf 8523735119) (lf 8523735119))) (node (node (lf 120407194820755) (lf 16644087928) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685041813) (lf 15435874400) (lf 12685041813) (lf 12685041813)) (node (lf 118761685827734) (lf 1044959921273897028) (lf 118761685827734) (lf 118761685827734)) (node (lf 1007707) (lf 7969849211738563002400) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1220741) (lf 3375389) (lf 1220741) (lf 1220741)) (node (lf 87046200935750735069642768) (lf 1144031961552699420) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638307647519) (lf 1022407284762116108) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332555800609) (lf 8117423153333391573004) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 112711552868493) (lf 3490127) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637749927) (lf 112161729380396) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 1130524462816133142) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 8117288049742616723476) (lf 909355) (lf 909355))) (node (node (lf 47832447049751) (lf 117656804573212) (lf 47832447049751) (lf 47832447049751)) (node (lf 131404458762415) (lf 112162668904506) (lf 131404458762415) (lf 131404458762415)) (node (lf 131955221430472) (lf 124805710594086) (lf 131955221430472) (lf 131955221430472)) (node (lf 7584161841) (lf 6936768489915630878746) (lf 7584161841) (lf 7584161841))) (node (node (lf 33537051025429) (lf 1144031962157006934) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638307581975) (lf 139654083887216) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885001) (lf 5460875833932270125068) (lf 16711885001) (lf 16711885001)) (node (lf 1139548160517701820) (lf 846766896207855652) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 598023) (lf 3227943) (lf 598023) (lf 598023)) (node (lf 11476983971) (lf 94568603549726) (lf 11476983971) (lf 11476983971)) (node (lf 1144019321196298414) (lf 1022399588314824718) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 130307497435301) (lf 5903633721598635327502) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 96216999387275) (lf 3277151) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550791339) (lf 100067235512366) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 1022435873004388378) (lf 6107553867) (lf 6107553867)) (node (lf 2056363) (lf 8117423157731438084116) (lf 2056363) (lf 2056363))) (node (node (lf 1677910037) (lf 1026915279751708679) (lf 1677910037) (lf 1677910037)) (node (lf 11216124826914795126824) (lf 1135009369001033786) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14698569875) (lf 1130507972423172152) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 6125057710773940551712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85837127663780156267462668) (lf 783713199668314140) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1515577) (lf 8486466157483194499150) (lf 1515577) (lf 1515577)) (node (lf 1126020867820175514) (lf 666609716973174796) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8523751521) (lf 8117423173124600873008) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1253521) (lf 3473719) (lf 1253521) (lf 1253521)) (node (lf 1368103) (lf 117658348077086) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1022438071222370318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 6936714440123032567822) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3391851) (lf 2214731789) (lf 2214731789)) (node (lf 103915460059277) (lf 8043744282121173909550) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849541) (lf 1022425977802244128) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177933) (lf 8117288050842128351254) (lf 16175177933) (lf 16175177933))) (node (node (lf 14563877013) (lf 1080966172666970119) (lf 14563877013) (lf 14563877013)) (node (lf 1080961228892078224) (lf 136353267253326) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1761367) (lf 124807186989116) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 7010555469509138186272) (lf 7986798647) (lf 7986798647))) (node (node (lf 52228882915343) (lf 837769590141796380) (lf 52228882915343) (lf 52228882915343)) (node (lf 94905178124558541550665770) (lf 9371927891819419615318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853197) (lf 693631314737446924) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 8117540273311982485564) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286727) (lf 3326217) (lf 8117450202418946539582) (lf 286727)) (node (lf 52231030431759) (lf 102261024309276) (lf 52231030431759) (lf 52231030431759)) (node (lf 105016045559979) (lf 1144031961552781398) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034767) (lf 6789122472035066576908) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1646761) (lf 3277113) (lf 1646761) (lf 1646761)) (node (lf 88859811120682653817520134) (lf 136350046027806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758963909) (lf 1022401787740766228) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642343) (lf 792711606051405838) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456911) (lf 3359091) (lf 11879456911) (lf 11879456911)) (node (lf 103915460010125) (lf 1035923578652721198) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738445) (lf 137999447474208) (lf 14832738445) (lf 14832738445)) (node (lf 16980484301) (lf 7010555464011580047382) (lf 16980484301) (lf 16980484301))) (node (node (lf 1269787) (lf 14630821978) (lf 1269787) (lf 1269787)) (node (lf 1466531) (lf 131955757547606) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 1022435875420307518) (lf 52232641372183) (lf 52232641372183)) (node (lf 8120901689) (lf 7010591498306157215776) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1335435) (lf 3293461) (lf 1335435) (lf 1335435)) (node (lf 855771900802187406) (lf 1035940071326973980) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 16980091067) (lf 1135039055815114848) (lf 16980091067) (lf 16980091067)) (node (lf 52232641437727) (lf 7969786150348663422988) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 3825541159) (lf 1026907583170740254) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 1022407285433204758) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803241) (lf 6936669407425293664276) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (node (lf 34637770711055) (lf 927841585239539766) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040714383) (lf 1022418281623388198) (lf 16040714383) (lf 16040714383)) (node (lf 16175194319) (lf 6051252716781923729434) (lf 16175194319) (lf 16175194319))) (node (node (lf 120409073868939) (lf 17046741118) (lf 120409073868939) (lf 120409073868939)) (node (lf 12684927125) (lf 126459138850916) (lf 12684927125) (lf 12684927125)) (node (lf 12691900407449987498056) (lf 138001997611078) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056379) (lf 891800693458386976) (lf 2056379) (lf 2056379)))) (node (node (node (lf 188423) (lf 3211553) (lf 188423) (lf 188423)) (node (lf 88521290481808) (lf 126450683084828) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911309487) (lf 1022421578413490188) (lf 105015911309487) (lf 105015911309487)) (node (lf 843875) (lf 990868890144440332) (lf 843875) (lf 843875))) (node (node (lf 918828891648401540) (lf 3211609) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15637815465) (lf 131952938975276) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 1130491477735243802) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 7010510426915794632724) (lf 1958125) (lf 1958125))) (node (node (lf 118207768879251) (lf 126452897726492) (lf 118207768879251) (lf 118207768879251)) (node (lf 131404458745999) (lf 126456320278586) (lf 131404458745999) (lf 131404458745999)) (node (lf 131955087179920) (lf 1130507971886301232) (lf 131955087179920) (lf 131955087179920)) (node (lf 16175177905) (lf 8117396139432208695322) (lf 16175177905) (lf 16175177905))) (node (node (lf 18143888187405) (lf 138547525812320) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015777091751) (lf 981896875395989580) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905995) (lf 6936615359831718608908) (lf 52232909905995) (lf 52232909905995)) (node (lf 115457101795695841518534718) (lf 7969849215037097885734) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598041) (lf 3408175) (lf 598041) (lf 598041)) (node (lf 10773096719422698307588) (lf 9371729702649489375262) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4765294659) (lf 1022407284896333838) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 675618015739559950) (lf 1892455) (lf 1892455))) (node (node (lf 113811198697611) (lf 3424613) (lf 113811198697611) (lf 113811198697611)) (node (lf 26941055131685) (lf 9371783754641110941742) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198019) (lf 1044959918455324698) (lf 13893198019) (lf 13893198019)) (node (lf 8389533805) (lf 990873288190951444) (lf 8389533805) (lf 8389533805))) (node (node (lf 3825410069) (lf 1135002772669693998) (lf 3825410069) (lf 3825410069)) (node (lf 97318524526737) (lf 117661435084876) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832787605) (lf 1130524465097834552) (lf 14832787605) (lf 14832787605)) (node (lf 1859763) (lf 8117306070738196004896) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165851) (lf 981871586225405980) (lf 52229017165851) (lf 52229017165851)) (node (lf 11511308765289750265880) (lf 981897974907617358) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725987057755) (lf 6936651388628737638412) (lf 68725987057755) (lf 68725987057755)) (node (lf 1729451534465302640) (lf 8117423177522647384120) (lf 1729451534465302640) (lf 1729451534465302640))))) (node (node (node (node (lf 548875) (lf 3260685) (lf 990896377935134782) (lf 548875)) (node (lf 88521357615247) (lf 14362001436) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911211163) (lf 1026940568519573594) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 8117288045344570212364) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1812045835) (lf 3391803) (lf 1812045835) (lf 1812045835)) (node (lf 127005338443943) (lf 8043708244528061857822) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 1022413882368851988) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 8117423154432903200782) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1187981) (lf 3449251) (lf 1187981) (lf 1187981)) (node (lf 6936768500368374268044) (lf 9372026949020989390894) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 1022418281489170468) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211047) (lf 7010609507207108591638) (lf 7584211047) (lf 7584211047))) (node (node (lf 50031738740763) (lf 15301910628) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388627) (lf 14630518874) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 138001460740158) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712007864) (lf 7010609512704666730528) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 1597603) (lf 3277079) (lf 1597603) (lf 1597603)) (node (lf 18144022470681) (lf 963883575726948380) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564735) (lf 9298194966416557129828) (lf 1564735) (lf 1564735)) (node (lf 53332690051161) (lf 8117396131735627300876) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 80999653353768227677749252) (lf 3293511) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046766629) (lf 9298185920734395400222) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 1022418280549646358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 693635712783958036) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 91277957943849737030778894) (lf 1080963973644025910) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893214409) (lf 1022421580158320678) (lf 13893214409) (lf 13893214409)) (node (lf 16040911023) (lf 7010483408616565243930) (lf 16040911023) (lf 16040911023))) (node (node (lf 981886983952621706) (lf 113258758144078) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103366039732372) (lf 139653278580836) (lf 103366039732372) (lf 103366039732372)) (node (lf 103972048137830297584074776) (lf 124809066037336) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389500989) (lf 8560280130087163756576) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1237127) (lf 3178789) (lf 1237127) (lf 1237127)) (node (lf 88521290481808) (lf 139646433230876) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551866543) (lf 1022438071088152588) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 6124985643284297842702) (lf 1859747) (lf 1859747))) (node (node (lf 43433863667727) (lf 3359067) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959791659) (lf 8043744281021662281772) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 1022418280818081818) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 6936804515414115024916) (lf 1941675) (lf 1941675))) (node (node (lf 118209782210711) (lf 139647037456412) (lf 118209782210711) (lf 118209782210711)) (node (lf 8781505959783715651726) (lf 139650460008506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1794259) (lf 1022438073504071728) (lf 1794259) (lf 1794259)) (node (lf 958547) (lf 846761398649716762) (lf 958547) (lf 958547))) (node (node (lf 51129505521677) (lf 1144039658604183652) (lf 51129505521677) (lf 51129505521677)) (node (lf 100617327796375) (lf 1035940071327137868) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584816600607743361050) (lf 5903624713299868942348) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204511707326) (lf 990883183795601446) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1253511) (lf 3522863) (lf 1253511) (lf 1253511)) (node (lf 11342749859) (lf 102265185058846) (lf 11342749859) (lf 11342749859)) (node (lf 14161600707) (lf 1022418280012775438) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 693632414249074702) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7600842263877932630150) (lf 3424615) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538124849165) (lf 119858445107246) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 1130500274231050272) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 7010456384819777716246) (lf 7315693645) (lf 7315693645))) (node (node (lf 5973155865) (lf 100064618610742) (lf 5973155865) (lf 5973155865)) (node (lf 132503030833321) (lf 136353133035596) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564237461) (lf 1022421581634715708) (lf 14564237461) (lf 14564237461)) (node (lf 8389566565) (lf 7010510433512864399392) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121423) (lf 11543085084) (lf 34636831121423) (lf 34636831121423)) (node (lf 136901614297257) (lf 1080977167783559246) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605853) (lf 5903651734897633214476) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260675) (lf 7231979464182001549372) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 1044956066809102428) (lf 1138821)) (node (lf 105014166282383) (lf 15435874332) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224218816401005428890) (lf 8486529214475047567450) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701855) (lf 8117306059743079727116) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 11476770955) (lf 3522875) (lf 11476770955) (lf 11476770955)) (node (lf 6715398561535624495238) (lf 8043744273325080887326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 1022424877485293588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 5903633724897170210836) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 8707709974640019669132) (lf 119858981978166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232104501263) (lf 1022425978070679588) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735143) (lf 7969849206241004863510) (lf 8523735143) (lf 8523735143))) (node (node (lf 85232590957989897477251090) (lf 16107217008) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 12416606373) (lf 138553095848026) (lf 12416606373) (lf 12416606373)) (node (lf 118761685926086) (lf 1022438074846249028) (lf 118761685926086) (lf 118761685926086)) (node (lf 2056315) (lf 8560136014899087638560) (lf 2056315) (lf 2056315)))) (node (node (node (lf 303109) (lf 3195163) (lf 303109) (lf 303109)) (node (lf 53328528777241) (lf 981902372551442460) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576082975) (lf 1022399588180606988) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690018337) (lf 846753702068322316) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017453136398098436) (lf 3539277) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11342766245) (lf 100067101294636) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 1022425977131155478) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 6936696429023057936404) (lf 892971) (lf 892971))) (node (node (lf 1220755) (lf 102263507337244) (lf 1220755) (lf 1220755)) (node (lf 105015240155303) (lf 9150611981338590085174) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174932113) (lf 1022435873809694758) (lf 16174932113) (lf 16174932113)) (node (lf 1974385) (lf 8560009910810986151962) (lf 1974385) (lf 1974385))) (node (node (lf 33537319477275) (lf 1026938371845161046) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638441930791) (lf 139653412798566) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384921) (lf 138003474006108) (lf 14564384921) (lf 14564384921)) (node (lf 139105000063196) (lf 8117396144929766834212) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 139271) (lf 3309861) (lf 139271) (lf 139271)) (node (lf 11208532131) (lf 1117019159478976540) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833759) (lf 137998105296908) (lf 140200551833759) (lf 140200551833759)) (node (lf 107598678076773038304280612) (lf 8117234003248553295886) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81605370723245044590043142) (lf 3490139) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12550774955) (lf 9371927868729675431980) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 1130507970409906202) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 8117414150532183326740) (lf 1958059) (lf 1958059))) (node (node (lf 7896026205551489900678) (lf 11543814188) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62125695688749) (lf 963872581281824826) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 1044959919931719728) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 8117540254620284813338) (lf 811091) (lf 811091))) (node (node (lf 51131384569877) (lf 1144040758250029158) (lf 51131384569877) (lf 51131384569877)) (node (lf 828762948696850582) (lf 8043744299713359953998) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733373595) (lf 7010429357724455305228) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523849825) (lf 8117414165925346115632) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1253509) (lf 3309873) (lf 1253509) (lf 1253509)) (node (lf 15369314469) (lf 9371783745845017919518) (lf 15369314469) (lf 15369314469)) (node (lf 55530236715075) (lf 1022424877082640398) (lf 55530236715075) (lf 55530236715075)) (node (lf 1071984270166999238) (lf 7969714093854136991758) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1140973581) (lf 3178857) (lf 1140973581) (lf 1140973581)) (node (lf 97318390292621) (lf 138550143057966) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980293) (lf 1022421579755667488) (lf 13758980293) (lf 13758980293)) (node (lf 7315497005) (lf 6936696430122569564182) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563877015) (lf 1144014369970962486) (lf 14563877015) (lf 14563877015)) (node (lf 8855234388183685070992) (lf 119860592590926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118761350267028) (lf 1130522266342981692) (lf 118761350267028) (lf 118761350267028)) (node (lf 8523800663) (lf 8560036935707285307424) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636696870935) (lf 819750793317302300) (lf 34636696870935) (lf 34636696870935)) (node (lf 1116994424628641944) (lf 9150611994532729618510) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725718491165) (lf 7010456379322219577356) (lf 68725718491165) (lf 68725718491165)) (node (lf 3514795) (lf 882808887366418492) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 1138823) (lf 1138823)) (node (lf 105014031999119) (lf 17046683676) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860077) (lf 1117018059967332448) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451407) (lf 7010510422517748121612) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 13624270987) (lf 3195205) (lf 13624270987) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 981871586628550686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007486189767) (lf 124804502634516) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803301) (lf 675621314274443284) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 34637904994343) (lf 136351656640566) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893198023) (lf 124805576376356) (lf 13893198023) (lf 13893198023)) (node (lf 8523735087) (lf 891795195900248086) (lf 8523735087) (lf 8523735087))) (node (node (lf 102815008776331) (lf 16644104312) (lf 102815008776331) (lf 102815008776331)) (node (lf 12013838485) (lf 16107044960) (lf 12013838485) (lf 12013838485)) (node (lf 118211594469526) (lf 1022435875957178438) (lf 118211594469526) (lf 118211594469526)) (node (lf 1007675) (lf 8117423164328507850784) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1351813) (lf 3490077) (lf 1351813) (lf 1351813)) (node (lf 10625756950164884652056) (lf 119853210615836) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 69823216672815) (lf 1022408384273760268) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321697) (lf 855760901323079692) (lf 6510321697) (lf 6510321697))) (node (node (lf 774698310208405636) (lf 3408215) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879653541) (lf 117659287601196) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 124804636852246) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 720657310548230164) (lf 811083) (lf 811083))) (node (node (lf 84022336846697872777953286) (lf 9060483100) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96218744414351) (lf 113262180548666) (lf 96218744414351) (lf 96218744414351)) (node (lf 113263389507728) (lf 137999850127398) (lf 113263389507728) (lf 113263389507728)) (node (lf 16175194345) (lf 7010555466210603302938) (lf 16175194345) (lf 16175194345))) (node (node (lf 51129237069845) (lf 119855827910746) (lf 51129237069845) (lf 51129237069845)) (node (lf 93696104730989123407855654) (lf 138555109113976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711884953) (lf 5903597691702104670220) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 8117423166527531106340) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598021) (lf 3260711) (lf 598021) (lf 598021)) (node (lf 12013854883) (lf 95668115193886) (lf 12013854883) (lf 12013854883)) (node (lf 1144019321196298398) (lf 1022401787338113038) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1062977070778040516) (lf 6493929531958414721038) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 96217938927759) (lf 3318163) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745452171) (lf 819750796135940142) (lf 11745452171) (lf 11745452171)) (node (lf 13893214411) (lf 1022438072027676698) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 855765299369590804) (lf 1663147) (lf 1663147))) (node (node (lf 2214797335) (lf 11678031918) (lf 2214797335) (lf 2214797335)) (node (lf 91882494582086001678942224) (lf 1144016568389992506) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832836819) (lf 1022424879901212728) (lf 14832836819) (lf 14832836819)) (node (lf 2056419) (lf 6493992592248802672672) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 819741997224149020) (lf 1302559) (lf 1302559)) (node (lf 1405154423445192728) (lf 8855401038958056620110) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9224362949183415074970) (lf 8559955859918876213260) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8389599345) (lf 855780692532379696) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1384593) (lf 3522871) (lf 1384593) (lf 1384593)) (node (lf 56628540153895) (lf 119857371365406) (lf 56628540153895) (lf 56628540153895)) (node (lf 11953940559313576148996) (lf 124804099981326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 8117315068041846112270) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 3457387) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511141) (lf 963865984212058158) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832738501) (lf 1022435873407041568) (lf 14832738501) (lf 14832738501)) (node (lf 16175177901) (lf 720658410059857942) (lf 16175177901) (lf 16175177901))) (node (node (lf 12416458905) (lf 1135009369739460666) (lf 12416458905) (lf 12416458905)) (node (lf 1466419) (lf 138552290541646) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1044959920737026108) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 7969786161343779700768) (lf 7986667575) (lf 7986667575))) (node (node (lf 52231030431771) (lf 12214255644) (lf 52231030431771) (lf 52231030431771)) (node (lf 94905178124558541550665754) (lf 1026938369496318038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 8559982881516640485388) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 972880879913992252) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p33372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c69687a50f461e5c3d385370a762f0c5cb8b4d15962ed45d18b7f16e21c5c3ba82cf0de2182426e85e50a861f1a89ec8ff226a1a9c89986dd07ea44f2485c90f12161d7289ec9a30112043c89dc31522730e841895137921a232240ac9111029428e3d287a317862e5c5bf8b8b0c3e428a89ac74911fd44b65a684351641449e45a87c6a24323c444950a98ef61624854866aa233244c40550a38926369a6c0c111011123fe69691330da61d2c3c7912b058a045447f89a11313268c04448ff8f4623fc4bdc9a712b71f5c4c548ff8ede1bb408a878f22561914369875f20de19e416280890f4a1e8c3cb87a7135625ec4c489950e2e1dd46b983692242256c21782cf083e0fb44b6838111fe428a6b9c3ed1ae523fe4498891112e2414487889d11fe242c49786c50eba171c3e34d738f4626ac3d3897b12c210e422e896d050234c2696d1330ebe1b4c3d39119225a449c34f874b0cbe1e3c33082c5022a0104044906f00a619e44d1897b132a34b420f827912b534b66c08d2d0cd235ca899c6a5226313443c6512f82260222896d12b0d3e449a895c78d03061e3a894c61b0c3e2f6a88cd119224f2eb43d1911fa23e2eba43cd03310f144962d8880380d6200c465512386e20222890c6dd0da641bc044804d06a5274640c8853921a214a4e7c9cf13a2022288fc7d717354476084808891af060c04441af8eee186c2a585cb11ae238444a892d08021af43e341ad835e00940d6511b9b6e1f146c551198ebe1a7c3c783a10cc1445e1b491158e520d3a889c401221a1742888c2ab04cd443e1c983912165443644b889d11b11f2e3d1872b0f9543c63bf90f0a13b1e9484e50bb8222093a460c90f1181406e2a7901a8a87150c85d510b91c222f2884c183058a441e08a8088a0ab1e7c0c685ed20a9441644e8896a20721f4478c90511e1428e3cf8435214544063cf838108660ff287fd047122943f62a586050b9143ee08a854721f3021c1be50f7911e1b82855c647215543d608380eca1e71b643b285dea1e304f41e050ef892619aa876c6fb0f7143ae0dc81cb1d5143a62678088a177234447e90baa04b138c2a785fd0bbd40863d39021082e40941c88393216d20d64888834a1cf212c872c80300d540863d386df05c20b8c81050e39092438648688849113237c44450df8a96162a3fdc7fb10c5437647f86c4a1b71c943e450b58dfe13a486049178f4e1da41c88393216a17823f9c7f3122d43660568e46a1af0b7437050d58f4e113c39987d0a1a715342cc50d18ed215d2467c925119d433e3d382e3034e105a866c081010a09223e7c7250f9d432e0678e7aa19304f478d50c782460562852c7a707164292862c5510aa600c21bcc7a721890dd61bc807f06e9431622887cea1871e9c22887cc85170a2c1a950c18e4e1b82273c4eb09ce00c2337c6470cdd42fe22a87caa17b192c3278298a17717243ab86c491f71b1448a892511f51fde3fb88d6a173246446850b789de42d62768030a16713942708030a163150c46850af814611c40958030916b42bc494488f8c9a193c018486f920a22d2433c0e905ba11341a747f58c8e223c44987f30fea219c47688ff065e19bc28a86c48ff31fe4437486990d242be48788eea15b0b341ab832aa157124c33750a991e2241446150a78d8a235448288fea14b112420850a387020ff2850c32f0d86146a84fc2d10702101284ec5ff0f6d426e2e4909989ea233c49288b2a12f233c492891490d72414435509581e603c4012807d02a5424e14b872f053542461f3806b110e200e4818802a11f0e3c3b5812707a9423623484aca1170444128508980a20ae419b8296817f00ec18180be8333244c42341978332002c0cb5087870a1042842c729018e02fc37e809905be1b82841c38307a9420601f82d304b20df434f827aa0ff13142918540a0fb1da42cb507b807a05ec04450658ce6132483246758c9619d4370507984ae09ea83bc05308da137c25550758c92193424650739f3612ec7d150718e061bf43564f778f4e0b5c3704f5d854a0aac7ae4f69a0e23ddc1518f68a0e30aa41578f5ca0cb0144832506f80a20aec044506d88b61ccc22f506b85620f7a834c2d30e16419e27186e0a0cb0a6c01784aea0c7014c2648088a0c30c0c1be505f8f461daa82ed05901821c2c188505b881206a282cc03b017d21464898850914f0adc453505782fe093a453c05104ae0a6a421c911114d1d3e447891910851ad63cc888d112a1fec3fb891511ae172c2e6874f0d6a1eca105c437019e082a829c79f09b6063482987fb111a233c82ac4030eb6173a829c8b309e941463d087010f71413e2698088a09b242c4878890a0971cd42965049833a06840185047924a22322a1c7f3124d14f629e80810a85407e80f85e08947128c018504581d20d3a821c385075d4106112833b044540fe324865ea07b13343c6503b831e101281cc275011140de3d2855509d21762818c7a5206140d6324848b0cc940ce48c888ea06313a4817c5550bc140b63628927123223f2815c381080540a63ce818f0801248e4928922a04f1fdc49650258bbe1da420b5023815a076a810c5df203f156c2ae8030849b192c39782950cf5092e125807d0499407623684b2a03717fc2ec50198c1a1364355c4930a311aa635480870d55) (ReplayFast.packedGroup 6 0x14484940bf821a02fa846c0532119219e39a8866a18f013c863502f8f4a40ba843c7a7210d41e615b9078a0cb0af4832429780a20a5a14cc05105310a6e028829a853f014414f44af80a612ba259c053096512b602984ac8957014c25544b180a612c280ec05320391f363d187cc8f931e8c3e447d18f461f4214ec051053909ee01f827a8bbb1e942ee45db8f4a176a20cc7a7083117863d285e08bb31e942ec45df8f4a177a80dc7a520351eee3d087ba818b00ec06240c180760302131c64f04c511ce326847281df013407740f3809a03ca33dc64b0cf5054e027815282ab013c0aa4159809e05620abc04f02ad03c602680f081d7013407540ed809a03b2061c03b0185031e01d80c682a3013c0a846618c921982331c6490cc519e632586788cef192c33b448d80821232208c7a70821104e3d38412882b1e9c20a44178f4e105a332c6490cc91ef63d087bc8f731e843dc47b78f421eda8b2c04d22c9457e3cc915ea04b1e9481249c38df2270a6b5c6ff1ad543ce3d290f2a17b014485e5075808241d28bbc61d031e1ad481447eb8fd600528bacaf305022ec28b9c0eb013a45c604f86e0a2df2eec57b8357159511be257864d08de1daa8b6c76b025a409a8b5c6db05c60b843b585578aae156401850278db61b64052888e917b1e6c38e851b0f8e409c45e5165821214848b251698a3e459e23684aca2cb027c0765163809a01441a64ff58c960a547fa51618d3e1e328afc79d0f3630628acd15900a616728aec5bf0f210fbe1f883ee97e32fc4309860f17c52fc65f88625180940f680b8fc10ca6404a32fd03d0cbd456e2da879092eb00a42758974a2b316742cc846f0959455e2a68576a2ab38f476e81c71f3d454e0c08250a2a306cc0e38dfaa29f05dc0ba8790a29b153c3b543ef87de02228a5d14b0396073c6ee514b9dce071c72351498d4e0fbc3c751479c163ae40ea8f9ea28b013c02883daa2873ccc77e81f51cf1450600f8021035544fe5448ba304662872446c6470e361df4140866c8ff71fec446513d8c963fd24bdc9a1063a436c4bd4865920a219289ac1bb198944ce2498da4a09b3ca475981bb1c093fd634b89c69fdf256c4d04edb85ea1b8271dc6971b5b1c8c3a54da78a96186c2e54da39b463fd245dc9051175368e3298fee9b3700f401d80411db63e640e38e3a9b0335dc70481bb1e5935de0d981c71be9325664a8c47038e33da6b9c79f05a210c41fe4d6b807600fc1b482d30625355643588929a7f41343ae4d2d807a00fc694c38307da0eb2692c2a31a81171e2e3806a99570cd419d841898d701ac2e380b694bf1ca416e844706a5275e03a807906e5271e3918678938719244e148ef91de243c45c49c38d3e197a4dec5b50b2d23a648288e8863b0c744d087a312f525de2208b1092d30114069844301a9242638b866a90032434400806a91ff297c21c8a6e91fb05d40444885866e0a62414c5b50b311e5e48888288da705fc6c0454388ea178c2b9431d9a5a150c47f86970d4e44cc36e86d30e920c743c88797110a1e441fa808891930c7c56e482192262082442c04d00a20d346b989948f2f44cc69688ff0a860c7434b867d00da03d408781130a6e14ec3c087910ec21e5c2f187b10aea15cc8468885074633d2442c7b10f0218fc5b585f7110a05b447e4885848a212448688c9110a23f61d18d76910b16ac2d8857d097222123cbc76f0dda19143cb876111fa36b42b98d0318a205b43208475211a19546d188e70972243c2d8891b11921ecc48681cd076923f63d28602910b271c6d345c7a2321ffa1dac84904890c763a486970d4e194439b87810f160c740878113021214dc29d85b501ea01b425889c718ae35ac6aa8da71a0e3204019808d0562012c0b583b5198207a4442831b0642171c69f488586c2034443b88df1039171e025829d05320ecc0179091091a12dc6cd43b580da0ed418d83230642363c69f83d105390ed615880f500fa01b41b0887310ee243446f8885103a0f9c06883b303be055a18ec78b0e921a5c353867d0ede1bb432287a30f2e1d8c36e86d30b6a16fc044804f009a01444e1834d07ae25a44bb89d70e361df4140866d18d634a46928cab11da23bc191831d076a246448788fd121224a4362875d0a96171c3e389bc93af275c3eb89c492ef25bc3eb8976a24f0134029852c93871e943d189bf0fae270a4b4c9690fae258a851c1190281271e3d189c717af2f5c30286070c122f925ebcbd717e618646034bd78c36187c5ec49c78f4a1e8c4e38c1513b72f9c3128bf8938f1e943d1897f13832ff43068bea92ff183c3098bd692cf2e945c7861b1709150e47f86970d4e19f469691330f4a1e8c3cb87630dba1b4c89a85430f2225fc4b389c10b7e02224e0c7910a6e16d425890a3176926260bb81509017438443941998332202a4bac4af0a59259e322804f009a01444e089db13aa0d341eb87170eea259c4ba89c705021824893866c92ff1e8c3b187a7085e25fc89e808902ee0f544c4513d885e1b74369913e8a871b4c89a88ff0d4e44cc36e8543085e25fc89e83f1011244fe084834f0f461e9c5a68bc308722bda89ec7a30f4e26268968bc292ff10bc3d187630f4e013c02889db12fe0f6c21a897490f7243c43d454391fe1a9c899854307ea26222a1d13d11fe)) (q (ReplayFast.packedGroup 6 0x40c076526f8ece0f5a936c09724d7043c060526989d21782251c55724ae165c0a584a2a487139c9215267858209ea932c5eb0bde288a931c1e902be497408e8819105a0502874c04121d1498622e80e908bd2bf63048afca4bf43142bb525d8122034a92dc17b075d49666cf8d370cd236c244cc3c902ad1a3e3ff88990d1d495e2ab8598a4ab04b4018509589864252929c25504cd4946180827aa49f0cec0838372866f0f1c19b829ca49b1f5c5dd52258f4e4892925c2d7082948ce1c59232a493042c063524782624916410882aa4871cb43705241813606aa91fc103018d48f6221871f0f8d48ee21383850f721b3c20b523987160f5291bc80f104948d603e837aa467111c16e84188b5b43942d65231919e20f22d6c8cb0b5945ae8b58410a45f1c24916c4290f7148ae0918152a4530fb490e502985a240a2913c7090f7148961c5876aa4471b0c20252218c8a242a90fc7550f8d48761c183aa924b1ccc492521b886e0b446bb521987da1e4290bc38307da0ea290ac2d30629484e169834ea4230b4c370520f857e0dea906c40b0ed5482e3f08bb8a41308cc50c520789ce1b82902c87321c20fa2901c421031a1ad2900d16b082d30963e98c24a3ff1bcc5e851fd812600c28fdc18d035d46463799190a3f305c40a851f7870a105a8fac2790cc147ce3be8281111a440e88183bea3e30e142094b6388662d8a612c7d71849426e390909aa2030b3c20f9100a1cf439c11d42f385e60ec28f7c801103147b61bf8410a3d71b7c18a51e989ba033c390851aa3cf0e041ff46b58d6a0ffa8f2c17702ad0a7615d829ca1ef01fc0418248881f069c0d2840f21ed478e4058362a3c301f42a351df83120ffa8eec3850755476e20481ac86130c2437051d982e605428ebc76b06fe0ffa8eac2790e0a19928e9c2cf080147461c2876aa39f105c16e8462a39b027407951cb85ae421a8e4c2e105c643128e3c09720b147161388310a38717b42e651c1a0361b3484e51bf8e561f228dec5e50316408a8ddc7f70b9546e62a78572a36f04241a751b588d212aa8d9c76f0dda23543fb88e9123e195c3d9826508360ec206ec2df01ba0d3a8d8c83708f946be20d87b8a35b02b470851ab88f6229403546a38e021eda32fc6a30cbd46a604d80eaa34f1e3c26a8790a34b048c8d1c17502a1468616486aca33f1ffc42c8282a33b0d3c1a882db0535466e2c491999182234a8cbc2dd0821234621d889711a1465604d80f2a3271ffc4308360a323425c3d9518f8f2e1fc28c6c7070f6d462e04d80eca313048c0d451878bca461626d8906a30717f48c0c54f0bb145fe39987c8a2fb1ccc3e850238466408a8bdc2d108421ecc87f8400a2f304240785173917623528a8c7070f71453638386010f6d444e2a585eb09b61722888c2b1212143f616386aca1df13742e450dd8246054285fc7ff10c20d8a856c5550bb142a637687b2a1471cc43e448b9917223042c4509f820e03c284dc2cd11bd425623484aea10b05ac84847f58e421fd2829c5ed20a531ae0198c6aa1031e7c88950618f3a426a82ec04d22e525d600f8974a0b7191c854505589b641520d7c79f035d40ee01d9084a03f1e9480f502b857e420280cc03b20b9197e324865e9b4f1dec8774d778f3e40ea655c719203124c63d2914c924b1e8c85f491983964542489c7a7195524460e48d76921f011c85149098c8e2422442c05111091b4e16286d2921b1e6c6d349078f3a43f2482c0372221240e38a90ac9203013c84a428b85b60a2a47cc431213d23ae04a905a91cf043483044018f3e100232ac6450ca919ae323866a84d300dc134426b806e09aa133c03704cd11f601c847c88f700e423d447f807211fa059c033016502d601980b4815f00cc05740b1806602c205bc033016d050e02381428283011c0a04145808e051209fc047027d04ce01a813281a3011406840d5808a0352069c04501a5036602280d881af011406b428580920a12143c049050d0a0e0248282826b00d409a448180721202136c03704d90a260248288826300d409848e58f3e40aa24bc04b092d12660258498892b012c24a449b8096126a336c6470cd9238648c88e48ebb24943ae48ad924a23aa3f7c9030fdd228648188a090bf240c42f485592062152407c903101d21d648188749037240c40d48ab920622b242ec90d10b920b6486882c90472434411489d921a22aa43fc89d10fd210644e8840918b2384462483f91c220fa46fc90521b9236e48788e69137226c46d48a591362292458c89b1261227e44d88b09133237c47c487791be2262430c8df10ed216646f886090af237c42b47ed92261fb241bc913113d201e48988368fd724443f54805922221623aec9070eb91b1648086c480d7201c03547ff900a01aa3fec7ff00d51fc63fe806a802b1fc400a47ef8fde00523f6c7ed0029225e44b889d125e1f1a468c6230876063c1ff875b0f36100436187550d7a1f1c493891911a217421fec79f07f910163cf840487ff1e7c1ff44038f3e100a3d9c7990f651f1e3cd87c68b9b1e742e645d18f3a17422e4c79d0b91172e3ce85ca8b9f1e742e746578c8a195a8b3c05322cd45a602991689313013c4c450f5809a43d24e3c64b138d0c763d0831ca22f0b4c88b47cf8f461f3a876c7a121d9436e3d190daa127) (ReplayFast.packedGroup 6 0x3e8c2d0856900ce01a425a8cf719f243a415e82c305920b1c7b78f651f0e3df412a83bb0aca13c428184f70a02382c17585a51cea149425584ad0afa199c33882870dc2216404e883101da077c0a245a580ca01a4190808d14ca0a0a2b2c469091a1a54869909484c312f47cc84b91f3611a42608fa3096a16947cf84ff091a098473a852502124a6a130c4bd1f3216947cf84ff079e144c130808b011a49ac70543cf89823e8c25e8f9909723e6c23484b5091a196c7b2865100d212b494d86670ce6043c08a8f6f1c163df412a8321160509861308819097a3e642608fa309723e6c23484b50b4a3e7c27f848d0cb215947d0804100a615a40328cf719f2034c06a81df03fa3cbc09181510ed60f3c1c68f6f00620c8405180a11efa1b843a4811520fd09862608fa3097a3e6425c8f9b08d212d42d28f9f09fe123432d8f650ca20104029856900d2208c42982610ce61a547b7808904aa043c08a82691c160bac7be42618b4a3e7c25e8f99096a12e47cd846909fe15c475c84c11f46123432c85650082014c0338cf719f242348b485230dc21dac09282610062025c0508e0b1e5e046c0dd81308b4b12e47cd8053097a3e642608fa30ad2019425a85a5211a144c2928e75161613c428185331c1643a404682bd05860b1c7b78f651efa0c841759279250202ca585c4b91f3612f47cc84b50b4a42342928e750a46144c84a85950afa45a42348fa10c5e178c020805309823e8c2d0806519ee33e424686590aea1dac370811f04c200c404580a11e5e17140fe862d01a6237640d88dc96070bac142929704d12bfe0328069064202341428a6581661a4688c885a8b4b12e47cd84c11f4612f47cc8fa10c5e014c2b486910b4a43a4164869d253d169625c8f9b0a4a39d425484c11f4619cc7b78671097a3e6423484b5022a14cc7be8351091a0c843498aff0b4a2c2a348c4b91f3613047d18671096a12f47cc84690fa219cc7b786671f420104029856900ca01a425586910212043c08a8e7506a2382c7be808d06422bec586862b0c3e29940688b03044e052c40c81a10062217412982848d2343a434c85448ad312d403e90651f3a130425c84bd1f463e6c7cc84690ad24a9434884ff254e05c42ba52a7896a41947ce84bd1f3212e47cd846900fa13047d192a50d2213fc7cf856900de020c95385450d2e18ec94f907b0ae94a9e77c852509523e8473a82290c5e080c2c08a98a54b41947ce84bd1f3212d425c8f9b211a13047d18083254a14c424586aca54b41947ce84b91f3612f47cc84b5211a149473a8fa10a2642542be856908d213047d1807d00de020c2a3848d0d3e18d494f817520f63be475c92750ae94a7e7c392918f0e2e822b4d0651f3a12f47cc84b91f3611a42608fa300fa12d42b486910a9a42522b4d0651f3a12f47cc856920ca3e7425e8f9909fe4a4477c84b91f3613047d1807d096a3ae408c927b1cea149494f52918ed241947ce84bd1f3212e47cd846909823e8c03e8065096a05d40b88595024e42548da86730a2614941e98e7502b2077c94886918a8e1a4424652a3a28e140c950c09501814a7e23484ab0a9a15d427f929b09194a7605081aaa53712b43488540a533019c034826b252a04d294bc805109d4a5642b8826a5270eec12a8286a52313c428184ff1c16451c943c08d01a602c4940d119102d4196940851302ee3be40be8eb9023201f403284b519ee33e48328fa320e612fc29285230a3e3e647d08e750ad611a4101927b091a4a1c40c80d30116023470580c3251b1c1437082fb0cc14a1e08c8067104604ca93dceb900ce019427885031c16451c0468131246e02c2832c5bf2502144c2db817d1d72060c7c381771df201f40378077010612d467b8cf9250e151c35886b309be1cb4381848b0cca1b847cc927b04b212dc73a8f9b1f42299c832857901164312943c7270a621d149438f9b096e3e642b58f9f0f6e4a3494587d1251f2e945b985f117854a365d08b6f0be22efa945c7d325131f6c5d152879df214947d087d11cea08a41018a8715164a163ed8a80a50316dc0c18f8702ee3be425a92811f3212fc25b8fa31f3612c43398f6f07b20eec2df87cb163e2c8c3ed8b18a50704c49228140a50312d493f817d0b6e13fc28191471c1613c425a91b520e605dc77c8eb9023201f4041806700ca01a424585bf02621acc41287370e9221d44078f7d0162022c04683611cea0c6c077527f80fa14fa93ec7e1178549ee25a85310a4a3e6c83984b70d66196c7cc5279811a035293bc06500d20bb41ad527580ce0194101890f105e206c069808b011a382c939c5070181299e26f85131f4212d467b8cf90a0e13fc2828e0b1f3212dc7cd85250a4639d4370808d14ce020c0bb818302fa3be47c38eb920ca12a42dd86b094cf39d40468fa1096a33dc67c8a670b821e2c2fe856d0abe1dac7c38eb920ca3be4092815502a60e2c11380a1036141960338065040604640698819105a04fc1d983bb20ca3dba533c08d00ce01942be85931df2080c0698819105a243c2b68eb894c33e842a2853d0212045473a8a610962164c3e68ef90452080c5458a7b0c262a02530cf7d1cea3e8433986711ede0d443e8832124e6164c77c822904062994530861314cd49ce5eb85fd15dd20e608e8195028220b441c52718126))) (q (q (ReplayFast.packedGroup 6 0x418c1648f87057a3dbc1308f9d0b1e164c7d08ef907b20eec3188b188b1f0074705835f0ad200ec087906304c23e7425a84b10d3a17022b2c01d1c16043c25a853f003a382c1af85690076043c83182bd1ede0d541308f9d0a26148c28f852506a239d419085651d7215b42b18f9f0bb24a8473a8fa11e5e089c0fe85c514c515961af82c31eca043c033806508ee169409a82e5103e030c40a808b01a911de0878cf719f249b406080c70dc202541868f2f037a3e3a1afc4b519ee33e47d19073097e3e64087850308d2123429f85230a3e4a3406342539046206200ec01d0aa633dc67c825284b704a43b5425387121daa00ec477003a3d94053835504c23e7425a82531f4641cc25f8f990ad615848a3825b00fe0adc1af8e750a4a42344e3854486bf3e8c25f8f9920e611dc75c84b506be42548da872d0cf10f3e08c813084b741cc7d184bf1f3211a40298eb9007e15a425a8cf719f202240848e7504b6123432e835f212a46d4396851f0dc20964018876b0cf203741c1829686bf09847ce80670afa164c7d08ef90232080c941425b821239d475c82611f3a12d4299927b236a04642c98ef884a700747b282c308ee3ae405382611f3a019c032806919ee33e41298f9b096e3e642b585610cb6451c3b5825b04f60e5c17281351f0e2094413887511120d8c1af83e884a700747b282c30ad200fc831847704c23e7425a8cf719f215947cc81091cea094c1e7858f0ed60e0c345831b06420a5c7b7458f80a61da42c7846f0d2617021e7c01d1eca0b0c2b4803f20c6042473a825308ee3ae405382611f3a12d467b8cf90d6209ec333867305ca3dbc190868b0ed6157c7cf914709e60f3c57f468b88ee3ae400e8f6500ce0e6c7c781d324ee04d441188728acb014c1618eb9007e029c1308f9d00ce019467b8cf90ad6158432d8469228e1dac09a825b104a09ec018880f05ca022c0574253811a11dc00e8f65014e09847ce806500d212d467b8cf9005e094c12b825b1ede1dac190855f0b1e3e7c8a384af09e6199c0588691050911de00e8f6504c23e7467b8cf9073f158c02f435f8e6e12d43c0868b1f460b0c32d86b280bf0e7c3b5401d84c23e7467b8cf9003a3ae458185651f3211dc175805f003a3ae41af82bd1ede09541308f9d00ca15b47cf84f3016e203442989048acb007475c82610ade3e721afc03d04c23e742b490631f3612dc2b78f98803b029c1308f9d025e15948a3801d0ad63e6200ec56503763cbc0e98f8f014e04bc8a3847700be09847ce84b519ee33e425b8f9b003a39d4292853f14c2141427c873f013603bc370840d05a61804216401d80be11dc2b280a7025e451c00e8f6f04aa0bac190835f120900761308f9d0ad212d402882bd011200746cd84b71f363e8433984af095a15f42c985130a4a3be493a8e748d2b04c400580ae8acb11dc02f82eb0ad216941e786951f3612dc7cc90e9009e013477c8e75023202342b243cf80ce01940068011079d1a5602f84770ad2014c17585a521d23e640338695104a04d234ac06500d2203c42a80b708f209a22d2c06700d20af47b78255026a4a54133447785d6029c1308f9d00ce019403484b51f4641cc25f8f9908d215bc2b58eb9228e11dc40680af016e002c00684f102621234412865110aa09a223bc0a704c23e7425f8f990ad615bc8a38eb900ce196202fc2eb00be3e8c83984bf1f32042473a808d08d209847ce84b50ade15942d28eb90232194477c848d0b2614cc8da405f80fe0bac13282611f3a12d434a8f99096e3e6c0848e7500be1fac427835f06360c847b786730d620a64332802f0e8a11dc257484f80d209b23f5c6951f32042473a84b71f360bac1308f9d096a194423c86b10cce19cc7b7825515fd0d7e04684b71f36029c1308f9d00ca01a425a884f10a2214c40a8871101a49e41af80af0a261cdc530914680bf042473a808d05d6019402f8853101a2c2c057405f80fe1a547cc81091cea017c00884b71f360bac1308f9d00d212d4134865108f21ac4333867315fe3dba358c07f0d5a1abc29b85b50961017e04684b71f360bac1308f9d00ca01a425a8b0b015e2034408880910a6218440a805f04d2094c12a8f6f0ce60a6418d927906be144c39b84b108ef16d4358405f896e3e6c032805f00ba01a425a865108ee1fac12982551ede19cc14c86ad06361cdc1af4b0b84c23e7467b8cf9160715b42b18f9f03b23e3c532c39d0ed51a5634a808d021239d234ac2eb014e09847ce806700ca15bc2b58eb9228e02bc338c80d0cb3208c09a43c5878a1daa2d2c0a704c23e7403280690ade15ac2b29147002202bc13488571021159605382611f3a019c032856f0ad63ae48a383cf815e48dc098426180ce019403484b5098212e425e8fa31f363e6423482611df21594084810f022a39d47058f7d011a169424683cf0ca2196c2898f651f420bac2c0820301a6206441688530282004413445a58aca043c70581091cea023408a8f7d00fe098477c84bd1f32010425c8f9b08d2014c2608fa300ce019425a8cf719f213c427b85010a6612ac256857d0cce19c433986e11ede169457f80b304a6004412a880d1eca20b432d827b02820b640fa854d00621dac0948f2e8b4b0b941758f650cb6096413d456584c23be425e8f9909723e6c23480530982) (ReplayFast.packedGroup 6 0x498e07c9262a65f013c028926ea65b2d1421a8b18a657363431b8d86a653057408c813ea6370edc1ef4d25a63634946905327a1ca209409853258206024c075532399a206d462253218db61d9c18a8a5307554c7e07e931d811e02ba92dd25b07ed4c6e15782a91a15306e01c80371a29292e52581c9036e321a525cc9303663342513cc1b14951a564108694944b289c3408a24a63300d401c8c96a6234c4462281c719254c460e49310a4270f1c9095317803e01b40605315809201146345313812603ba988c1cd18694c3e9878d57054a3502987c2b30552348a986ccfb03663362985c73723414c266a08d570642320a983cdb50372338a240c64909014c160b99303842a091a528c5c519751a2641f889489031204528868914294c0607b90e4a5ff066411e4c1b8c92192c523868114891a1e3438c1b0d123082343c6810d0e3072972cb4525ca2e9297ec52509594bee3298cfaa5f3057c0a048a1914220ba97bc101217d4bd60258047196d4bce3b2859894ab29543c187851ac529566b687871b612946324864b14aa1a045285209a4122a12978c6c30b9d4bbe2a585caa0eb453483a52ed89fe132c24652d186de0b243a54a598e121eda52bc3bb1949294e01e92d0914b1d9c325864f07aa0f5c2298298890319243258a5314b219fc52b406b80d6229424052eb8996043c2818546a5d34ba462781c719354ba60e581cf18694b9e523867f14914b4e6dc81b925a524160878904a5c7060c04482c525c54b963258b9d15e22c6421c82811a5d4b8e1608312a5c3043c29f52df89a644c296ec625152106760d0819d111d4b6e3158bd8a2671b4436c87650c96013c0268053138a167c29689b5226626ba7cdc16505523e6a4edc7bf17ae276a96cc74923414b5e6d28daf0b0632fa96ac3690e954b4e6738db90396073c6508c5925a3048404a888ea59f1b443e452cd91b244141ff51338c4a44ca965c4d30e9204542a252c98e621f42963c61b0c122d5a5aacb550c1e2d62401c8030b514b1636386cf069d16562ca876aa587211c4108130a5830aec14d52bf821a416295ec39105c210427ecce371f7a0bac7ec52bb820a46a295cc7470e861b8295bd2b5082d245e3b48916a56b1b7c17082e3203d4ace0889152a563192c8c852af8aee14342ba52ad8df64aae21387b8a32315343b545eba22617ac8c84da78c8e369a954c73106f14a9e0ba8156922f17842778916876b20041da47058e0a0c52952c0ff06b602bc951d11910e14a7e1c58410a537133c24652999176146294bc7a3252b0e0c3b5448b8916270a946c257052d4a0618c831504e20b64018527b87da420a93bc4e9230147d638291f490ff223414088f510fe0f0293ad16902ee054c4c4859124db0f343b5526b82a6115c0aa52358d4e25ec04452118a7a151c084852ca36b044c1244147805600940a39256a30705548b4c127024a1daa869c09302064164060927101d641fe26f87350d2141ce16d82930e5e0d2a099c119026541c61c882e1082d419609883df1112209a831c66905093e8e3cb8805027e0a0c0ef831b01d53e6e07e8033008e04643fe88211b353e660e380b69e3f1d1439f86e09b37071c0984b0b823606cc0984b03913e20ca57fc04b008e3c7a533c0830b81298e26984d1010e0214530c78d07ed271e08a854692ab01f42e049058a0e151a428c10f0a89213e04192348fd704fc00882828e5b05fc12846b189c6460a350c73308b21f42348c70b24211a2e88c80b48cb7021c03f854486f704441bd808304a1169608591528ad312ec4004561822a1514043837a8a470e0c1e9451f8e5e0a5433c44778d9a1b7c188435f89f61424370426180a205c408f8089051a0542034c1690232160c0a140238ac21daa00ec01d1efa045400e8f7d04c23e742b484b500463e6425f84b71f463e6c163874920c600ec03485450a46149428f8a670a221b3c838870b0ce60d4c1bb406980463e6425f8fa3003a3df43a484b50a8d008e020801d1efa09847ce8569096a008c03482c70e920224027804d1df239d42b78eb9023249ec2a34069a0e611dc278801d1efa12d4020856900a6022415f8f6505723dbc12a835f1c163e8c01182611f3a019c03280690ade3ae42d29299026a1a0c40f8825100a203c14280b10636022c0468e750acb14940774477803a3df425a80410ad2014c04482bf1eca0ae47b7825508d2008c1308f9d091a15bc3288eb90b4a4a62011c2610ad63e7200ec2611f3a15947cd84b71f3215ac01185651f36007470584b71f32140c087835f04c23e742b484b50ade3ae423b848d0ca2196c7b285a50d1643a415e8f6f04aa4a62345cfa1009e013477c82291cea161c10189548b4b3ae47cf92a3037e3cba23bc5651f3612dc7cc801d1c16140c08780290181008e2b28f9b003a382c25b8f99021e0d7c2b48477009e43a42b28f9b003a382c25b8f990a06043c1af82611f3a12d42b78eb90a8e1cfc3508023091911de2b28f9b096e3e641308f9d0ac2167a011c5651f36007470584b71f32140c087835f0ad2008c014846b21d2030c23b82c305ca16947b2458f8252025420581b08acb0074705835f00760d542b4810f20c60af47b785650a0e3e7c2c785230a4a3e8473a8351064218c4578458f803a382c2b285071f3e0d7c2b4803b021e)) (q (ReplayFast.packedGroup 6 0x1bf483342f1815a1bdc178544d810601f41b94f3f9d963cfc0dd8e24a8973b5c71a81c71f2551267c18f2903f23bd2a23c2c506e551167398ef704063e52a21c123276d51060e981d51f2550fe73c8efd04063eb2730d43f1e2a07c4730543f83da07a4745543d85ae0e142128416a39710948e54e5f83e2397aa1dc07f00fa0fda95ad2b5122e105a7c5c4190dae1f42717cf471f1606d4717543989b6173aa1bd367018150d60e481cd1ba54cde99b8095062d50ce08680c6a7870b141fb53c1a786105a8e7c4472781104e8e78412a2ab1134a095147a2aa451c0e581cf1bad3b4e7698f47037638ba253c053094e00c2a18c2bb053150be36a85e0a85b429c2e7542b821e4eeaa14c17702a543e604090f8a84f013c0268228a84b0d2c87a8352a0fb41f44c4859ea8470e44a018418a8430fdc1d6541f91e219baa0ec38b08921062a0dc2dd089a1062362c4db0d8a237c88288d520a9506604a80c4a82f0b441c08281077e0caca0ac86b10f9471616a91c4a8270b7484352b783464adaa08c11f02a5503e16d829104c5195e376876f0cad503627185dca16f1da41c490b70bc1176e2ed85dd0aba502e2778030a813156c27685d8a80f09c4131540585a61bfc370424d849a147c26484aaa807009c01581aaa8031e6c38f82d10872237c44988d5080a1d6c2e751038efa0a0488193ff8cfe2232972c45d25c948d63529234a7db192c3b552438c96490a900c7a7240145ae3d3916a881f1e9c20751ab896e46aa9a8c2a926a14c863649320a0cb059c83250238be6408a237c05308dd418626d9060a74b13049f6539b85524e929b2d0bd273511fe25c847ea68318cc9a052c781224d925aad2c716a9051e03b814690ff1df443f4261807a0982901c5ef2405234631188d0a7f30e049fc53f582c64fd22d8c4c10b614ff60b38134a25f013c89745098a0e14229aac0ff26a94d8625f9360a6af058c9ab533f820e4cfa968c6ff25a1366e0b28d9aa50f03dc94350638552418a9fdc2ad04cd49363ee924ca4cb179c9324c258faa30929dcc4e52771497e09b925ea6f705c49bd52538546494a98fc1b5263d148e1f685229b4f1c646d3527981ee49e2928c2bf24a122660ba8898921f057448749098eea2422442c2b9110923e63cf88f891cf0b1447353f382064fca9aec09326b94a3615b928ca627040c98946cb88ae4b2218ec6cb06394236261908ca0f300fc83c53f9859e10d41fe529f88964a7a9e8c38927a13b3e0e38ecea42b0da490a51e98c4247a246bc18d0b9916ae85887c68b4f0b1446b40678b4e019c2d553f7821e031a9fac583023a050a9f9c09324e21cd407553f18432462a9a1c04702c6200281fd03f04f50df6043808106e61ca41be42698552194c12a8268a2e3041c077934322e14fbe16f834522e14fb615a93eb82de20022d8c16f0f1216c29f4c10d27754f9e08391a8a7cb044c12853e3a76206660cc82448633043c18c53e18d8e1b5c18853df8e920b1c9eec11506f94f6e43a884aa7b3044c8a953d7821203ba827c2c7209d4f5605180a10dc14f4e0898546a6ff043c9bf53d1870e00c29e7c72709be4f3637e86e0a797407c0d28030a25f05cc89753c987020f0443c83fca3a31e9c8e853c78c9a192c3b28597278b1314256495582f2091a1a8c08112a90d261a886d706914f0e36787bc8a131e94284809521e64d9a9e0c38b232d4efe082918aa77b042c9ddc09520b14ee605d8c2985b202925f8cbf118510f3e0ae83cea76f05d41e481508b5f439446585aea76b4e3c09f425b8256096a9d8c08d276140d63819034a74b0c9c9d253b3810601fc12853b181ee02c29d7c2fb0dc14eb612a8282a7570d7c06053a9804200640be84d101114bfe97f80b0a74f131c0445273821e49ca9d2c66905114e8e0ef90d2a743043c044539f8a76123218cc50725410c3e18786cf0631497e0128021003200ac92f539d82862286581849888ff119c03488a108fd4e6e0158297071e1daa9ccc18307ed4e5e0dd9392a72b13242575393811e02c29a0c16503da4d029c8c2c901114e3e4448830a71b03dc069538b8d3e1be43a55389a2d2054a9c3c18320dd4e1626384aaa707211c122534182324d029c0c093020603029bfc50301814df6233858709294dee08f821f02a50f0e1e1876aa6f3153c2ed537789a217029bac04b0ad14dce00c802101114dc600b801f01114dbe1cb876a8d2b446434a536d89a2044c29f446b88d612328d5c04b08ce46aa9b5c2c90d5d2c2e0b28b0aa6d304ac2a781b0a6cf025c04c86e08bf71ec42fd536583ea0c84068536383ea4972993c035264d4d862338669092d4d7e10e91a8a45705dc91549e793ca279c30f89eca6bb040c82c535b8076042c04453598a42149c370452b896e119c24a847b106e22a2294c5290a561b829abc58302814d5617580b2a6370a9c98d5353899219cc8b35351809212ec33487ff269f2164143534d824626229a5c4b1096602049a4c02901dd4d1e151825504d54d162a685b50aed4d0e04e833501dd4d060e592c3a58608f2827c115209d4cfe19c8299004e03ba99ec09101a124464888dcd036e375299dc709267310ac3dc5323a64607340db8c38a66f0c4418b810d01814cd62c18cc29f3303f47cc53339b6218dc6dd53318136223a973d2e71489) (q (ReplayFast.packedGroup 6 0x99ea4786d1252d001e155835b10e6214c400800704cd50bea1787d08ba3152c0c785d0a3d322ec8f45533899212b284dc6452135485637f9214aa632d3ca97c421143d52563a581150a7d4efe083833929292fae10793be96a318545f54b11887210fc5884b25964a4a245a8521f8fa62a2284dc6f12135438e0b5824521c60f7a6d1c60b1e6924ae3bc87c69187368c7dc44d98f361c7426c88df112624ac90f83fc8b1b230c2c6552d8fc62e82a95c72920cd54a637e94988b57186c2d5890ca313026c8c45527898e12ba884c09b0351197e37c869f2716458432f91090f1d54960c58f34a723134c9c855238bda1bdc0569060a03713a480d552189964842414c54d1051547e013802b03610cc615c825d06620a5aa8ec8bb0a391fae416885d0fd5546e04680d0aa331dac12d85d50361545e8b48150aa2b1334020804d020e169aa89c30327d1544621387baaa030314a0c82e3082d53fe1408bb68d6f1adc5e181db169e109c3dc86fb29f62e9245bc0ad159921062a5861921dd20f604282508d6f1f845d241dba5122e94944927d2512287c3d48ba529f64534a8086fb16e642745cc81db015a53fa0edc4db031a17cc35b88b3116e233c42085cd0c72076a35bc4db031a17cc41e85cd11b2441447286b72a1120f60c685f30c72076ca84883d0d6e411c472550f82324c9aa86c4db11bd22461b78890a9331e9ca4c550b8f424a5223ec4bf08f951060e39440a8470b84a1154618f4a5182833c7a520cd4b1e07d92c6828f01bc0a354db8eee536a337c7750cdd520636d9480aa13136c2f284f4aa0f1bf43a5550582ca4c9aa81d49d020e08a28a5d14b1f5a3afc0ea8e1090f70e0443d8d72aa0310745e194ffa6762b32a7ec4d10a7d53ee3f28bbc841708cc0c4861511f21d3c10546c191a6236448591050d82100a880c6f52201408e38094868d1306248ef86892045412e074904aa3bf0e0421991de9aef10cc6bb4d73870235ca941c119250553e61b4845ca9ef2ddc3048b78a9eb1b7ca7054f388d21232911d0332172488a96ac6ff0e524b52a78c7290e95539e2a79268a5474a8c1ad52078e4e481a243c5730aea121ca735223a4461742a77c48d0af153b636a8510a6734ce40ec81d11c154ce67cf81cd1c794b46493903325a14a263e99339251153ae22e8226a9d313342bc50b1a9ba187c85854e78272022299cc7d90fb62e7c99c90eca9c31cd4a7054e585a61ca41b4834aa6734ce4945492fa20a24bc44a87f70a96186c3e386bb0ba1538e5cb818d14395386074834ca9bf17fc9bc53398fb21f6c20d8435070247045c78b9f229a1bec5b587b709b6178c509818d07fe22543fb85cf0eae537c99c8ac2a9bf0634167879f09b61bdc36287c10b99514ea2985cea87306342f69438a9bb1c7430f87c6a9b71c7431287c6a9b30b4c1a654d78d9a1b543a5470585ae1c12a6ac17102a9534e16b8372a9a3436c5cf54cfa5162e92a66c18d153d515e1c084049aef0e043ce818f297e515c6bb54cb8dfe1d2a87fd0ff07f9440620f910121ff43fc3d954c98d8e14442658544a7f30b1483d52d1883a4fe2448c2c127c24b4243dc281112221ec1df54c7805606a2a62c07f0483037c8ce423f847e0184120541fa2d20562461d41f1185530e44b8404a24323e4890888ca9830d2415e919ca5e3134c29f4d77a5e2101269fc6c30d7e34fc6bb54bf88660e040c79452a97b109c84386cf255552ee9ea81b0a97341e41eb54b78fb22e92a5ac90b11a61722744c1f11d1152ce2108a12a8e31374a3854b181d208a2a57c6d7062952b637f8312871b1da41c684ed0bc1502ea04940b0bb152ae37f83148cdf1c5c33754a98c362a628e7d1cf257a0a62a31c2d108051b9637288dea67f0ae499f437785720dda814c43720510e361c6946291f7136439088faa94f1f3483687c8a94b1bec3db547d87361daa817c5550f4a166410d947d205d50460b89410a94718a45fc54a18346506a96ec2810cdd4b6e96d862925b94b6e96d8a98a16342c4877549fa21a1742a4dd49b293e18ac3118be6a93f30543108bf2a93b08a4112809b01dd526e5548a9f0c3e2a42a4cc72921ad50163949404a92f13242ce549585720dca834c7a30e6641a2a49c4570f9942060c690809f1711440d18f8aa923103437046f38de62f32a47c4570fa1491e08c815d248d52162139484a8b34f54a2c548d83a637baa45c181049d52263808664a90f010401f8664a90b113ca0952c383664b0a2acc14d0ab204b2a41c72908c552061c58449283a067c8a2819b111d51fe9b380c4a8fb42dca3dc6d90ed542de1c390b6a84b4f443b5540f831e06245214291804e0e34a07829104b21b542749424a8f30e1420c447d8ca611f2a3bc5c7276151d60dd8e0ea8e70e14a0d54718e42237a33dc05100a619eaa37c6df0625217e141885f105d51b60438298a8d7136c27a49038502240a97fc08f01fa06d497f5247a48e04fa961c11b02ca4b0aa34c38d281d519e323871911bd51962aa876aa8c70e3c01854618e6a13a4370545f812a06c2a2ec29507ad516e1088246a8b3096c0d854579122173c35f890aa8ab06345524869865621a43365407870e501a33cc72b0cf1514e3cf88d311b2242c88286c10809501e16a9406a8a306240c78a40a89f00a401681a8a0cf) (ReplayFast.packedGroup 6 0xeb45e1891b04c2448c99786db0d9207745459411145a33a467682e7198a294c1898c3b05d62b32173c7990c922ebc3b786ed0836190c0c3818903162d3c5cc8425246643cc2fe9031159a2be42f18b7317020b9c47d87b283bb269c99782650ece0eb408f888f143e04bc5e18649175e1dbc376864b176e0984891841b10161d9436d86c905c6053c2168b4f171a0c4c05d80a714a62dcc2fb87b3123a247c478883f1b4e07745c0818d24d22e62516d09f143d111e3b3864b0c9e0f549378409088e0a6415e8d0919860784673426184ca448c1308425145944d689a8c88a19f2a2c84fc2331749425e26a953c945b1d9cac6826104ca5084ace4261885a566c48d8265265e202cac6876704c2275ca4083ad145a10241e98a5f857242f2516c11f13ae1b6c3b386490c9a106452f9097204e493c84f8087058e14c46848c591b7212349698d9d09e628b284bd35d0e9234246738c8325a6078c4f64a5fa822047c52f85072865297e4eb9027213e40c42e6c5310c050986919959b0246061cac6958514be0db4132932f0ece50841d69481111e09840d38535178652043248baf15162e045cc8acd143e1dbc26e86210bde173484b954e92375634325864f1236566c0888173219e0ae414c8369240210b491993a1841a091a900c26522471d9c1d450cf9236566c0b9876707a6085485d4d0f810201fca9e491ba65e56343b381131a1e246c98283d692371b24368874b09a61924325891b057a06043c886ae9a1f4cbc68750399a2235141758c449a1f1d9c1ea83d302e6246e36886490d92192c3a584d302260af491a86ae91b7353c68d82eb189d195e3b7917a87c3350c68782eb18850d7615682b11a190996132803f265e202cac687670c92193c1f083ab06ba566c15f8171023e09ec891888f06d242f41e995a5029e118490090cf0a6a2f0c5d781870cae238c4678a8b143e2e645c085ef09ba54fa1aec35d2b1a40e4161956887c3563436886490d92193cac083e12a761d2a1f0d58106ba563436886c90e9609d4ab4435d8f220f84ac6880b06ba4cbc3c782650c92193c3a4953b175e2f0c5d286ed0ede195c46d891b2742106c31f87b2a74313443b383ab02fa4e82ab3c2b102020d8a1aec781007e4cbc39b83b30c92193c6848cf10e921a9ca9d8ced05ca0ac41ae95ab063630c685e926e901719f4ab3878f18610f8601f84d1265e1d9c089818101120adcabc435d99e233b41f0880b06b956ae2688177225e02246788ced01ea478c1f053a1807e1b6c364831504ea4e82ad4c5030919448e324864f007e0afc891827aab4f192c3268593095d5696325864f110a566c99787670c92560492883ab023e50449bd954d204d568668586531a6530c63248c310c965682ad1c173048d5676997876706d20dbc18190bd2b0e0f4a81cc6d10d921d2a05cc88f0d92193494080b92071559e33e958d0da21b24ab3874aa73f0104324864d09964e7c1f75567ab3a192cad0959d0c9230c63259567186156865db868117815676ac686c9135625ecace559f8466287aaced2df022a0fbaacdc7670c96193c1ea888524dd4bee97d8ce8ab0f1b6c3b386c90626566c1b4836f07ae1184ac38149043e409aacdc6db0d920c4c1b4836f217956661758c58ab1b56345de8ba507da470aac6cbbd0c92192cac686a92b221e4426a8ba50a8e1f8c8a68bc2ab2f1f8c5e15595857a42f2ac9c7650ece1d7c10a821122d95646324864b2b1f020403f86acaa67192c3269532ab1b2ef43c791c31749562e57c8357159956263028b98ab0f1d9c325864f05320f4caa68460ab0b1d9c19d833907a5560e08f9026a3871f948e155818c92193c17f957f857e09eaabec6d10db6114c4528213069d55ee1e8834eaaf3091c1e9821507ad55de68d86531b2d55d63b29573899a15d2ab8c79109aa43f2ab7c51301e14cc60919330aadb1924325807f0a6e1ab2ab5c4d10a8949f693e8ba4aad3134ca9e54f186da53c2ab3cbb70d022ebaab2c6cf0dae1d2aa67cbc3177a1f7c5e0541da4fa533c5d0527da4fa2efc3eb8bc0a4fb4a2c93e42e385c6067ca0e4b6589b613745b254478222511a88ec4d12239558e2628088aac31f5c50e555f8fae2e5a577caef06ae2b02aaecb9f0faa2e8aaadc54d244955662da878caaaf1a943538088a81706b40d4854f004e502aaaac73109be14b2aa9d5452095176ea0490490bb519de34b8676918b152c47688f321722314420863b0b11554602780530b3d50be5de87d7173d50564478930a74f068c7c58769285d47e608f91f8a3a7014c9d351c38fba2f023a7d0f1282a0cba104c74f04111af620e91d2865b136c8e14329865a1af4194432b8e360caaaa7c6f508461ecaaa6c3d304360f5aaa5c1c71c61488e0f18e90925f186c2a5892f2446101449395498d7a1f1aaa3c6fb2139551626284aea1571dec85554258f4a1b642779424a8f71e94a3d85e0aa871dd43e3487b8efa21eaaa0c4eb01ca14b2a9fc6210b991b9632286e4aa7b192c32486ae9aab044c396432b886235cc1408d55065554ee161827a9e030bac7805539919e248c2e685cb0d761d4c3e350ab8e3242aaa32c095006119be3d294648a3b19bc477851caa6f0894a9ac09b0451508601f803d075927065eb89c08d6f1adc591487380f200fc01e80772841))))) (q (q (q (ReplayFast.packedGroup 6 0x9943b386490d92193c3db8c710f1e1e44a9d880a98e30774a974ae78c96193c530c2bd0535111e69184471ade2b9c0ee82650ece1b6c20b8d5914c2192ca1083a90756490445392f695cf09946ac8a6103ba1b443b286db0ece192cac28cb128420ea41d588a723f2047c0ef821b042a087c4478cd128f633cc6389583011605ac07c834d01a22b9c5828815031a211411d55838ece1924327942107520eac9289582ab0b09946ac81dd0ece192c1dd8d2b114e0ea2530c04f00a22982223cd2304ca077436d87670c921b24325864f07520eac57c952f2b0a54ec99d8bc3088e0c5490a9570ab0b0774a9782650f1d505e6548cc30cd232da667cccb19460eec6674a5794ae33aa97bd1f914c1348e0ee864b0c9e0c6c14f8d2308ba56146974d2383ba0c6c36d8767282e348c20b864b0c9e0a7c1328649175e26ac4d3952f25ee332c50f958b19d60444a1e944d06ea555c3c7558bab0206cc0dc81b5191a34e461f8571021a0c0cad0944d06ea555c6a054178c96193c0ee831b053e26ac4d392f72482118c6974d23863607743259585134e26ac325864f03ba0c6c14f8d2f1a46118ca0b840904ca1b443b386490d921934a97958b006250f456686a50e961e4426a953b0d4e342c1758c3f075a043c0be9370ab17192c0ee864f06360a7c6978463282e10240ee952f0c961924327831b053e348c13287670f1e1e44a1e8acd0d4a54ec3538d0b05d60eb461f810f2751505e36d87670c9e193420b819f033626ac4d38030a0eb294c03693ba94c332c41dd8d2a939f1df438d8431282d1a96ac58bbc84cb273c132907504ca07743528085010e13345304a6394c633f2acbc51321194bb625d84b91b6149f6324864d25d9298e67586691a11273e352927d2a62565c3c6494d897e13046ca43f78c96193c960426587ee253413286a503ba1b4432486c90c96193c3a58a63058a0454ac0829b2b3a060c4e795a1176e19a4acc89a723a556760ee86a50f1a54baacccd930ca6345a1fbc3f709a2060c13286a503ba1b44364864f0c9a1d2c3dc82c5022a4f0c9b9937112f626ac018494fa482506a4a6c6a504ca077436887650d921d2c08a8a632b324cec3dc83a30e5a32846848577058a1a940c1909f18b2071c4a7894d0b4d566613283f72b2f26acacb43f78d4a1b2413286d10e960b140ee87650f1a0fdc0bd8576ab2f1a9436486d10e96077453181150b4e25ec93e42658c92193c13282c104f64ceca98cbbd2b2e2e92207c2c527b90996a98840f0d4a0774324864b0d6e2ebc5db8bbd178219fc3c68d7f03060e8c4738ca118b2192c5db8649175e19fc8458265143d54c635281dd0c921b243258baf176e2ef433f8d211aae298c5d287e317864cec3db8acd120a566292dd2fb1a11103e3b3841b081e0eba920c19b2a61103e364841b0f72496c03882c50576567436d86d1069a0d2c01e841b0da21b6436d87670d9253fc20b844d0242103c920559da4b601c401e86c908361ee40ee86db0ece53fc208841708c60484a98c19f111d54be35b8bc0a4b71b2420d87b90d4a07743b3925b0f1a54c4a975585a5ee2be2a98c06d0102106c36886d90db61d9c3af86c90c9653fc20b856d14a614442da846f242154be35281dd08361d9c92d9131135641eaa7fcb4f2a5e2f0a97bd4ff16454b6636886db06da04241a646a58d4a2e9289ac6490c9644d2352d5310c96077432782c905361b4436d86490d4a0d2c89ac4d325b11a96a9891350f16192c0ee864f05920a6c36887650db61d9cac286a50e920d34084958d25ee538410f821d22b2567297bd1352b0a1a943c582c90db61b4432581dd0c9e0a6ca988749069a0424ad592f308be458c36495a508121ee497b9234ab5705d49b993b6ab4b44d4ac286a505921b6c36895310e92458c32581dd0c9e0a6c1a6810920f61e2cac687650ece226409695a501ce269c44755a58eca1d9caced47b138234143208daeab1b085c82b558782221cb2ac2c64b03ba192453191a0aa632e9489a878b0c96077432782c905361924a988af91aaa4804269831f23421d24abfcced0c823532a9fcb4f08622c8aa98d1350f1654c46c386411aaa33daa98c1dd08ba118c36d91350f161b2495587650ece192432584d3234225eca98857724be0e8c20b819f1356223aa98d1350d921924325878b09a646844bd82c90eca193424684ff0a7626ac24352f78eca1924326808502f615d42bb84ff0919493e0ee8b22a40334dc3208ceaa26b192c32482c903ba1abc04283f6a13f04349b89058945b135416349a9a26a246e0e381b5190d0b1e163953c91f71924327957e914b1cb412881730496020c45241dd83ba1b243dc841b0c922ebc99d8acd0de256349568a1f169e0b3c8a6909d16e62e640569052907f08cc545480b8ada0eb223cc2c92ad107760ee83ed24f9111e4d586db0ece294c20b953085cf192432582c9099e1aba132c1c71a11098661d8ced05d633a20eec2650ece0eb44d289a9134e19245d7891b04c2448c997880b2b1a1cdc50f81dd07aa49bc1738a8b29022294216958705420af41728d6d1a12355c969816b0ae2141c97b8d9d08f22dca173c1dd24de1d9c1ea8a1f04ca0eb44d3891b22464cbc405958d03be111c2168b4f08c2561c0c4834314a6328c62f81e91989077650f82650ece) (ReplayFast.packedGroup 6 0x87c99e8d33054a1a0c0248871006a4fd467d816526061ff29fac1752632360c36d86d106aa0d841a6821f049d4cf607a930b82024b3e1278cfa86c34c646c1836101ea03fc08080fb189233ec63b8093042a03aa1b0cd33054a1a0c98c8d8302ea0124438803506c24c0c96787fca607192432584b5129a4c2c6ce52cf82ca4c0c67d43619a660a9434193191b060f2443880350da20d846ce894d058e059467d821525871f242314361ab221cdc1b04683a632360c0ba83c91a660c6c3418d49064231dc10f8151004a04240754683a632360c1e48817259e0c6c0ee846303be1a0c10f821b19f631dc6cc8cd92b66497430992c2a6174c2c1b05319885e533a848d19f0ff90f263689091079247bea2a8d82a33f0a941548d49226a3672848c3b3105632d40ae8119028632c66cc8b378afa192c32685810b0e3654a938d928923077c2488c77020e0cec9af8cd903c225c682b8cfa8923077c0f48cfb02fe42ea19bc2c50c96193c14d8337217a0f2c19c83b31b0632d463b820126510b1e02482a90ff90a0e02480471a660f2c65a425398ee077c248951b04a604c2000c00102220a0c1d983bb196a05cc341824685070b1c1414683842a084c6c1924f18ed0a0e08883dd04fa1d9c14183e50d061e3cabc8b1e8d070f743b3817907590f96324864b09a643f2141c111054e0f7413e80490c92193c01f82bf24a256bc624817900660a0c1f28683212212d4ac1808924de25b2341c0f718ee013482743e587ba36743c7866912e2558c6c9428382220f7432582830f1e32c44ca95568507192c5d94001854e0124324864f263200f43418b37058e467c99e8cfb022205e48f783e5196a22044438797100a0a0c000825521ca345415f9251189203dc63b804d1ade44740448cd91b2a13149fa8d92a67b2cdc8cf82c70d060a9c02486490c9e0f9c4408887100a0a0c000825521ca345407e9251189147be98c8171009e2cdc8cf82c7007a0a9c08883e5209e22046ce880505060a2412a86691a2a364c15f9562a33f056c0b5816119f632d408886d11b321f240ee87c52b59306e0248d15183609548cf4b378d064c6401e82a700921b6436d86490c9e0ecc1dd83b7196a360c027811f23f2223cad281df043e086c0528cfb18ee3364928816b2b664cf460d91ee8d074c641ee827d0c92192c1639583196a49bc1dd95b51b3a1e3c59b8683167156d625a95b18c92192c87e5583807a013c0b8894d209e367298cc3dd0c92192cad79583077632d498c84b5129a367487ec74921f94c661ee95af2b060eec65a83b71b0656c467d95b3192e059c98c82a70092439444382c707d156ce07c80fd18ee312410f833b012603d4075494d896a253425d95a71b2556c61ee95af2b060edc6c183bb196a044498255af8ece56041d55583992e059c1538d1504aa0a0c402888107bd0b1eac18781058e13543c38d9492e3192c0398053265e25c41638d930cd23672ad6d3031b0556961d983bb076e32d46c18173042a0542ac5c30726b9560e3c28d9ca71b192432586a9058e1cdc1b08d489b370e946cd8c96a4a70594098449198ee03dc053804503be192c32780112ae2562c10d8211196a366467d811902be325c429881910ba1244699829f0636560a429c08d0c9619349c685130a2e4f146c944918066214c24892531abd124641687670ebe192c15383bb050e20040a284b50afa1244acec46f1b25562e08b8cd90236047464b8cb5007a013c8135253874635c41d28d1505de494aac2c2a707760a0aac1c1df18ee03dca8d881d10c2192c327829b114e31c41508d151a920bac1ad557b86a631c41a755719b06533e36894559b32503e3e892f78f8a0772927c64b0c9e0c6c193829f1a65307e36886db15ce55ecaca4c1d81f204046364bab97561f6c5cd47d98fb22ee43ed8c1c8fb31f643ee8c1e999f0af4ab4494f8d0219fc5dc480b8e7a2ee2223d58303c2078c62e4265995a047c64741dda49e111c21782650db61d9ca1081dd086210f45458b4f1356490420c41dd95f2202c223842f03ba1b4436d864b129e229c1a58ccf11f5253e4058447085e077436886db129e4bdca2a834aa5ef202c667c369199d253e40581dd129e2b9c638940e929f09943b383ad0752202c223842f0da21b6c1a58353009a35bc4a752d9877a32ba691c78f0f2205f4aab494f922610b2223c1dd16460774a978d2315f2253c40584471356333c36481dd18e24b64132878f0f2256043b3923502fa0eb2667c265299e32c6324864b2ae21e3a638c64b0c9e0ae414d4a5794ae33c24a7c1dd18e2202c36886db129e51541a6494f888e31c44a7876704ca5084ac28b4f03ba562c658845f0db61b448b18765043a087c667947b1732063450f494f888e287c63886db0da2458c3b382652842253c54581dd2b1632c42048ba5049608cc97b8cc4ab17202c33e940e929f1d9c4a7558584ca07743b39255075925560828954ab0732940fa8c62a8ab2b9ca0752558db61b448b187650ece192c327864d114e0e9c1a6834b08be038c10f821d24a9503e13286d10d921e3c3a594cea5ef061c3b287671516287c0c5947b1731333e6b78cd50686333a6b7c03d0c9e193404d812100613566a07945513d932c636886db06962b9c6c846b5831e182c2f386b498e3348c57c480ba676)) (q (ReplayFast.packedGroup 6 0x1b6c364831708361ecc48e88e90caa19f4340878d174119663248bff0dda1dbc3258c010002325c211954f1ae2247447486550cfa1a045d083a30f250f2651c933b0c024fdc1298c488507192c326954484a72b440568bc4819700042b68c9680d305e408582508003032c1298c49000233ec98681cb050500060008d4900d2360c1298c4902161b4436d864b0c9e0944452808302e60a6c65a8d3306960ef4464406984a6312408580011a9201a46af81670c96193c12581df0422085410b8cd9196a31dc6cc811b166e05044178251114a206c041829b258e34ca129c0cb0376071c66c8cfb04a60ede108824a84a701a40658001037633640e38cfb04a634cc6a48d5f0da21b6c3b38d8306960f4c18f83b715b9094e36886db0ece192c327825321ee0844107820d069e0f5414f42538c96193c14d90bd2afa092a000c0cb00d2357c0b3864b0c9e000462481c704a633ea000c0691abe059c368864b0c9e0f240008d33110a47ba1e4c0cb19f64c340e495131ae10d86327864d0076519219bc2b9067242f2065c0691abe059c09780350ece192c19b80cb19b2046c1d681312b5e207c41288271a92205443a888906c231dc02280fb21ca12d483283e907661e044538d33258e0c8465a938d129a36721b0c1090196336408d80691abe059c0988827111204bc3b383ad066e192c83283b3114e34cc98d83bb1b0632d410f83612b4633ea1b0c0cb19b2046c0348d5f025e1d9c1d681670262208442395af1a92040411d81e71b3102be04780ff015d032e034812f0ece032c1d64253800234cc44295708197032c67d8361189219640348d5f02ce1d9c4738c770792084410683d51b06493c12943c991ce31dc0348767025e0eacad780cb19f6357c4b88cb50d06491c1dc83c91b0525c608995a291cf01a43b3812f075656bc01f80cb19f6357c0b3804d0136083c998888f1b3232d408b8b3702624a0c40f82050f2e360c1e481428cb301a46af816701fe03dc6a48c770002083c699833925750d86097876511cd032e0348d5f02ce032c07e80f9189231dc01d804d2662366465a8b3703da4a0a065c0691abe032c19bc6490c960a8415a82b11b3a35243a484d30d59032e0348d5f02ce0cdc11d80cb1b06077c1b0880d0cb201a409788eb8ece0eb2473c3190af11966034812f2b5e357c0b380350ece192432783ab07920f7c8328887022e0014005811921ca23ac65a894d1892367405782e52a750f26204803f0da21b6c32583b3114e34cc1dd8cb5009e4cc41a6845a86c301a46af81670cb10cde0348d5f108e20849fe40cb83e63662034c12f0eca15e40658d4906c233ec080833711ce01a441091190db61b2418c8c49079202bc0058d9b062627ba34ac10f0212312463b83c9011a02ba1b0c8e7022605fc36883608197239c368811501960cdc67d817f06c3516c8f7433791ce071c0e58c4905070c646cb40cb91ce04bc3b386490c9e032c62492512a260eba065c11501961cb467d40cb996201a488c80cb18ee023405782e5022a0b1447d8d1506e60c6c89a8d9d055e0a0c41080350da21b6c0b28131023232d44a6880121ca2064417951b066e0d841a940cb996244d46ce88e700d2208402680cb01363454157897119f6059434a813105ca045c08c888f196a01dc4eb8219129a05449df831b0766306c6994cb191ce03f407b8cfb18ee25c60bf820f2175239e4b88cfb00d2446466c88e7189206ec6588d4902fe046c41086d10db204c4030816902ba4e5c98e8d95196a13c417284d126da569c296944701d242ea658c0ff07924c724b8ccd911ce31240dd811b00d2208492948e799b2046c0348821095e33ec98692528507012414183f71a6512be087872c892305fca2d43c98c92193c17282eb24ce34521b0c1df0922078c65a944319b1032e02682c500d24464324864f007e09ec92883a105ca31246b881d30d2a4c740ae8cd9266232d2034c82b00d20fdc1e583c7076632d41e48d8280d3239c6998361196a05748cf8035009220ac25787fd01ea0464034831b01ea20ac45484d1098a134c6ca8d931b3a4d5c2c1866903be032c24d956f18ed239e6998361196a05748cf8035009220ac25787fd01ea20ac1b084af196a34cc42d88a900d2134426284d31b2a364c6ce858320c619a4009849880d334cc1b08cb502ba467c01a8049105612bc3fe81190ece1d7c32588e71b2a4bcc2378d9300d24d5c1de81df1b0612446a4810112e1239e6998361196a05748cf8035009220ac25787fd1962060c08c815d121e050c0ef83bd1b0612449858d48895f32d4325864d096a239c8488d9d0976364c25684af0a4a15f46cc8c770406243a848c2c90f1655a2473c4b50ece1d7c3258d9509724bccace4683840636621e4d329040a36621b0c3c902ea4c646c183611a9204543418c49212231dc10f833b01d600940a84683902e4c646c1868306c23524981807b022a05d41e493c3009e34cc42d812f0ece192432792511a2a0ebc12a82a311ce0a14aab8d9d0cd213146c95091902e4c646c1868306c2352498184b502ea0f249e18d33009200d407b951b03be055c2dc8d9502d24242981c115058a05d402795ab0112077c10a821f007633ec63b8c492b66546a1b0c6d10db60d541b0834d021205d498c8d830db61b441aa8361069a) (ReplayFast.packedGroup 6 0x208c4168bd9186e013c8138117023e04c461a4bcb83fa3152127d27d0226289210ac4cf042a03dc07d89692b62310210ac6490c9a133c24684f1042a203440c93b124fa044c4b495b11882093c06b889d83be2892127c31b0642565461f42158c921934267848d09e2011412781df250e077c41688230c9a1924267848d0da21b643b2927d12d2176444e8531179630e45ec8c37042a1f4462392f718a92f661e7811d186a4d5c5ec4bcb8da2083462a87c91795093e32484cf0c96044c82b824f01064574357489d90461924267864b0d5a468415082c3188630f401b93fd113a30d45ecc56f18992896512824897a71aa48d08790913b12e49f5449b8c92192c32684cb24fa25a42468c3b09e200cc04680f701624a1c406880903be205406a831b09365654675832121fa33b224dc823113a011468484bb17a633fc2b78c89079e329424d8cf102ce0ad4400449b89360f2e1e583f68937342425d848f14c633ac24d83270afa226467b4bd38976217402287650b424e942ba8cf1074a33a41579343194a047c8fc93b707660f2c67b939b19d52cde3b286490c9a55cc24647d980021f645938969198a30ec4d481c30ae23402593c00124fa044c55ad1530eca23242ba4a2580821d94324864d010a020c037807d0302121c24641478db61b6405280410eca1d9c3af86490c96193c326805309864254813848d0a66051c124814b094615bc8b641478302051a510c00112d3192432684cb2b511f660008a21156a28943ec494f9b6a36842c38cba8fb3032400086d10db21d9432486c90c96193459385d92aea12342ba8181022609249d081df04221f440ee8b371796144c298852d212a15f42da86a912d218c43e287d9184a1edc6c8894f184525a664d8d89189e32ec487808d01ee20bc40d8968979707743b2864b211a167c5eb897f92fe276a59bcc9f1b6a075462a4b27a4fa000257dd2d715f615fc2c08cb695f7367c2c38cb8956b28840008a2b19112a46027812306c128ae324864d099649f42468d010a0628aa520cc891a0228ae0ea8c3a944328844648d04944300042b88a2111923402510c0011442289604a937e944300042b7864b144a42345108517119233f2512c4cb0c921934246856f008a032402086d10db21d9436d86c90c9614b42998053212a15f42cc817101120a849d08cff187618bc01980f703b233cc1d183a719e205bc40184c11a12413c60f8ced062609841a68ceb06422ad2510c6d90eca178c2ec93c714421b44325864f17b2276c5f68be70c3a077454887d10d42115c1088afb053e2c9c1408cea944318bc4648cfe93671d9402780530b3525c602691fc929b05f49bb48e98c7e07443d88a4c91cf17a450e46878c92192c3434875823e223a429d26510ea214a46ec6490c962892464c17927c922960bc908a90eb17a42f68bd290a7499452685e51455209e926955c8cb3141c9fb462d948217c451043798be617d45e540cb8d921eda000c6d90eca36640658d970bb20de466c85c5000231240e18631147d00066cc80cb1b2e0de466c85c50db21d942ec8001192e00f4325864f0c9a18b4026809326ba00c499d811f196a2cdc32c859f098a4bf232ccbf9146e17d45fd462d86f233640658001192e1b4436c876518ee1964289852d021e1314141857d104e32d4316859924c605f496748278eca1a56ad385728cb331dc0658d990eca19642b986950a2e364c40bc4d12b4d1a566cc80cb1b2e0de466c85c50db21d942ec8be70c664f6467d465986f233646cc8c7703fa032c6cb85c50db21d942ec864b0c9a32d459b862d152e16642cf84d1095918b61bc8001192e01a411143798db21d9406585d91b32000464b86d102421a0c3168c4914a602540278053228255440d88cb50a5a0de459b8bd7136518b60008c970d0631dc07b80cb1b2e36643168113022a33ec6a481f10c66073c4298817102a44644228695047a05ac6af462d8002325c316817d09a21b6436480cb014e14443418c7701ee02346cb8d990da214fc289852d2b4e32d410180d3102a211432c825119f5196631981cf02be08f2316c0cb093b1d942b943c9821e141c063933b0c05032e0658d990002325c1e4849d0c7233ea24ec17d27c90f260658d990c6a3652065cd990196365432c8001192e00f43b287670792170ca3d831918921a0c63b862d010e01c403f8083033a092467d85fd03e214fc429851309391a0e0268d6e8cb315f42bf82831b2518b66cc864b0c9a18b49e38bd90966145c6c9462d819236640008c97007a1b4436c85130a5a131414192f3225e33ec0f88853093b237431643c9819636546cc8001192e00f43b286490c9e0f242be85992aa24f1c2cb8171023e149424e888f18ee011432c933b0c024fdc624803301ee1a0c897827b26e233ec68a81152ada05b46a48d9d055625344014683a6764fdc62480f70002325c0b8807f04a233ec0b681f110a6205442282428cb3032c3b28d990792165c9e3852518ee55440008c97007a166408f888f0116127428981710afa365430185070a6614c4624808901ee196440c80d303be07c487b8cfa8cb31924325913700ce1e0435487831b390f266ca85e30002325c1418d930afe28e41e48c050c06141c32c8ad10d060e946af87870f222e82341c64917fe1bb43b7864b1802))) (q (q (ReplayFast.packedGroup 6 0x132cad880b502da1924326848d09e2056c6a78c6d0c7a4ec488c8847047a07c46a942e78fb21d942ba87670c9601342fd82e707ae0f4c2cb937a8fb301445f6415b816a05b4324864d0002132c24684f102b634e4634863d27c5056e36d86d10002132cad8834d054a056c15dc32113f1056e1d98001016a31f431e893f05ce438c63740b98c92193400084cb091a13c43b28575144202d436886db189a03f45ff880d102220248708861102a0aecad88d4d02b631ec3ec80b900a2458c49a83211a6d1f6607e8ae71a6e0c84a8d81df03d2276a0adc00109960aec3b285750c92193424684f11442313405a80fd17fe2044430880d21c236ac02681090d06337405c8bf91836056c3ec82c921d1306e05a863f25fd2fe60ef81e113b747e465c40b98002132cad88d4d17da34dc15280b51442313407e87650aea01043b386490c9e0ecc17387d907ae276c08f81712a760e9c05c4bed95ce333c173879085771d9400084cb0aea1924326848d09e2288462680b501fa2ffc88c8bed006636c415d884b24b234dc5fc82c697ff02c49d8808f18f61a0c66e4bf9989a1b6c364864b0fb20e8c1d283171aea346417789f2857728846268bed1b62367c05a80fd0066192432680010996123427887650aea01040288bf918f604243418cdd011e02c440682bb090d2fe607e80330c96193c9d8880d1012205415d829905360c6ca8d81ef03d2361c1e88cb885770a8415d87d926e92fb6324864d0002132c24684f1016a192c84685fb0a2631ec6d78be783e24a1a5ecc6d10db6192c32782bb05320a6c83783c7022a46da5e5cc3d074a310a593cb2719be06cc64d4b278372072c6434a2b8c9633746648ca3006e0abc02388030afa160c84a8cda944b28940dc81b71af121d60278874944b337c0e88cd085cf133c324864b23424e7c17349db8c92192c68c82eb13b6358cab383e70e6e1e0435449db8c92192c8d0873706c5231e9ed835a907302d40b68001099e56c444e864b0bf6312c02584b907691a2e05a80f90c9600049799095109620e497a89690da61a2c62c8c4d189e30dc6258c3d0c7a160c15788028d1700044b486d3016a03e4324864d0996123427880410da2192c327808d276220344048801102a0a84692868b00a20a6c18d80310112034408a80dd03d20d741e38cae905b192c00084cb25e6425442592f50c92193424684f10eca15d44b480b50082193c1d286d3102601340848683006241ec04582a1058a20b444ec10101fa3102416c839105a1ff488c80b11137313431e8c4e90974bb46cf84c11b5120e60b6815f197120b687287fd1096446411e80b1186e078461c48138da64bd46418c7b18fa319c6198c5d18f213040b6863d055e03f42c188029017012c0248d348fb305b40b58d628da700dc0198c3c8d170a8485e8d248ce31d9c325864f05320a6c1a183d48bf336c499a8da88b8b349c96c8d5a8b63330c25d8cb681a701bc12840b581a600043b286490c9a2c9c631804d099649f44b48109091a340461d84f10b8a342405a867105ca1a2c67f85750c761a0c1d28cc519e2070c04785f90b611a2e3388d0900821b4436d86c90ade4b8c678878f2b5e1e14676874b101519c668486d10c921b24327827b11f60b04676874b19e21e3c39e86d2816b1714265810912d21d9c67486710ade322451580b504c254541d640b58ade1924326848d09e230ec020868b104a203c42a80b7016a03fc0068ced27f65454678468b9912013436d86c90c960f3c9fe8ca519e2569c0bb92e320de298c4f946718b8a342493e8d0119fe1e3431d8783174117e634588c68b8b25a461d86490c9a132c24684f124fa34043b295b119da03fc3ec867119fe15d431d8683198a070c98e8813113617e42e28d048ce325a426595b10fb230ec67680ff0c92193424684f10ade42446448cf11456059c33880b68fb3192432782e52a760982369c785177117ee292908c828f1a1c5d040d38002034c5938146893710d40ee44818a26184ca4d424f8a26184c4ed42159896145c62a41478c96144c8468cfd0a2e3412069c7d90002034c0a386490c9a33f4261848d09e2014c020927d12d2340461d8d0527624a1c0fe8203040e204c0ef8cc5194a33dc44d81232816569c2048cff19e618bc2fd41478002192432684cb24fa044c4b4848d09e2051c1278c4a828f192432684cb091a192c8468531212a13c44b4811324fa0324512814703be083494392f30b6a1aa42408c5881a71f64000849b042a192432684cb24fa044c24684f101a6093e44e928681a725a402280c918b212ec0698c4101f60acc12786d302e6044c9d046d392d230dc3698c35103b0574a8746d392d230dc24786d10db215bc62692f30b0614b4517424f81f6132c4b480411872093c61b81f526c62064411882d17b1093e61c8091056603ec25d8113008a0324027912f02e6409c08b811f186a4c9c0b38c4320de0b0461f8c3d0642095406a906310b22072069c96909960324020824f187202445e5883900c2034c40c8823105a2f6461b804f204e1b4c08f8c4302ce30d241cc96924fa313c0898be70636297c61f8327188e4c1461c8bcb012230dc62a85c50b0e20e2127c969091e1b4436c8765049e083461b859f0a5a31542c38a2e97cf25a4064804118722f2c04880d91032) (ReplayFast.packedGroup 6 0xb9c05a8041009a0cdc9988d391f3632ea1e9c63f01690d5607e80b9961648dc05c42e7800202342b5856f016a18fc64d427f8976439211cc001011a15ac2b780b525d208e4a89827f19360744649427f800202342b580b5039607246bc4239800202342b5856f164e02d2046c00124fa02320adc6490c9e4c3c9288d24817306d49c9408f90160f2c97a408d816a1d945108575011e02e444d81cf039a35e41d1808d011e02d405c823704721d942ba8033039e06d46d58db91aca337c2608789056a1a0c63e804521ca035644383e88173023c3b28575016a02e401980fd039e06d40e68dab19be35e40b68683074631f46b28045011a36e42608789056a4492046c0b5011e073c3b28001099615d40da8cdf0d0631f404681cd1af20e8c6b280fd0c92193424684f12b621f641d38d4f1a720d7468d832105d64a8c9aa40b9811e1d9400084cb0aea193451080b50082192c3278c4d189e05b40dc81d1187231143418121074630cc621804501f2056cad887d9074e02e46208c3f0da60d7403883210062022c9488781224a0fa425c888118962054846851301a9056e6218c4d18b21e4c3c48ba081731e44a9e408f8eca000426585750c9219342468a21016a02e404787d901c6056c627863d127e09fca9e907b0f2109fe00084cb016a313c31e8c3f009256c462082a5113a05b416186d310720ed461984b906420b9c625415b816a288400084cb011e56c444e87d902b602e4324864b006609fc5e942e78da21b6c32585fb069a27ea13fc67d016a05b400084cb0c92193424686c90c9614c43db908d101619045008a4514662934523877d0e321bb43b7865511c622b43368da70cd609fc11ec4b91005038e29d9590811f056c05c86490c9a0004265848d144202d4325864f011e01fc08a810910220a6c11e82e6811f056c05a80b902da192432680010996123427887650aea2884325864f011e22741aa829b07ee0a843c98bed105a038c979909510964bd45fc86831269038e05a8a210c92193400084cb091a02e40ad835507ee1e4c5f6864b114e1b4c327829b0542020c14f808f113a05b427887650aea010408f887502a2022c07180b112920f4a1aac08f01721d9400084cb0aea288405a823d18820b9c5f6804d0f260fcc83d423da61e02d4510889d02b602e40b686490c9a0004265848d09e21d942ba80410c9600cc11e92f3212a212c40587fd18d6446417280b12762022c1aa8137111d0d56324864f00e2013413d8812811f056c05c8a210c92192c6388355009e014c4d98947128624f4a0b85f90b061a140478c4a86ab02e43b28001099615d4324864d091a288405a804107e2023c5f693f90f25023e0ad8c71016a02e40b686490c9a0004265848d09e21d942ba8a210c9600cc07e823d25e64254425880b0ffa31ac88c82e501624ec447d808f10261a0c66f8ce70c7a28aa11ec0b501fa00cc0b680010082047c0b8887502a2022c0ef80b12232211c11e863d1b7234e426082c682b702e43b28001099615d4324864d091a288405a80410ece192c327815b06aa1a2c408894117da03f43f8882d110a0ae483d808902e20f52416cd5717ce353a408c6490c96045429d8d571a9e18f497347f18002010426586490c9a12340ad89450d1602d405c816d1442192c4a08bed00661fc42fd894910220f4e1e985c68fe302d451086490c9a0004265848d0172056c020868b12822fb4019894502da212c40587f110022034408468b82b61d942ba804f004201bc997882d074a1a2a408c15b076602d405c816d0c92193400084cb091a13c451080410c9625045f688110162425404592f3029a223a4a2c7650aea0a84692930f074a566c0278115090d204601980b1276200346418c6926a231e21f8c76507e11fc60ad83b3016a02e40b686490c9a0004265848d09e21d942ba8a2100820134084894117da03f43f883f18542121a1aac15b076602d405c816d0c92193400084cb091a13c43b2857514420104325810110220d5402681090bf6212c1f8880b0fe22fb44a0c3ef0f251fc6341803310021fc440680b10116002c006808f10ea332c7d18ca287e3056c325800106aa17ec4258765099615d43418811016a040405c816d0c92193424684f1144201041f88bed17f2012c4a0894512961a046d44bf980661924635880105ca0bac4069079272633221aac7650002132c2ba815b102202d408080b902da1924326848d09e22884020835512920fc45f683d312692fb662c8c4f17cf18f451343f18f260fc45ec49db8c92192c29892e69293192432684cb091a192c02580451282251463c8c830cfe4234298894887a713041e98c82926b00cc324880118d6203417282eb276241e4633481185660aac1588d21074a35b21e9c6490c9a0004265848d09e202d4325884b098242342898be71b750d5605a810106aa056c05c816d0c92193400084cb091a13c4510930f262a0b9c01983d31a8231a4260947687a702d451086490c9a0004265848d0172056c1738033262a0d54987810102da13c41e98c8318fa130431e83b487a700cc32593b1064220344048801102a212cacb927885cf1b6c3688355069a313c61983d3187d056e05a80b90002132c51086d10db656c444e87d905ce0d340ad8c3f1866313c62083d3864218f44fd415b8002)) (q (ReplayFast.packedGroup 6 0x193c01a864924a20f94049804d0076223c08b800f0a26149405887670eca51ec11686d10db61f44112841903ba052405c87c51b0902e6026803b0126223c08b8035066e193c324925100ae02e43e28d2e81730004233864b0cd24d845a388a9016e344c21c843515c102de00080390c92192c12a86530fda064460b40b18ece1d94a3d8035066e015c07a800100721b6c324864b1a7a347c6718cbf1b4a36ec12a80b108ce194c33493611556305c454821f0fda10640c88b608163077c0f280eb06763632007c00f03c207b4671400f806a024c026803b111e193c3249251022e49cc058833700c2019407a8001001e03bc2898525016e34f469a84670b0e02360468140816f1d943b3813b025a045c01a806101ea02dc97c813f15f60eec9d482c51ad2161c6b040b7806a019441787971156211405b81b901723694319823e817304ec0008467092a4d842c38afb1b761344ad840b78002338c9be8cda801f193c01a864924a2024c026803b111e045c3b28767027604b493980b1066e018c18d833b016e20c400788591996332405c93ac816f045c01a8337009a018407a92f9027e15f414180b7077a0eec6c28d5b26ae0b140bd911d1b0d02de08b8d2f1a6a0ee49ab8d271a6e0b149d4400f837200d419d831b012602fc026803b111e045c19b864f0c9249440328063000220c4415879710b2201c41b8845016e02e46978d2b07f608fc0cb81930bca003c23d40b98c9e1924928803b00c603d41de83bb1a26356c12a82c5226a05ec14280891b2213143348d84816f21dc42c80b9016e344c9d68d2e817334ac9d68d10816f0fec22240b1806a0cdc030806301ea346c69c8cdf04aa078405880ef06360cec6c483bd016b217c09f40b18276018403280010a2614944a78da10282119c046c82f1156125201ac101183a2274049803524e6353a01ac101113a307402680b5006a02c401d8093111e045c0468d52816b072c0dc8c8f14a63332058c1ed1aa50236319823f108a1e5c97c857d0b0e0a0c6a54035809a00ec049888f04ca32b45488ccd1aa606cc0f3803516162084423823e806b18e46a9400181620004046856b016a00d431c8db481630f4c01ac0b5000202342b7856b12d24ba401a889d016205949c180b5000202342b7856b25d202c40b2813481630004046856b0ade2cdc324864b0162423484a85b5016e14c435440b78002023432580b1212a16d405a856b0ade326c64f86331742423459b8ca10a621a1a058c001011a15bc64c80b5006a0004046856f191e04042b58b3709e21924327896925d230d40588ca1212232440b582e7048a211c88c80b705ca0baca9d8c8a81630004046856f12d230d401980b50ad64ba40258035191e040459b84f1099a010436886db0c960acc25d80b91922060c5ec80b1191a0424334834d18b64ec4190880d10122c1c4008815046a546a05cc4bb006a0004046856f191e0acc4b48c35006602d42b592e90096040464d816b076a18cc64f40b1806a0004046856f191e25a461a80b50ad64ba426680410db61b24325818320de323433480b118b6013488e92e30582322c17589f281630004046856f099a060c020906f191a19a461a80b50ad64ba401a8c8f166e13c436886db0c9603249d88321069a20344b2885d0112418c1608255191500d6000808d0ade133402081152b6200d465080b1193202e415a82a919224e1c64640b194420004046856f006a30d42b58b37047213c405a864b211a17ec058851318b607a494340b9816a00d4000808d0ade0664648816b144230d407e8033099a56c465080b90472012c25d83b4833302d45108001011a15bc01a8c3501fa00cc266856b166e56c46508115047213c402095150b4e316c027804300a64ec46428c99101a057c2b44035800202342b78a21016a1d9c01a80fd01f230cca8a95af075900d611c8035016a059405c8198816302e4000808d099a15ac2b78b372b62192c84690952b4e14c42da8147198500d605c8001011a15ac2b78b37144208e432583f1006a02c462589db211902c61f88035079e02d40b282c700020234266856b0ade2cdcad8823909e201041aa93b10162022c001800b264e0fdc9a085b1009e569c447812319b516c632585b10bf631721fbc00118fe192c2fd8da487e30b1c000808d099a15ac2b78b37144256c411c84f1016a010462c83552762339c641804d266236ec9a08cc2806b012c05a8165006a08e425d83cf0ffa04d64108134879f00040468a21022a133402082b5055e0aa41e78c43270e30fa1e7c001011a13342b5856f166e56c411c84f1016a4ec47cc82e511f6349419b8c66858f000404684cd0ad615bc59b8a212b6208e427880b51936313c6dc83cf02ca03f46d0804b09760b1c9d880b11f3231f400582e5066e4c9c47d8d24858f0004046856b0ade288405a8c4f01fa326c0b280b90472066205cca21000202342b5856f166e13c405a82e707a6313c07e83cf1b420b1c05c8cde879f0004046856b1442313c2b78b37047213c4266864b211a17ecad3851318fa36d465d8203250d0b1e05a8001011a15ac51083d3189e03f4266856f166e56c46dc82e702ca00d411c84f109760fc463e93b1101a44644119375058e0f3c15a8d3919760f2c6b243f1800202342b584cd144256c41e98db9189e) (q (ReplayFast.packedGroup 6 0x14c61b800f187603d400087650c96193c32682830afa166409a84c7186a12b44878513106220bc42b881b029230cc07d8c4107ca31640a195930422221403c803f187230fc61e809104d20364172831b06e5050e62a86d10285052662a800f18761b4410b8143a81e311a09ac00f187605e407a8250823300d4625800f187603d43b281192916166208cc7670ebe192c866846e806b30dc0008765091e119c01a8c35023231542c3859f026a05240a18c330406145c04641438b0e0004233800f1876018403280f52576462c289808d092a081444f8c4710660d0c0a18c3f0776415c6214149826a161c00084670eca1d9c61c947b03f2023454c8607152d04d62c3800108ce123c0078c3b0da21d943b381df011a08546198217041e03963e8947b049e0772045c00108ea1d942bb4035986e04d407a8035186603ec6208c5507ca3164619803d091e000436886d90eca192432585170b3e14b45ed89ad17ba194c33f868117962f7c5f083dd1a4500d60078c3b02f20004233848f186e03d436887650ece1a0c61c811d006a023462a859f28f6093c12481dd042e1f4201ac683187207e462a400f80ca000407e80f9006a003c61983e5066e316461f81311896119c334808b186e039461c811d03c2052424c8b0325f105260988c4b026b161c62a40e5800204c462584670d0630d462a81ed0b0e2284487408b81fa003c01a83e518b203e46198337187e04c4625866901ca0134998808a81cb0004324864b007e04d44e5408b801e03f401a80f918660cdc61f83e518b204c46258669009a00043b286db0ece19243258c39011600f40b880e5188a105c5a383fb188e087c9bd859718aa44740f382bf155604d63298c3c81cb003c07e803501f230cc19b8c3f07ca31640988c4b0cd20004324864b2b0230f43298ba6811703f40078c39006a03e46198337187e0f9462c8131189619a402680f500021b4436d87670c92192c0729581187a194c04589cb0322223c623841903ca2d1c55581490fa2126c59a408b801e03f401a80f918660cdc61f8c3d04aa00041f28c59186a046c0d98131189619a4233805700ca00e4012808b026a311c0f280150fde227c41d93610932065430c8c54826b1d9c10f93b70759039661c8c3503660cdc61f83e518b21b6c3b38c45082e064c01280e5188e087c9db95af0751039632583fb03ca2d1c4f0866901ca04d46254193866e30fc1f28c59009a192c0c88c4707f6079449b8b4713c2223c334814b0506312a007c64f006a192492880f90002192c1f2800f1906319c329819318f206640cb8c7b047201446388885076631cc11f8a910796317c3c98c6f046a07943c48bf7155a124c0a78c0a847f31cc63d8c79045a00043b2864918ba166c2c1847f03d6316c54d8a53044108e607c800f032e31ec0c98c79000200d41f28c830c9e19249288c670ca6192c634866904721e34616423987ca1e0c641423598f6320c324864b0f2631bc3c48c2c832f03e4007819318f2000401a83e51906193c324925118ce194c01d80f50c96134411a8c5d032e31a433489cd0b4e566c63783bb166908d62688199000203e4007819318f2119c01a83e51906193c324925118ce194c01d806501ea192c027817701120ae4634866917ea08d4451847d09e2150486d88af18fe07743128498846b215c9a34199801e064c36886d90a59065e0288c710b4e566a046c06100ca02320c9c001006a0f9407c800f1906193c324925118ce194c07a80530506131463f81970c72064a0cbc0f501f200d4007800107ca320c327864924a2319c3298283098a065c2838c7f0afa018403280632b4e31ec31b85a9119a4fdc42b82e504d9065e63f8053000211d43b28c7d0c661a540c9c03b0eca192462e85990b4e566c6378c7118d20eec59641318a4a04d2007c00f0632000423a804d14a602e63b28578816f000423a95990cd25682058c779070224ba007c04d0076024c4478035066e0f94327864924a2015c07a8767001e02c487a80ef06360cec48980b9026a02dc09886a11a3e4bdc68940b7822e000436c87650c96328c6538ca9196e505c939825508ce418c5a385df016e216a09ac64b0c9a4f12098c0010172194c04980f5016203bc01a90f5009a00ec44783370eca1d9c324864b10ea052ca3d86a10506077409a8131193e32340c98c988263024c87a80f501de1a840ee80010ca6077c026803b111e045c19b8130832744a43348c16826b02fc525413180c2018c3248131103e209441a8855268e09ac6658d3d001a44a40ca40b9806a024c07a80b101de0cec87a83e51b221a8497b8dba8163003c026803b0126223c08b803507ca193c324925101ea1b442898525016202e466181910fa24bdc6c840b98c9e00d4324925107ca024c026803b111e045c00785130a4a02c407a813503ce02e209ac33700021b4436d87670c96332c6648ca319b64d8412a81910cd222bc3e8841919aa2d1c42c81dd0872418a05cc64f006a192492883e50126013401d888f022e003c289852501621d9c3b2947b066e018c07a800108ea1b4436d864b026a06443e8841901720774075831b03265684329959926c2344c33488af168e216421a8288832719245508609154d064610f833b01d504d600086490c96329ca0b92730ca6294460b40b981d2) (ReplayFast.packedGroup 6 0x8d4020823b007a4d141348215008a45344c587dd049d09a67f7823484cb1f744c5424f932e35ac4ab89851302261c49c824d8a96548a124c0471039091634b878c847f186c2f5423b933a08d43ed898a842b153c01e8041042908e61768fb4846b45fc4d342158bfe15e20cbcebb1c1a06ec798414983fa07d477f41439cf607e472e41358ed215da061d2cd0b9502ce75e94751e650176385831280b7375475b81b51d4d01660b58ed080af0e0ca104045930a186c4c3400981d21cd4229834f06921b7c14a9552800f1c0ca43400580a2013436f86d506a5000e024804515fe3c147338149000608d46f6800700121bf43819079000a3c0c79280571e120bac4ae86530a023c7202bc10706ed00260248f05000e052400486f920f23c0c11a8ded15fe13143a3874529e63c247928f1d05d6194c4ae4009808a399c57f81090285001e57f84c502921bfc38580451cce2bfc0848134800b0af426486730d59000e0228e67000637b408180568007000c1728197000e0ecc0228e6700923c1419c8f0902920024002805900ba016c1758f0320f20e841d386510cba3c3474f8f1d20d6419444180ad2361015e00182e5008a399c04990588007065c0a480451cce000c6f6810301260c3410a80c28007011473380491e0a0ce4784831b0006015c02d835b10e244640598aff098a13c40228e6704430424292853e832f01247828007051a0a540228e6706860ce4784831b0006016c78a91cf0442065c77f82351bda4a940e981c11d3e3bcc090809b041e06a211ac0451cce4e0410ac1490d9e1b1c6608cbf06bd065e0248f05008a399c19c8f090442065c10a42218292011473380491e0a0b9417482ed1e0637b483c8703247d08560228e6700923c1419c8f090636000c02b805900b6330465f835b10c22134952823b274637b20cbc149008a399c0e681d11bda3c8c287938080ab231c1214007842a0b940248f05032e229c78180451cce0ce4784831b00aa015c02c805d000d08560248f05032e229c78180451cce0ce4784895905d64d746f6419780923c140228e6706723c240a486cd15fe330465f86731e4a065ca0286fd0df241e491f8f031bda0bac4ae86531e3a066626194f2832f2bfc0248f050ce63c940228e6706723c2439e8998829301147338109008a399c0248f0515fe33040a48525032303bc0148027013a027c33a946d095905260228e6700923c1457f8cc1197e0cfc19c8343068a4fbc2948f091e361b8407693531e4a1cf43a58aff08da135c0218933136205240c8901d049a0a4c3e589730062276421a897d0327066c1c9941a83230114024804b09421a844e989d90e3214720a4c93308da4d4c021916709560a3c149851f0f96022492b84a712e627640c08435044a066c4be4143898a04d62928540823304242628525269212b205cc033008a4c02046caf900cb10ec57140158ac61daa008c00f002a3294008800108ea1d9404683190a0e492499d860301720192046c015001e329407a8ab4802b004404693f70a0e03d455a8014811b005407a9153011a03960008475093903363b286d90bb1023699d801500221d9418c85070c06023405cd26926d902363b28015000211d4032c8c90aed018e05c8000802b003c04680e5198a0474032800f198a004401d80f5000211d4324864f006a318c22380fb012233b492883e519d2496c031801500a60a0c26292f30446169cacd8a5714d9018e327864924a2000423a83e524b6331401a844700761b44325864d00a231c452f8885006248cc1108a7313d610840c68cf315420c0c28493f6802b00040078cfd08ce342402b8063007233ac5318255002a1fb444f885b26c2033414240e58022003c00084750c92192c32780e506c200d4028805318c603ec676925107ca496c53189cc81cb00040088319024202e206cc001063202e623a80b8811b004407a808d27764cec00084750eca0c6406c81210af10366007864b06c200d4039805100a627546318a6301f656c4676408d8022003c00084750c921b243278065006a318c07d8ced24a20f9492d808d26764fdc28387b6811b3314223864904462aba032c7650ece018609b812c806b00ec327864d12e1004601a80ff01b24bcc14180111a9632b407f8d4d0b06000423380f718da003c67680f50da21d943b3808b0d0605e46668249023a077c10b808d01ca354a008c0d925e60a0c01a80f7001e03d400084750c92192c1f2811900220ecc638872d194a318c67f8d0919d6298c67e83bd0b0633dc604833b25f64d7c1d289a91475004608c803501ee003c07a8011066e1cb4631401182320f9406c92f30506003c030806500c603d400081350e5a33fc6758a6319fa119c2c18499273a22bc008934e826b04641f280d925e60a0c01a80f7001e03d43b3864b194a3174a0b958d07b62bec594411981b200d407b800f0232566c1f2879325e60a0c52a8afb16550466acd8c7107ca1e4c979828314ae04d40a18a55029204641dd8d350b062e220a4c64b282e2eca0a1d59b18e231bc2e28217217504d60bc808a8233358c1dd8d3681b303d48a984d1006a03fc07b800f01ea000423a86490c96318c676804d02620f9419b8ceb14c603642d3803f24b6272a06ccd09194a192c678959b0f1e0eec3c28b38806b04640ef80351896)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1534325818d23ad20263fe8609125a1f6c3ee8bb90df6178c44a854b0f72286c20d92ad169606343aa47fd8ffa200e3df941c8ffb1ff440187d7249a201e34b95591715200e3fe85e30c1224b43bb854b0f8e1aec48388d3118249342c4c24f0d2e123c3c685a10b111ff63eb87fb8c1224b43f68bb48fe3109c5a447ef968e063450b47ed8e2e550a3aac0c308021d54aa447d989a6151a3c4c79d2a191e162ac84728f071a7c8fa4745812a06a2381c4510f9d1bd638b84930c4a416a261c43f09851bc63ad84028b8f07dc0b083b9027e4e3c83540af81fe0a942e380ae8a331dec24987190c3213742a588b90a311bbe42983791825001e0038bd88da7001c92a46c5800e348a359c00710e91a66003911c8d2b001c920468b800e555a344c00728291a1e00394248d0b001c8e945db800e176a32fc0070cbd121e00384868cf3001c9034677800e4ad233ac00720910e36003838c8cdb001c817466b800e5202331c007216d198600392b68cbb001c8974651800e4f4231ec0072795169e00385a68c67001c82745fb800e4b4a0cec007033917e600392808bd7001c8e445df800e245a2e2c0072485128e00384a28b63001c92b45ab800e45aa2abc0070aad167e00390268b37001c85743ef800e0fba2b4c0072041139e00384e68acb001c8594559800e43122a0c007203d147e003906e8063001c0184089800e022228ec7a70f4a06b224ec71f0939143e5f287d717c5130e14084c28a130bb485f44eb85da0ba46e044d78e4a520a266c76f2151130e85588b529b512ee3b28761283d0a66399872b0531129e00384d1220d04fe0b0813e87970f2c94644a18ed241f224ec7770b550196221806486f317a41bc44818f7e120224dc43110f512663ed94fa846b042411a4075870a01d201ec4eb0079125622893a688ff0e3c2ac447d8a9a5542001c047000511ee0bd817d0f2911be36a94c888db10743444467807246aa229c30127d1111e2238a8b0c2a2e02223c6170c2629ea222c38300290fde0f18e6487e315342da857487a707bc0f58e66879f461c8b98caa8797001c39488a70d2e4b5432f9078877b10b420583ac876b144426581090a890cde1c1919085cf1c7430984dd0a310b1e37e824f227a192c18e8e3b0a720cc483b92b881e31a646d640eda2ca03c407685450a7e027439493cc8567144c240949b0c0e2a9214ac007272108ee0f08140846b149407642158a9a26f2075c66b11de1462073c09b12e901ee19183211f9101e67428e7f063e3a3a03bc0070ec6443c86b402d805200b40d84075884a0ea202bc1090ac9011638582d901760c4a020caa914d610d4538403f8436510a01ec2df01ce029201dc007022a413c2d3878e80371be434f86608033001c02788fc802f1b1c36b8316800f001c4ce8215134e015c3ef8018800f005c10a80451a5a001c03d89a712be25ac1c0843100360f7488182e68037001c022895f1a5a25ac10a89a700f6005c01e803f0762106c6b9889311e24ffc1734019a1b6265a003c00712f1005e00389790082005c8ea898e802f00fc02080170cca263a00bc957002e263c4ce86f9058d005e02b841f1a5a001c01f8041131e198c37c8693066e265a003c215134e011401e803f208610944eb838500ea005c00d844b00f2257c49c8007130e4b247c580ef1306254400c80cf0769001e02b801b1a5a26743b6804512be00f401f9043084a255c16686f5127201e420d87990bde1ecc48e886505e22604003898f0c8a1f7ca388235132d006603a8077007a00fc821824700f2011421289d70076006400b82b280f3006c225803d007e410c212804500f1006e01e803f2086109402283bd0036114403cc7cf12be0a544ab401b877a01dc00c815100ea00f401f9043048e005c02280eb070a21cc03c801b052e109401d895f12ae24e44b5895106ae265c89e823b132602b41408dc31c0607a46f243bd808a00f401f9043084a275c03b8075002e430c07582472146257c49c89511306033c73883b5807a00ec6e281c71ca10ace7028eb319da0acc0ea91d1035617547c043779ca23b0c1938eca867f0b3420e82f10ff635ca163c2c7132d0a561ab899680f701ec4cb42658fc6482a02bc057134108ee02b823b130101ee86d829480af01d403d805721da1ee4383854680af015c213897880af106c14a804500ae19f4132895f12d635cc44988f1111a0b9e8df899284cb0a54811807900f634b419f4057808a10ac4eb829504ca265c1738d2d052a10ac02b842708360cde022895f12ae0d5c19b42e7852a011421589d704ca0b9a1b0c1c7036637c202bc045003601e43e58679052e0f1c02b42e785ce265a1aac7b7068b1b1c3e4433fa1b61aca19bc04512be264c4bc896b06570b4419542e7933a0b1e3f2898a856700f401d904c852b08544d3428f850242aa146c79d0d89099637d87250e9508564ad89a1042a45344c04215a04609944c7828d12ae1bc4022895f059a19144cb86fb0e3e1e6c01e804113161f6c4ce87b70bc608549a28987130a136c8538906851b408c132898f229a26043778645132e01144af871f0f3643b4917841b12f224e416886c5042a261a144c2d121010a167658e25038e3df2135c5d7036108fe3b7823e84d317dc87f424f8e4619da11dc6fd12f508d62988982808b) (ReplayFast.packedGroup 6 0x229c1d7495980a225624b2c2eb1589257e175885e92bb03ec07f8dbe92b71a8407749598ca200c412b83ae82d305a40ae8efa92af057c0b68e9a84ff012c13f495195860d5c578494f824605524a5c31f0646393a4a4c10f0a8d251648292eb09a215da2e3c11d0b8d25060fa8af8927f183c3028a428b27131c2c981770b8124e63b081730302166249bc60b16a124d63038613173124ce1ce8014925738340e08f309227244c7e882ab1f6d244e15682b11f650ae619c82b9052d12869c783de87270e4c250491180b607344884907837a07046e7405b9b02016a005c321001505260a1814903c2079c7334895940a278c0c78a10828722540a48142912b39a477482031e690ff699d8a131256244c483837f143227bc37d90ed059e106c1ca83fd112a1fdc8a6915b213a282c5079187142124ae50c8383122624cc86d892a9267244c1c187bf13fe076c50d492f8c1228da2f2ca0b0bca2842495ca0303b6296a48bc48300611d3e140862709261d3a483c90712270e145024907920e0e0c48b8912923b284c3f18a1c922f27fc21886a113f1244e4898435143d244e1c189fe920f0e0c4838913122e10ec2198a02922f27b421a89de92270e0c4838913085e45f2489c913086e10cc4fb491393ba10c44ef4907885e0e0c1c289e113fa10f422089f922fa282247ec54b2336210247dcb4d11f22c8247bc17f02260a5203bc76700ed1d3e067872121e21d3c43e86c32a391a6602686988997132c4e348ef82d205b40b78eb491af026c050834e919b504419b91f8918f0ce48b8414983c60522201c18d0806443448648c59d523cbc0e38df685373e7c76e81b31ea1097e12f829a91732ae409e8ad0916b04ec8a181e103d239b2457cd5914ed22b60dc81b31dcd21ee3df88a310f522ae2df879490f721ec56a48a99472186c51f48a3914618243078ace91472b5c3028ad2914306ec0da8eb8913f041c044489daa6e06c244dc88f13d25334538488f911e281c0c58b58911f06240c78a3e90e3215c4388aa9180e187460a486f90de391c6ee81bf1bf921be4378f5903aa3aba437c1bb03863b9a27ac86f09e9221e02882bd011121ce4398790910b0b3ca2b488383a6073475f487b8c362b4243bc6cd0d8e449a43ad34503320852439c59d109a1e3425491a090e321c4a518a9e90e3188ca5442399fb208e417482ef1c5508e611c8e18867f0d5c19f481d93ce188c3158a308d1b1a347058f8f03a63ae2346c81d03921a3242ace371db2071c7ca4041808210ec42a486585de217e3298ac490bb0bac71944eb89d639f41758dc690b703a4962482b883a20aa42ac8551665215e42b86170c22182c5fe485790ae2a943028a9c90af183c3048a9690ab10cc5af484da92e1e32425c84b16be2ccc2188b0c9097212c572843f1625212e21c843515bd136630984d8908f18e431a8f9c8413184409e8208908b18543088be4908720ec54a8aa90c1a2a7241dd2db0c2e184c3078a8c905b2f5c4164839831a02d2240c4810c12185c5474837a6e24dcc0d848339de607a4737482d92fe270460a482b859e1bdc146468f8ca612fc34748238682459437046f1a06642e40c685c90b961b0c3784821aa760ea240fc385084e4f0240ed54b1da9206e29190791a51204e1c3827a90171dfc1408493118a42aa403c3ed0f1d201622587cc8d0f13b434345738ed615cc23a800090074a6446a47fd8e364b723fdc12103551a3675c81cd1bad125e0e98e06850f1e74a1640138cd21a3447b8843100a125c00982868fe302148f042c985860b241d647ef8c1e18245fd47eba9d215d23aac5b517411c7e08782fb0d734d9c9d5467b806603fc87245c98bd2235a2e2c6bb0d7252d20facb1115ba10d45714195823a07d40ca44a596da0d5c57440d18c921daa05ac4150c1246ea006c3830751002e15287eb10320344005800d0169127e11292610445123626d85ed0b910b9e20a910b09260b9a20ac7d7091a49343ee87d7091a105444a87b70f761c2456387f10d7a2862110c4c5044112363f787230eaa19ec89e8697049e1c7c2e284150c122bdc7fa82930796127c844848c893f541c9c58b71175a06643fd448d8fde1c8c3aa867b227a1a5c12785c5082a24b4590877929ba2dfc29883cb094a127c5b8801b091a17945d690071f7e194c808471f8eaa1714304892d0fda1c7c3e38777100e2ed23fdc5e520791fbe2e287fa8eab171440144058702063420245c5a94a10563fe85c5082a1ed440587550e4620423aac80b0ffa105420d85e30c124ab449687ed168e1fbc3aa48118d2e38ec33d878f0f1a13440c1803a90171ff43ee880b101b4cec563480b8ffa1f7450c8415112a1af43f844158ffa182449690ed0fba178c44a87b90d9e1b8c384870716da2b1c50c80ad10161f1c38f8af30d7a2d2420a95391166542220ac187031610542268a848d7b063435e480b8fba17143bc8777163a2e1c404c3ed22b51d56496889507fe1d6c3aa45c590121ff4304892d0b8a202c406864b0fb62e245a58af52ab61c7c4958b1e901b1f6c3f68bb28b8b182449687db0fda2ecc3fe8809101624b43ed87dd17721bec3d0864b1712267c5a5854d2ab60b743b58b1f07260e443bc85c529ba2df2405c7db0fba2ee437d87a1235e182449687db0fda22545c48bb31436)) (q (ReplayFast.packedGroup 6 0x2de430f8b8e8eab16d48e194b70ea92c0e082825095ff1cdc35287dd12a12bd6089854495d31e9c9064ae58f4e102c34a876a946336fc0ea8e4c926b24d45724195832a2ba451a860914612ba6303861314852b96a7b8b80832b293c519861f147d0246048819495c30c8470f4adf9c4a0c9c70d4adb9422179c50e4abd8fde3062273c6df04c6139a43dc87b11462b6a0ebcf951f5a075c75f499f933e3d7c1568f788c372f545e3861b17892a9e9ed8242927f2b441b38acf21a524be0e581b319c10d9e55e83670372073c6fe43679e6a070c708436586ce0d9404448a99152293c49f8a3c915322a449f892e94ef29dc5538f3503a23d62553c1b7038a3eb253bcf951e9e06e48004a5195be294453b8ebd036e3ab253bca77038a3a82528cadf154e07245284adf95be3adc53b8ed695bf2a9c7c981b31e992b5e0b5815f1e1522b656b88ad1e6a06fc75f48ad915a072c7574ad79eb23b9c0d98fac95a34c1c6824acf9a0e36dc0dc8ce4957b391c7ac81b51f592ae617482ed1c01246648c81b703a2338248ccd7b0372334a059c0b312322ae46f781d51d412ae60e181bf1b9d2ab650f8a9f8fba284a546ca9f151a079c0f68ef0953f3ccc77e81f91f592a766f78de303f23842515c10923510c26851830890a304840d84309861221444a649d18a221b7c1318564937b107c1954851937a1cdc2de8850937b0c242b683090f9201ec2b78a9c9327180c4c1c54f0bc10c2685183090e6e26f228cc42d060e0eb2184c309153e14624aec4d1138d196e411905c8a330c2439b8351120d09b64e8826c88df11bc4c140f792ba03da237c9931cbe3c221daca2b036a06cc6e943098f921b5c36391bf21460c243e6917f0f46168439b85bf0b7a2ae43588aad157a196c1c48385076a06c40d693710422045418a914d0a310ed632d87690daa1b5c1da856b08e655ac34c8ace876b1b5436b86c70a2211bc1da8483159f01b45368650957b1e8c3e48ab9155a16f485191bf0e6e0e541cd878f206a196c3564aad8da2008c5564ab9a14601ea4d3c9a728912086410878e956b10742108aca955f19441d745198a3225c45394aad8ed6157c54e4aab872200c23a7c43d0e9d2a9e0eb8a77037e3cb2552c3612099246648c80b30372073c6e6495d82022572550c70b06292a7e8a687de953b1b1ca764a9b969a1f8c5a2489f9402227c7c9462d8dde18b254cc07300de170254bc3a30f1d295e3d187c90da224ca51dc3032865241e2688546916b1dac1ca878e8167241c05943f7947622d41fb91428d3b1a74044407b8e6e14f203cc07b00f2295c7ee4a8fa8f210b2546cf5903c23c8a53bc1cb03a206e47534a6794ee2a340e88a66951b38140ec8f8094ef3f5c7bd81cf1c4529ce53b8a731ba207347644a779ef638140e98eb2801705840054a73838e07247114a6d89ca0292501c3852a0128065008a031c6a06d47a64a37838a07646f74a01836e0744500425f914e097c1d649d993b229b40e781cb1ba126a64d48a731d610d8651b8361036a3742539c1c71bfd25ae0bb896a93b7276c72b4a6d9c52071c7664a6b8d921b64288481390260eaa28cca171422283428c8a0e922f159448b87849027204c1d84a67839a38a2429c409085918b6429862d147d297e36d957a94b727bc1ab89f894af0c9c7e146ef86f21bbc2fb85ef178d29460de8f32949b047ca6a4a4787560ec43b3830a80170eec0054a45870e0eb251dc8b51de128e60bb894e8533095c14c49a7934e07b40f08f4492230c1476d490792323ab40da8dda80b7244402d8907291a3a8251bc3611d4528ae6f981c71d49288653782331689281e0438a66935306cc0da8dde923726a461d891b186a06cc61c4a03839e06e46fa4a01839a37ea44fce0f03823cca15fc2bf113d27f677e8f9f03ee3cca4fdcd0119e60714662407b80f601e24eccf8113b23aca4fbc3a706250c5e36486db062d27ce2a794090d6253ba4f6c25b081252ea4f5c6c90db60c524f4c9e913d638e40e88e4893d707340e7900293d3384c7cb81d91f5d05560a9948f02a9278636691ea93bf1b1ca5749dd93c227744ef8dcf03b23af24f0c9e1039a07240e88dda93c3512c0e581cf1ba9277e0eb94411c1d277670494411d6d131e7608e1303763cda184c4c709610be617c830893b7071c0e58dca93b307547024977887625da4ebc44b24710c2e18593ae93ab1b34a3747858f0a00c24e9c65b27b927367be8f83040a3bd24e5d25b04c22b124e0c001061e31046a28d5710ca34324dec4d110a11b2e492895b0d964c924adc1030126256c93849b183e2396a4d3ceeb03ce3c224d0c1e103d607b47a9499f85560ac47b0406b813608d201bc0370ca612fc035499d8a9635da4ccc6510259265e3c887de80b323bc02c489f809a227a12ac2552b0925ce94b94a681ef25cc73880f71c0909be13783ac932707a40f68e86931f1e3c3ef498b84f60eb24c3c04d020602224c2ca6f086a2a2a162c2bf058a0eb24c1ce711dea080c7c1497381fa03e46e247df92e61a4e3ef952c899f133c23481990d2612b24b8c73712e112962528abc9303135416493ed01a21ab24bfc06d0ca125f654087e3151125ee39b8979904e54c24b9cba30fca2efa4b8d16f0fc625420b4c16502d10d6e902835a92d700940aa496984be) (ReplayFast.packedGroup 6 0x21ea605ce911fd23f7c78d8fcb001703ec005432786460c9c7e24c098da20a0c2964c07968a2e9421c8af081bb424c06e4ab5a38225e24e4c82d20011bd62a586f49187230c7e949c59e923b540dd8e30935f0c245cf496f938a26d44b789c9135e130c4b141f99e5a07e477b492992522ad47d04bff96663cbc1028ee8978b1f7c5e249d393a614f2154c95702d23aea009c2a900252ff694a941e97f748941c585eb8bd6106202fc9eb00be0c3a2b9c7670eca15ca4e9c9d320d215824b2c08500fa1512461c8c31f72259471845098562142255ec64115792fa6a0e91c317d129b616f8a6c92532ad44944bf380ca07d45454499a38612625bacb7503ca488a5bacf5303de39ba55acab513423bcc0f98eee96c71b9c8ff47d9822a1d243ec4b3383f207fc77c4abd8c6a3cd21e6c125079a056255ac1e503c23c6a38ec71d171a18345c04ab1877204fa0f4ce911e3607a47d04851812a2142554d0011f2a073c71b4a759076301c554862717e51bce37686f2816306340584a719c12070c796404180822d7c538844116250c2e185885d821e29d49fb40f981f23dfc73b8f891df6002c7b842e985d23eec42e8fd494eb471c1af49299e6a07dc77f490b8ec60f5246fc5350a6e41ea0ebc1d703923b9a31dc63b11bd239e08792a091bf2c745b18ab08c772c7421a844114e90ba61748e2705de3ec2174c2ed05d2385207cc63b020203e4741463b9efe03ec73b44778c7611da0d2c0e503491a3e7f881cf1f1d06660cc9520816b152c05a46898c1e56222f2c5e50be617a45b445f797fe2ff22b4d58f0fb1108e1758f6287230e0c1f694b9242d06963dd81a485972e8c50984231585069616585f70ad206940d3940900620e4434445f78b8a0b2c5c28ba50bee1a3c800862524ee2de22fbc5c517460b2c50985f70d622daa347cba329662d122e2c5c50d1d234e1fa8b32883f107c55a8abb08462d3220fca0513de107c50e48c187ea0fcc42b48a98d161e32451c6a707e61e5242bc53b0a7202223f7c08524fd1a3e3f786350c723ea2157c2af0d1d1c76309860f16e90b5616a80308c771c7c4f043c5878a1e4a2e2c6310c7516263d290b4859725e438e82cb0b8a50744b38b85171e2e945d18b6b2226152c3bb88d30fee230449692190b122c645ce87ed085e10fca098af08e3b239c5fe82cb11ce171438e87efa02a19047d6471d8fde20b442b87a71152108c451943d05ae1bfc0cd933704e219e2165c8e70b8a457c298882d202a3eb46d990010c822de45c28b8f174a2e8c42084dd0e3a1ddc2a587af0f5a235446990b111be242c21782cb23d9239e5fc8bff0f621fbc31dc63b0c7e3eaa2e2c929169a171449488e717f62ff23f7c7ef157a30325fdcb97171653fca0e94e324322fea473c5c51252239a55ec60515792ffe31d863f1f21239e4738b9697f744b40588b209253171449487d7169d24a64948bfb17fb3ff43208f9297f710843eb8a1e9253179c3e3c7d717311716a0e85c5170a2e3c5a28ba517f2486419e91fb14251716a0e921917f225ec8af8b85171e2d145d28ba312ce2e7c58c833d0a961ddc3d6841f0702171456187c70f0624a4910911e97f32f7450942019cf6080477f4bf7821253f25fac6ff218100de000803708ce345a5f6cf531dbe06ec71f4be9a94a12620edcb1903b62d125f3c10909f22f96a9480ee97c7340c0da8c509333266448b426f870e09ba5f0cbd50ada0d9a5efcb49031a2e4a5eecb8f0bde2e8a5edc0bb122d276e4ed8e7897b354bc5a18b1725122e52553d56702022a9a5ebcedd1ea206ec71e4bd597aa3afc70881bb1e692b86570831f0646370a570cae11b91252e4a58ec7064239525eacbd51d5e06d46ee4bd5838e06cc6fe4bb9804e51a4077449989322ee2076c10901d927564ea831305b21e124fec72929821d2a0f5c9fd17aa07ac0f08f5097ab3bc40f28f1897a71c9c2964bcb800212fc25b8da8978b09945dd4bb380a2192c4a98995127608cc5314ba7931a2ce25c4c7d715152d8674a81e31eb12d661b5836d01112d462168b3986de0dc40444aa3886a2c72549ca930c1618545f44a939546181c5494b378fae2dfa59ac2290812088a599c3f30111136637b84d89657009ca63428d85a20a32397c72f28b10cf69968ba486670ccc19e86e0952b50fc5958f2303d23a524d8c1fd1ce925063f28a86906707d4a9f8940871b0424483414989de0e320a1c149028620cc0f689b0947f28fc5404a4f949e341c66381fd18c9293e5278ce503e23182527c1e303ce320251fc7dd151508ee08e823a94672ccc6838cc703fe33e24f2c9e5146a185c51947558b6a1f7c39b914d0eaa14f2240c481149e188c51f44818c16185c52142b38566526c2408a9482cb3984a22405982ca01620a4c18702910e4e1c58392908b185c422426b814609aa408c6fb10210f2e02883ca8477057c11d415d85464a4a099c15d0265297e3688a5e92af05944ab4299856e0a6201dc4d1007503ae38c80ea96672ccc0f381f319ad2cce6c781e519c924be64e892f1a052cb67808de8965707b40f88e64965306e40da8c4e964f079c0f88e6c92ef25dc5914937a936120449b408da44a545a032c08d00ca10dc5a74755a1461d5258fc229284e048c0184b1188120fb422e4b0da6ba0bf49ac461f974a))) (q (q (ReplayFast.packedGroup 6 0xc1a886250d4e1bcc37a86fb0f42281c30094fd0e4e1d2cab489ec8deb406c35894fc8de7189435386fb0f6e1b8c31286a70df6000c3d08351140e2e849ec855f0c0213442e08177030653f4393874b2ad252eca58936507b2076a371c6252a8e1a9e001941c8d0b20b44564657905a2f82312c0030c372e84a5b8b9e85132de45c78b85168a2bc426e854b0511102e5c78ba3168a21ec58c423f971e2e145d18b6b047e2e6a073cb8f01ce2e12157cba3099a2e6a086c5370e4e1bfc08682af246a532a1b8ca4b19e50dbe3bb877518010d6e158835a80eb25445cf4009974610845a2400380060c24a6840039426000c03a800927b20dbc87694a5229a28ec2b6837100060dbca52855f0b7e01d4004840b03ba44cc01d456f9a0a327c0e38c548a7f102422e440b8df643b43d08ae928b21d0445a437192ce2f521b7c5bd00060024011d14d138d000e001897900ea00249ec85bf0b7a008c2e682af12ce0d9a157c10d167214c4a19410d8a624c5a011c5bd0b7e000c4bc807500124f644168ba717c2427c8a4896a800725e418e873700ea00243c093d90b7e16f430d810d0b9a14c43168967229636d47d68e470ade158c01981cd01fa404c94a853f14720dbc1d183a700062b5c0118fc1055e405a1b7c36f06e2102c59c410d821a14c4950461b8b7a16fc4bc807500124f644168ba705964fa429f802310a6201ca138a3916b2540a29fcaa90ada038223bc8c51142382c0d98dd686771174a4e40c1885a0e1c13883ac80eb00249ec91c100ea11dc50940758b7e260c27786d929ce153c3d280c100ea041c19d80ee88ef068c0048c170b7a16fc55a93d90a7e49dc23b453f8346061c00486b10b7a16fc55a85e30ad6270c4c68ba3168a2e6c5ac86f30ede2bc4603917a88ef26345d18477168a2d442108aa88a3f1d9460945039d6a381c0dd8f2a88ef2e145d2862516f1038660c88548013284c07087a100124f6428f83ff01c2453400494df27b216842b68bd52702088c09d8b85174a2e3c5b587770a96303424643ff94ee140c45640e1942625e418e93d90012038428f84770a621bf471d83ff0e961b4429f88ad126629da29fc56d0a0e2f521ffc5a10cfa0ffa23bc60308ee29da28fd3d9001203844b3450395a224ca23bc6030c5a22b46da8acf126503862df87a529ce260c358854f0db22fdc03ac227044649b48c14009942616f42df93d90b42002403a90ed294a47048a686fb0abe38ec070867d0d4e0ffc29b868b081720dc204942687ff2e145d28b8f173a1bd45bc40e18df643b43d0874b0da21c9c3948bf701c24a5451c819d88ba08a2070d22514722cd203ac00927b201d4165840b033a0ffc0708531105a2f7480043ff859615b42e6882d063221520cec40b00ea0b2c004831d0b7a4f640d086b10a9e0674a0c83ff24ee502429f897f0ed50ffe2b6856b13860ffc3c586a710250ffe2b589c30ada21542f1819d0a9e1ac40d1831d030e16f42df878f12620dfc23b8bf717e24a5451c8229085e0ffc48a84cd223d11deab287270a6e1d2c28f887729c20fbc425845d0d19102e03a800927b2214c21694270346067c34a802329ae201c51c8b35021209342988be4849b2e145c7896701cf2dac1268ac280471e2c011407580121cdc9ec81df05ca1bfc03a80e70816140c3c5956508ee0c52281cbf912ce25bc7d6816b1fd911de04a86ff1c760c742de85bf29ae559496a94cb11ce14ec29893d706221b4423b8275252a1a1223bd2d50b7a16fc9b4878f214a2244342440b8dfe16fc49186e32aca0c6418a40e780ea002437f831d033a039c8c086d508ed039e0ce854f0d62068c004831d030e178c2b585d7138650143b5838317462e6c19e8af1168a1bcc32b407580121bfc71d840b00ea15bc09083a7084a547c01681b12a4e007c04a89d480eb002430d840b063a16f42df93d900c601d4298882d22960bf4183858f017a0d7c39486e30a624c4c04a85030af21e3c2a88b110a3e098c58f4075863a039c3c58aa7060e163c03a851881cf535cab288e717ea039a30dc40b0b7e248c18c861b0dc72634345461b8dfe16f42df95650626109413a883688170c749ec854f033a29942a7831d03464a5451c87830b7a27cc2eb940508ba08a42a7831d0b7e22d4353869881c318b4a0c90010c3638d2011c5bd0b7e214c21694270f4e068c0cf840b0d2a2b9401189330abe15644e1881b04de28e40448b3501c24d74073c82d229500269ec89792382453400487bb244e1ee42f1856d28321b8c4b3885511062e145c78b6b0a964182004c97927b20024213914d23821e842de89810ada04842b1839d0f6e06c49f686c701ce14f24c0d419154e106c2f1855f16ae201c1c189808013106c4bc91c1245e1c243db85e300122d5e5c28ba5171e2d1419e91fa801325e48e0914d083648bc01687090f6e178c29e8009180e2d4e5c28ba5171e47ec5a2419d83ba44cc0ce4aa792ce452a4b5d35d257e25ac111496f9fc63fb45538fac924714ec30143ff9246411c1ff8b5716be536c5a9468581121a145e9896e9833220c70881c91bb9305e0868098982b20b41b34c0da332437a060d4270a9e304c3d28c0d0449026635892a1018202644c145eb8ed217aa609c767033a51ea606d18313060524498487b8702480a30dc61b015a) (ReplayFast.packedGroup 6 0xbac71e40f1852e03c414f4877836a390a431c54d0af1072e0e781cb1b791ae671281cf1ef9127608786b880ab040402a4497893a50d424b485f9d323b14729800b1d91125e24b8f8490b720cc4e24855a00a3ef47fb823910bd213e70e8ec5038e3db2420c7a7292120f672081c71dc105a64ab816885473d747b582a31ebd0c3617e830d0dc116c62ce80530b6106fe769883d038606fc6e9483d9be607547524811913e280451b8a7090073cbc0df8eb88fe71c2438394188deb042437a42a99dfe3e0c7c68f75001639ea0b4c1690552058c74b47c38f8637640da8eaa8f87071c0d98df88e331c64794405980b223bc3e1475d9f221d747a5476d8eda3bda37ac5250de91f0e7c4816702d63aea3d9c5bb0b720222397c64b0e5d187e49a861e84571174115469d9f1e3d240d98ed48d371a6c34e4783a62653aa3bad32319e5125e24b8eb48edb3a640e38de68ebb06d471944239c12108c7bd4719837a3aca0ebc1d720011c3e2b685988deb13142a246f3a68a423410a46f1810220f2264c59d22b213243c945838266491499445759ffe160c78a44fd8aea13f42bb46ed89fe15da334c66918551b9e3f793e481a701b406946c183763b8a355d44d21151a9e3f893e48d271c8c40846858bd21bc2335c5e91081198626e88031081195e5c08493176d10fe21f8bc28cab107416780ad0dee414a312d14d16dd177e5778b92851b1c5414645cf8bea17a45cb458787de45248ae80888aff45345b945438afe161c78944c39c5e130c0e781b91be5130e79581c31c0d12767168ecf1f0912563ea8af289131dec3bf8b3a887f2bdc21f8b208857068c2ef866085e30b3c1788863119e411c82a440b8dd6102c2f684db015a4262214c4db10561074073440386ae2bb2073c74d01cd0f06427863286a308a44a78226855f19d42a04289914e5362134c8d30f21099e0ba9182849b0e048f38879078108fe21a8b1681cf1d5c3a887590856173a058cffb1ff2160478840099426000e05880e708a21f3c058800301ce125422890d5214648bc3e587d10d8e1edc2f18b8f0f3a2e7c5bc8b9d15e22b0c00484dd0dd60b34a3388d481cf039c85180b081cf2e14058823f049a1a84073424da382000a11fd4930161039e11f8b45171e2de458c8af1031a152c26e949f11f1000e00190db016100265c2884116f1000e00180b12552125422880091806309c6088bef0bde186426e884111aa22ec3e58c210e321aaa004cba3000602c4954849508a2472c00490d50dce1e640738bf915e22e3c5c28b9d16f22b0c32382cd0b09002621480b08007000c35080b08007000c05880090f9a10bc851823f0511000e5d18b4501621ac45b1854f04ce000c21086a1049a2e84349876d16122cbc5e882d1070210c4134424da37e1a84210854f04ce1ac43d187910f921f3436386d70daa1b44126842f0ed6260c9b78893072a534443593370911093636a86d1130624c40c3837f28c62bc211fc3511709039e38a870f160d02c65098ba501ce45340588543049902c620180b101ce1bec91640e78a86100c0588003283a259c24e823f070a4864122941b098614c4073423f893a150ca0e84030006061c11f82cb170a2e3c5fc890d0fee122c48f82ae847f0b2c8b0823e893b150c20180b1283a000c8e59219048a113424e853109851276001862d0c0612722c2c4dd214e21022a1c0b10346537c05881a30806000ca7383852942507490c824509872bc45c28b791632130c5ce449da39650f4212842f089a061c10881a5136a26fc24e896289132bc45618b1912062e72201c979016248bc2018967229a039a1edd43107b5100e4bc80b10346537a1b7c449071619ac8a28bfa800b13bc2768005006102c65a28ba506de02c437d91af06de4534058836f0df61edc244836f0bc64cec5c28b8f15862dac5a9818d0a960b3c26d86f70f86100c3ac828689130dbcaa380b18162186a215c79f0d81102e2a5943881632e941b7840b067a47045c28b1901622e3a205c00324310dbe0048b45283a2e8c4bc8003174a4864312824506de0cf44c68b851632102c215911f0df21a7c4e194f10f2a1224469442b8ede1bb41c08245173a191c3cf854f0f1a19f4215854311da249c3ae89090b0a1fb2312c245173a2c64578849b07ba1e422a1c8e3122a1bb43b784cd0caa178c23a91b88817259c205450381d2216c4fe442b8ede23843f986550a861eca214c4510f950ed61da85028007000c86d89af00050d465c7861916f1000e50986250de61bd4215862500064f643ba87a70d4e1bec21483510cae13442e0817702fa246c112840726b2088a1a8c6fb06a22a64342477588361bd4215862500064f643ba84d10b8205dc0be80b30bc608942178b528eeb507437d87a106a22a643ba8685818e41648e38601004e00944a680630cf21a123bad33b28391bd6215800329be5072215c62508561bce87686a68dc70b74a69442b8d4e10ac001840d15321a5431286fb27b21edc37d87a106a2180426885c102ee53f439386e10a422cd2215c6250d4e1bec3db842b085e1b8c20d85e316a510ae35386250df610ac3db45938242451a215c6e3005a547c35380030de618949ec86010dea1c9c21580e9163e52c42c9954088570d44503842b06e51bd61a894fc8de7189435386fb0f6e)) (q (ReplayFast.packedGroup 6 0x251c4a18011282e02dc1248ca0802700dc3c585b509a202bc325864d2a4e2f2c04783a10306001c69280350f02000423a86d10db6192436480e506261d2c4e5805f01b245341c6853d0a8e167c1a68513022e54146478ca11932323439e91750025036601a80d9123a25e421684512411017e01a805e815f1b443b289450a0e196451d94ca80bf2924021c8e3155900de3c8875f0ae6022c01b83ed0d060e8c1d2803506321e34325864f25821b4436d86c907ca1ee41a680432402192c4fc8a17050227fa021c317059640e44f84037811605ec96f8007074a1e341f2803500be0e8c01b86c90f720c5c36d8767008500de00080391aea334401b8c451a22351469584bd05d601240574155862e00043248a00821b00043248c451a22257c6bf40e5801e33b407f8c3a81b31b6c3649139151d025600084750d92193c160903e80bf1e340bd875f052a15ca021c417083d00de679816d1ae900d601a93d901c900d6325864d01ca036401a80370eea16d4a93800108ea1b64364856d0a221a0c26886d100860f944e3852d2929010e325864d01ca036401a80370b6a549c3b287670ebe1924327805f104215b453386c90f7a05f426886d10c9242441d2800702aa27a43a582830e7a2ea201bc03501b203942b6810d14a611f407280d90c961934a93810f006a15b408692a109e22a440088a5300a2010c36487bd0002025422983e502b605540e18003046e00da0e1cbb31319055600084750c92192c6808cf314c6496c3d88c2e812b036401a80e50ada0434529805100e2025454886c90f7a043c36886db0c9640648b183a51862268c4b6898d132a25842fa82811a71043651289fa806b039406c817d09a2000423a86d10db21d94364864b0c9a16d4a93856d006a14440e181370d06043491581550bb230249088003105a52941bc8db48507000423a95770ca6073c61e410d81b2039401a83a312de192c32685b52a4e4bd400880010ada0a0c25b83a708ea1b6436485110f02192454b83e50ad21cdc086899f12260d740e78c42850733f462581cf1b41043600080390ffe22241f48d4307c242fa01ac0d9021e00d483a92a1084a1ac4428403581b203942da856d0c961934a9386d10ebe43cc1ff87c90da21b64416852d026e00d206cc10d07b603641b841a787ca1e3a086c063021a15bc48d864b0c9a03942da95270da21b643b3864f0f9207740d3882d10e214b4825804d043208741ea869503ea32520d3c6d10f92077407285b50db2069c001851f0c1e184c0268c091359069e36887c903ba192c32680e50b6a549c26886d90ece48ac41d852d009a28ac08481a711a61e3c1d683e505921b4c338926e821b03942688659120a1c6499d85bf021903963c88d550f22022c4f6868301ca1e0400084750da21d94324864b0c9e05ec1d283a307da0fcc4bf831725824c541518d250506013c01f91f9149a147c34a87d114be165c9e381dd098a237c4e281f5138e230c67b81cd188d0a0e00084bd0eca166400885ad05062bea151c64b0c9e022c1f692c101ca0e8c4bf83f3074a1e0432484d307ca1ab415182a5009e293446f93c6854b1d942cc89d500060a94abf42a38da2192c327808b13da0fb496086830db60f941a687c9074a03941d1831712fe1e0436c876523f2118c2cc89d5210e30241518bf3265627f2500cce919e630ec4328d0893fb1b443b286c92a661f243dc859703ba0b2c001883b1af927b607289ed0ee9275600084bd0eca192c3268599002227549ca8afb0b5927b604589db87461e42072c08b0da21b643af80e50d06294c03980530a5a1c642b940e58ece1d94a3d83c901c925fe4bf8cfe8b5b000401c85ad02da276a14ac507021e4c5c14a463d9a0a338c0da8c54834f1b64327864d034e18f24edc163194927560248047195125fe62681cd1ae90dc61b88a4b198a06f464442a585560a946854775a6461dd461d81c11989070e4bf8c3b1a02070c66242f1883a0bc22a3c07300da151a4e2c5330a5e20da4dfc1230e8926be3dc941c838b24646818cc7038a33d20e9ce4d03a636fa4d4cac50d022b6223cc6d10d9211e43a5498180e601c4a9e490d8db61b2418983a7121925fe5948cdf039e30e24b7c96f19e20584652496f82be05ac657496b8c8255fc68c82eb1899259e394919c92c74a3452282968313062c0c48b42826749140994957887a10dc58949518dfa13e437049418706460a35cc6b91fb909760da8e2081e31b3c12e80f08d83390c3608f568b9f173c5fc49358e4a0d7a495ca81124f25045424923950e24563ed8a8a87b74c4461d8cf303a632221eac3db07a900de23380371b5124369748a408397276c0e58a309213009c00f802505b219e2481c18d14fd23be37f8725021e50da0dcc1b91eae21de43b8fa88e33141c97041b383661c640db81c91d4506ce7bd8ec903663cf2471c75506111d763ae892b039a06dc6fc48e199fe33740da8c4c837306e46fc81cf1e6106e60dc81c31c19133e6a38c751aba34c40058cb2842b4d142678214919f3b7c0e38fa0918b2bdc57c87d715e122ee2a68596916b113430dc2dd2229126624c861a914f0d2441948a18a624c4a3e1c7df178a2e7a0cbc7c3032d131e4d484c6913f3c5c7468fe51f8e002c7ed4883838e391243dc6130c122c9243ccfbf1fba) (q (ReplayFast.packedGroup 6 0x2564a0340cd819a038206cc0c7286601fc06c411780020f12086c3d129b21182078c403157d03960fc81e703da3bb201dc92900762ffc4d08eee81c70004182833281bb0af412f40cd83e6081c06640d9a70203140638349004e0372066c1d31ce5032e0f98bfe816f02dc06581ff03e6081c73440cb816e2dd479a81fb1cf502de05b80cb13623cba065c1e703e239aa05bcb751f4102be4f1843b140902560a485e0811f18ac3148a2e8117233c71f406388822b72028c33101e101263a483c08077079c59940398b72213201bc777091100d6306880a80231dec2c6400f8c3223f2003c5e91071000600093d900a1000601d8007001e00043188d04800f000431f800e8003004401a800108ea001c5358a5321e6003c0658bf8802300d40314007806a003c0038063000211d436c87650c92004401b8c3b09e6023c04585e903b233cc1d385d925f62f2201bc035001e001c03180110c7e00d400086d90eca192404780b709e617b40e88c45074e0a0c2ec8c0e800f003c01a8063000e342401a85fb0002004462c84f30c7e288a008c03514a64fdc879933b0c59001e0038051006a018c4a6800f015e4bc406590370c59003e0288035000e000401c84751a02003c031817d002236e425f803709e229ac268894d021e294c2be808919be0a840248cbb008e057c8c7823a809315f401a8001102e1acc6da8da1012614ac28b8c7c806f00d4028806302fa00446dc8d0109a2025402480cd006d01262688035000e1b4436489c7292a428c5f44037806a313c000805100c605f40088db9097e340400780391a9e00dc1d28d6502d6036403f82b7120e34e439b80490a120e9c6bc40d9806a018c32486c90c9e193413d8137074e17e2066c00f006a000423a810f11ce4b849c093f70112337c2898c7d05ca0a8413a81e324ba55dc1368d1a806f00d400084752aee00da04ac03500a2018c0be80111b72023c00381471742134468086490c9602dc04a8c4f039a02b46bc89a91672243204ac03500a2018c0be80111b7202dc680800108ea192447393f7144a0c1cabb8b9a811f001c5d086490c962f343408bce802300d4680800f000e000401c86490c9628b435480af09aa023c6a7873726d6221c15082c31aca34e40b58049019a42fc8c9809511b60c6c4508010819b00d400084b71b4204c440b8a9518fa002c65d4095806a34e40248d4f000200e485f919305ca236c91f8010811f001c84b408b91ba001c51440518ebe15cc01ac05101a600d2028c0350077001c4c0805300a2013c3b286490c96554454c8afb137626d44db89b90d024ccc5314035806a001c36886c90f9226ba01ac03501162294003803501160e8cac0803b011e29545d086d10f920774003800108ea192406c80e3175500ee1f280358116232401a86d10d9200ea047c56d011500d604786c90f72023c00386d10c96192435485ff199e022c2b68479012a436c0ee933b0c9e54ec36d8767006a109c0668683035a55341a681f517b2117497286091b1903360ee86430c7a23843e0861f0c6a14c45b58ac3171e20ac5a24095a6761962045c0cd012a1d9c04580430755038e31c925a819b0254ac08767019a0eb206cc6d10f92077400380010c9236ec68f86531755033604a8043011502de0038a26815f001c68740958d921b4404a803b8e9600ea04ac0072ad21d9c164408f800e1b443e4941c80771f2401d4043822a13442d3403b800e126201ac9ef142625ac13040138fa6286a003c00727b2004c4d98053009e00d457d893c8027001c9ec800700261e3201bc6db0c921b2418988db1589004e47b87908023353c69c832118f9001e00881a7000d00460038037006a060c01d4007802200dc01a87670026010c00383ab075205f43c7800108ea29ac08784d1058624ec04440078026000423a804314d6043c01b84d10da21b6c32486c90c96060c3c580070e960fcc469899b1322265434c91630cfe4c244b040438022010c36d86c90026141c18a86490c9e1e3ca9d91228087004436d86c90026141c18a80370ece1e2c04a856d075d004e00880370da21b6c32486c90f72004c021874b0f1e0e94188808f09a225240aa89c1021a23a400086491b72346c4328c4e811f004c2b680368087004c00886c90f7200dc324864f0f1615b42da80430c5a43cc891953b26424c5c4f54043806e34040218d4e8027004c01b86c90da21d2c00084750db214f41c693451811004e00880370ece1e2c1d54011802202bc1f28a96802300dc01a86d10d9200443a58012802300dc01a878b015e0044071801312761b12008c0110d921edc047862d00220332057c01100c5023e0088d4f0c96193401b85b52a4e368468084d1000211d436886490d92010c3a58db90f1e1cf40c18007074234e4abb866880870004325864d2a4e368425b804b001e00d43c080390f1635940b5911105620ecc8738ae703be34e48f283bb1975004601b856d0da21f240ee80110f1e00d4324864f008654ec509933b2ac1010e00888ea8027010c50c4011806e00d40c18011002600ee49d803a8027192c32685b52a4e134418c878b07421b4436d86c90e960c4c36886d900264534908405f955a2862009c6d112f2214c3e84011806e1e2c325864d0b6a549c5e584d10742060c0038d25006a1924009803b009e) (ReplayFast.packedGroup 6 0xfac13a800c89471d9425144b7821212da3b3c7672ac9098636b86cf021209823b5d229080649ea1f8c7d715010a862a082a0825315348ad814707e1007e00f81288a8f007c2a34587803e161a16ac01f05a9155e00f85568cc7007c3314095803e02520d3c01f034d010e00f804284d3007c1344767803e23da34dc01f0d351d9600f87b2855f007c157442b803e10aa024c01f009117ae00f85ea8ebf007c460475b803e26623a9c01f17b51c7e00f88a88e33007c46941a5803e069237ac01f10ad1ba600f8b588dc3007c59c4365803e0d92273c01f09cd1b6600f8aae8da7007c4e84695803e1e12345c01f122d197e00f865e80ef007c03b44a7803e129a343c01f0d1519de00f86868bb7007c2ed4487803e121a1e8c01f07a119d600f86768cdb007c33a4651803e19b2319c01f0ca117e600f935a8b57007c319459b803e17e2251c01f0945159600f85aa8ab3007c2cd43ef803e0fba2a0c01f0ac9034e00f85588113007c2a04073803e41ea018c01f006101c600f808880db173c56d40538492180a00fc01f00da01cc2a280530da6007c4cd404f802a0eaa00fc01f0f521b64027406f9f56220c772404fa1b626aa026c1ed1ce900860018a80803f268c01092ad003e01340d48694809b551c036806f00e24ab40398837009a013c06982228db71c940fc469580da01bc123804d009e1a5236cc9a30fae2632369c9ab0fba26320b6c3ed02d91b4630390ee8d931df43fe40d18aaa1e94068412982522aac0d446c5937a2e72359c89d04491a0626f86808a8f19440ba4053809a014caaa85468d031c2c0fc418f8c0a1aca061c18f0a960e0421986810f5a030a23aca13143e11be3ed8a1a87b716d41ed42539e2a07847ca41e38286100c0f140c59e6a3d3c0e481cd1d5e37f420180c480eb4cec03a40c58546050a03ad1c100ea226c0d6824b08de4534062854d08e9031679a8a81018a37bc129861d178e02b456a446f80ea47048a68b8f158628845b581d30e1a1f2203ac24b0f42109ca42915121da48bc1ba8075140629cc201824b15020dd403a89a7145611ba361c5b50611074e2f681d28d77048c8ec42b5903a279c52186211469064608482210dea149437e819080af024c27d86f506be015a13fc2b504fd0d1e12d945e86830894111931306820d1c13640018dfe00022c3c5350b0d0ace49b82b28b93557c5cc4007831a001c20a87530eb61fdc2e486c30d76530a202c4350ef210543fb85c90d861aec44b84048d6706342f492ee88c7118c26b834c8d071df434146a997aa476c07046958286254a348c985088210cc5a746838e360a0443446818efe267233fc2a5131119e68a784be826704cc48746719c2237f40f28e3e822f1e4c08b91a28cdf0a940ac43e58a9a0f9213bc277003519a682892271589193e0ac81250c9d196e108943c8ca740a48f4889287c705849da83e28a0305e490e43d987b2229a27bd1af083d12568a693f685b32bdc24a8b0f0faa2be216ac2d905a9078e0f18ebf1c9a07f475041e389ee39640f18eae89ef07c40f38e4a86e7140427b81f881df088c112845901dd05266ac8a0902922d6a065c2c506e500ee49480cb0075003e249800e8c9f47e495383aa83f71bfc0fd464d87ea1e4211fc23f1685192e1af9165222d155e2ab81368c9341441d094888c87152c858463f8dd21bdc56345898b124fda166d23d059a40b231ec6232a4915d6168921b0eb21e222a1c09b27ad02c605885430ae918660bd842c8bf71b8c18243e78562478c1f345b9a2f20d1c21e43db8f220e541ed41898d1a062407045ad916e2dca2d3c83d1f49000600089088b3f000478f449d800212722cac00112a1163600089348b1300044774573800225022b7c00110810c36000830c84cf00041334445800211122b4c00124d914b600089d28a5700045fe4529800254aa28fc0012a15145e000885c8a2300042c4450980024a52185c001061513ce0008be68667000419944ed80022c3226ac001126512fe0009388897b0004a1b44b78002196a244c00112211216000947e88fb00048c142f980020be223cc00128b10e7e000839e88eb00044b94453800251f221ec001104510a600088c68807000446643ff80021c7a19bc001066d0fce000952881db000407643e58002417a00ac00100290f86000955a87b7000433743d78002545a1eac0012a310f460008678878b0004a4c43c380024f521e0c00120d10e36000907e86f30004a3043718002419a1afc00128090d760009170869300049e7433180024d6212dc00104b50c5e0008528860f00041e1430580024ae2165c0010b290ade0009190854b00048b442a38002434a150c0010d210a5600092968507000493a426d80020d7a130c00120b9092600089308477000481d42378002423a0fdc0011eed07e600086e082eb00043b5408d800215343d3915b105205d404641dd887a2c8a0ecc0012449074e0c6842883a3121413d41c395162a143ea8a88834f00a401784ed0a810626102876c819b03343464095812a51ea008c75b0021054e0c480c7920629ba062d4190189004e50e8013143d03169c080c5018e050c012807d02a505ee37f82d306d227dc90a416d87060f5a0adc139030905561d9813d218e3bfa0a4c18b115d051e00083990ed504de00091d08263))))) (q (q (q (ReplayFast.packedGroup 6 0x11c1d983bb08ba0d0c69d40ef854603b63d387a502a5012e0198093020633841518217043e012c063d0a301dd012e025803319c20a8c10b821f26ba50f49c0849f0681012e0198ce10546087c7789381281a3d6410b8f3303be4d7404986cb00963d1c18383c7280e034a025c3b307ba011c7a1830106060032023c15f02020ac41ef888121c21e5c42481450d12090a019c04b01da03fc00480c7023633840998ef1008e06fc799881107463d1c0b583a71e720ab41ce8dfb01fa077c01982431092438440083df07763cec1a180151eae1674260820d023103fe0638f59037e18e4799404b818e06fc799811b01da20441d18f4702d60e9c79c82ad073a37ec07e81df00663d4402583df21c221241218f591e66338431b84d51ead012e1d9816b19c20ee47788a4d059600547ac857d1eaa3d5c0258637047903b608d89550236031c7998ce108063d6454686391501031e08d80ff10220e8c07f84c303d6046c0638be30266204454681f717c604cc2ce84c50a4a03b2099c21f080503b62be887702de2f8c07681df043e0e9c118859d22b209bc08e81410cce20c442c81cf02ba064409941f78b8a00820f5c0ff17c6204426a811a839f0c6c1a18255026504fe293843d04c20cc207fc0c7023604140bc8217048d031e063811b1b1638f40da8f9f039e3c6408e8179020a07047f883a7073a0e8c7f3813f07763f24123811b1b16073c78c8161008e05e408281df201e07ac0a0908b1f7e0ab471e8fdd10f203fa0f5cd8b0b02005480540ff81fe20c441788610cf60d8c25a873d110e404209fc0c70236362c71e81b51f3e073c78c81c11fe20e8c7f38161074e3efc156811d03d6077c250813e83d7046c71e81b512aa3e7a099c25d1ee5031e0df881102360e9c1d184c303ee07ac13782ad026608c4a08840322b61e8c3d280c684df3d9c0da8e16846337ac0da8efc83d707ac0f28d030805031e5438a8b018e207c90f41f7823606fc40883a3073a0d9c11287c503ee00242e286391a0600520fbc14f0f9a456ca9741bf823604140ddc17904a104ce08e83b902c21284558412f9fc6171c7f6411b825e02cc082822f023604cc0dd821717ae0ee439681be8377092c05941339d3a06ec6f5411b8166046c5eb82170495046e09780b3020a046c12880b302e605fc0c08e9d037e1b0408e81f6823704bc059811b037604cc0b9817f030237ac0df86c103ef07dc3c383e2825f04bc099cb03016504be7568dfb016605cc0c08ef10d82092c09780a703be21bc2c08132845f041410995a2841b19cc7ad404980924f7c3ec838d259507462df871904de01c2005c2a90c823f347498f211fc2002c7f540678afa019a0e7c2130805073639b87f082c700bc0e84107821e01c2055c20d0d7501ae2f6851d150247e4125806b015302a405581ed03e237a41518e62815707a41518e3e81533e8477c8e0b04060a8c73a406b849647e42f681210f0214745408a130066041c02380a90ada01ac7d0801d1f3a080c0b185811cea16a404d88cb035606a42ea81cd0b5e19ec07a80ab139a46a48c5833506f21494282859d16cd07360e681471f0d073634782b1054e4af44e682b91edd01ae0198231045e07340f68ff303d240341d18fe900d6073c15882a71fbe3f2c19c93e680d712e40359008839f011c3349084815317b48fc824b020e2a0450980a9039e07b480740a98bda284c1258645074647e40838047006604843c0851d15023e8400e8f8709aa080c0b0868f1f3a39d42c0809b0b5e06ac07a80ff015246a48c589cd0e6a13a481b848911711a3e15683a71ec9191605393390d1d041e77c8a13039a3c3c54080a702423c6c0f88e63013606a408391a923161cd43e888290c532e143148ba4820f041c78383a7084a2cb456145ed84962a042f68a130dca100c32284768dcb00ec5404669827a16ba322c2a3016d17b63d387a50bd907263c481b703923aa231fcba5088610ec2208af1168a48cc58c45ed911e335a21cc7cd06ca153421c831b0f4604dc19b845a8a931534201870e89eb15a422d4439a2fe2bc21b2d4d10d422bc41b28b450a9a04da1b2ca13237e524c85187cd0f9210bc363836505a21e7c5ce8b1916f20cac140877d1ae61cec3fa4365883610843dc8ba2864b027c2f0428da2b645840a38874850f0c440c685ed0c7e136c146841d15660a1c352940108721d5c3a687510eb2514a143c311051a10745638ab307f2107c20d863f050e19a2146c311051a074c19287150e221c4c57c90a315d50c96188828d03a60b3c05684db0c7e17b40c68af3064a100427a8892851b17b426d818d01ce18fc563828d15650a1e168871509b617b40c6879f0c8a1b9414388930a9223e414a8ab68623296c50c40bd86ca0b4c3858aa1062202f4315c27500e10e3e1c781748c4f18ac3138a3c8af715ec2bb854f0c0500463a7813d0c4e124c008407b89e201ea40bc55d0061202e1b482d32959174630e85d0900745345b647ff8d861e42311c6090c462a02196c18b06591ff654d8b488fab14dc38c47d384d2021438f47bd8a9a1ef23e0c55f24311ef62b488288f670bf4136459b8176166a3d6d0cf1e69078e49f88ad025e078a14dc29b21d6200a3c4cf2f037a3ae23c2c25b0e891dd60bf90572176041490994d880cb019447f8a8a87d7) (ReplayFast.packedGroup 6 0x2a044f181c314fe29f42a586052a464cec52e42318e6e24aa0e1c2310072070c4be8a848387436c0e14231838608c486d8a84846317fc4be41c3846247040e14231aa8e2a245c48a80845f1f5c116d0db1515083639b896483af18d4540416f83ae3f8c7e782bb1d2900fe106822d0f2a0c3c16b803f02260e5c0b78410807f08b41068795041a07dc16b94ab15421c1418783970822105c01f822f0a7a21cc0d2422f85ae0c3c550933b045d08b610681f705ae52ac550933b13c2277c382830f0586134c356822d0a7a484425481a50f2208be1cb8052845b134c9e94217a2aa1124946420d85ae52ac99d87c283ef277c3e441eb8f461b6a0e7c2b317a907265828605160106fe35888e6837b1a4453441bb886a28120b7c491082d05ae37094ca82bb1ac4508415382a6436c0ae8a1302bf1f8c50c415d8c0228720a9ca1f0c022874099c7d714250366249808680bf0ccc1ba40418e221ddc46840398f6e1bec01c834500bd00e601c87b70df61eec21386a30f42010403a835501b204a400440d98f42117c230838307da201c90c8445234e0a0c164945d0d5901d624c8055818e01d2020c7b70d8e1f2401c87b70df61b343dd8427231a296402a842f2302010202ac7dd16e62b345a7865523022e62020cb931692001c5de40398f6e1bec3638a590d461e8401c811f0fa2126201cc7b70d8e1f443db86fb00be1edc37d8499026616d4020918d00aa00e45b68b87177a17cc307900e80ab1edc37d87bb084e00e45a48aa3177900e63db86fb0932463452c803880831eec213918d14b2284c001824b01b20104a0c8054826704cc3db86fb0932463452c8b9f007343ec01c41338b8a1edc37d918d0d4d03663db86c70fa21edc37d80d90f6e1bec8c68a5921f5036624c8a590d461e8408f824b0f6e1bec3dd8427028a00e431d92091f3e18c47d040398f76109c3db87090d9e1b1c8c68aad007204cc06c83a322b6000c0a2c0410bd900e655687bb084e1edc38486cf0d8e4634a5280390fba2dcc5a78acd16460cfc2368af91516411429e40398f6e1c248c69419155a1eec21386cf0d8e52940a2834f11ae02f40a78039035201042c940398012037c8ad80390e31053e107824a828b5064556884b15fe1a9c35c40d9955a1eec21387b70e121b3c363918d026603644258aff0536492479f40d98f6e1c2436786c7231a03641a780b3049604149d986f100121d9413441338fba2dcc5a78acd164617cc19f800d069e2be2097c7a10f4625e208fd219088a206a08dcfcb1fbe0c8474841038ab611ca023c47b008d03c60788b8682031e8c2c440ff83921a7207ec53109e503be0a98894800f182400340ed8c121012073c6bf01cd031e1b28008817b08648c44099861e2152049c0d30eb5021e303866080e71e742c24071861a291a035c8130d3e1e3a02bc5bd0b7e01c202ac06b228d012e8ad8a4c808f16ac2538794806703b4670400d808e00cc15187a719c21e943d18149001a446a023c03326ba011c181958b001a0b949c081df2396012c117940d00e6015c3d1892f1a062b3c68e8d51074604041558d6702d6021c0a78833063603a41ad805510f61ada043c6390011015e019804b26ba011c00691cb2b16015c04380090126099c3658d2917d1024e9ae822f14b214642b981770b89021e01980470096015c049938110c61534241854680af0e7415b811f149a562c9ae93810e16040c276805717721d4a039c0332702012c9ae8047045e00343858d8b201e0a6c1ce8073149a002436584ed0e3901ce6c582b6809700cc9ae8047001a4e04a06822500e603a40258d8b201e021c41687330f65021e6c5935d2702169402b859c809701cc074800d044a00cc9c0940d26ba011c8e58a590606024c08185a504a21cb40bc80c10d4216c4416804b1eb101ce006822500664d748e58103262601cc3969083010d01ce006803326ba011c9c0870b1b1613b2025c12f1e45011e019935d001a492c02382a30f4a054c6704047808e00cc9ae800d2496012c03980bd01321e8c4198d8a817b00cc025807326264d74023800d2496040c39888331ea23fc40de81bb1db902669c0931309be4d7408182510e5a05e4523407380e600cc9c0940d26ba2964006924b020602643d18ce11b1635ec6db825107f653fc49c8b5481334d749c0870b0132040c15081bb07121cb41d5407380664d7452c87330e5225e2025c04b008e00cc9ae800d24963e7c0398a508097011c019935d001a492c1168a51009601ce03982248133471419c940680e74d740819381149a05c42a68073017a4c4c043d2c9106501ce04385b3090d012e7a881b71fe1011e019935d2702011c116891914a20a8c1f5804b02e2053c4c38a770d960024297871c808f00cc0818073008e3cca039c03326ba00349258103009608bc7cf81c51f260a8c1fd814f14b2026453b86cb16aa53fa025c00d00664d7402582a3264a4fcc0e287751215012e019800d02060894023c2510e5a1402006c03326ba4e0438580930206012c0778217043e50f4063804701fa4c4c22e80ff07d62944297852707fe01cc00640ffa7024d7438584ec81fb011c0199381009603bc10b821f01d20d02023c0332702040c049804b01de085c9ae821f018e5034a1e81df038a24bc6818acf197a0c0c1d18d511ace)) (q (ReplayFast.packedGroup 6 0x281407790a308b2115c50689f913fe137401c85e30da2235446c909b220a28546b9870109ed054e50991c10586054c50f854b142618142e588d9220a235499d8a0513de0b3c442840113fe106c22b845521da278c4fc8a190e2a1bac2ba91511415054e18889f902a64ab450c4311889e287a0a9c7371426181499d831b06220dd40a990a31559054e7f1815300f509fe3c7913107dd09768e081ad04b90996398868084bb03bc79841cfa382073a10bc21714a108fe3d0817484171e8415b41dda38206b415980ef1ea506f61ca879082c31834569415f8fba20320a0c61513c904764228a7481f7174c33b406383ba018a07cc65717190356348897703790246419845d00a1002e00586390c6a03e2028c8471f421904806404f847e2e6201ac04f21b600d2027c7d707f21ea4a7f831b07f2013c41987d7134a2c8c01a87e105a235cc449910510d623c44908051176e1c6c140877d09360cac44686c9065e4f2415880fb02c209fc06a4051aa5e1ea4391913d00a2197c5d784cd0bce4a3c1b88b98806b1f8c3eb8bbd006a1f8c02790a316f62c74105815e806b46fc3f1804f04ca0c6c8518b7b0e422c74218838105a21e645d8825d0efa00d433e878f07ba0efc24d887d0f5e21ac4789467065e1454364403588620e043f082d10e3621fc8f991210d060a04446816105620fa408e88ed11ea220481987f9102a1e5c41a8d73065e050421080fb24ba00d4048404f863e1ea44bc82950a9e1f8c18f82650f5225e4097804f1726428ca498b7b0ca6021a027d21907da0e0c20d804e863f436c18687d70f5250745cc831d0bce0c7c5c68a1f031e14241f68807243219f434f85632366447a18fc7a910125072186c7a50a9e1422183c421086e0b442f791768603182c30b8b9885af18a4308861717190b2e2a687a10b6a0a32161c5e3231a1792160c42f0f990aee300853c818b092c5098a810f42121406286231749031606280e107861fea15cc1ad01de3cd203dc07b141509ee0438233171d0096015802504b60222007c77b001d015639b87df04f61f9402a42ada29a2daa155d14d1415015624c8055142509ee3ef827b0c4a1cdc27885130a7909ee39b8b7d21461262061c61d0efe1e6406187ab04f5005e399920f002d0aa6111904106b90a761ca82b6853306842a34283a2fe2b8a13dc3810866152c69f85d10a9652fa0b1c6d705324cfc189411b82c6046a131c3a1053a098a137c38508060eb2123c143048d0986269859f0662151212ed1751639096636b86c7227509562c88508848f088c4f14243872a05d211ec1530c05077622181dc80c7018c57c42318436061c228842f22aa10ac11792ab26761eec95687f30bc60dd424c8829000602d41188a730c6a18e42b68f7e84634aac3f987bb045e0384078c567026d02d62ef86a5016a03c2117c24b24760844a5e41ed83da3782116c2331b45085e283805a83b71074342410986460422002c0050bc107260d38983038713bc018419583be092c31e403fa55a436c01f4043808600c20c1cae115be37120b1c3271d020c7c743404382c640fa01fd41d007e0fd409c91dc807f010c451803e82df1a245c18609171904260e4860f15f900fe1c287a7056e1bd48768043070a1e9c86d803f022a1b8c2fd9087082e0edc0d285d70c0500fe37a803f021246d402190db034a0e141f6841321da1e9c30185d502e9042621590db0dea43b4021871f0226180c0d2403fa1b61bd48768043070a47741d4816f0226043c08481a5007e060c2158602830750440c185711385060e1c8907904f6096423192bc82df010c343879480870e140b7822d07560ebc0c1804305821a640ca92290f1655941e5908709ae0d34961419589a20e1411683ab03061e9c15b85c082df0e143d3801502de421c36b92bd239613441c283ab075e060c02182c104f64e2c2b285c082df4554268838508a211249ec81db0346087411683ab075e070c0218217021e14dc29d90ed0c0618b44ee819502dd08b63d383850029076e22483850f4e50f420b90710dae005426883ab075e070c02182c104f64e2ca1d41c387560ebc1608719273106ee08584bc82d7287c0dd89fe818b062c06241178c160cb491891bc82031efc94587a121da0024213833703b5021e0b58087250a2a1a043c16b0202045c542831d010e29f42a68a810fae08ba043c16b0202045c542824515061c5c0e18a7f045a08c453d8493010e2a02118c1c314fe152c0808117150a0914541816b0c46278c3df853114f212343fb892d0fda08c454485372a46161c52e8a69245e1a42118c3f102d508be544914d051908b64f181c314fe17a4540416b822e08b454241258ace051a080c10109a205aa080c125022e2a1437d87b70ada092c4f18a81229a070c53f85bf0b6e2a1c53e87db0c0a2a2c08086a90f9d05ae08b8a85045e29ec393816a845f045c5428a81045e29f42da8a8721b62452117c125229a29e408b8a851502070c53f857d079e17043498a8282d708bc53e8117150a14dc0b5422f950216d4851892282d704948a68a79022e2a144f18a81038629fc2be854b0c0a1704a91868702d62972092c117150a2a241178a80822f045c39b8a81147e1b0c493411792fa1e8411880390c0229e411e854d056e16642a48125022e08548518a3e847b) (q (ReplayFast.packedGroup 6 0x20b429e84b300dd012600791c10f421cba005c4d30f42012402081bd0592486400780730a7e47040d6821b043a1ed402781df2a3e001c53086ad00ea1cd429e84ff0c92002a03ad1c1001e1e8423c407380ce01ca037c06f09e213fc32085a71ed2119c7d34073808206f490c91c1001e06b43d0879107aa099ca9a40678082073c8a8804120a221d2027c04100f6470400781ad000600b43d080390b6a1e343c8914d056e04940de813520a24a6a020c0070046126201ed1c102dd008e00390a3229a14f2007c007001e0b0c011400f8082003c03d933b00aa00e401e86c30f22013c1d186591549013e01c807b0f4204940d9403d8082013c3ee8039001e01ec99d91c117322d3c0c6803c809f00e4007807b267647045618b45171e0bc43008b6a808300e4007800700f64cec8e08bdf173e00f679486411e8219642b68360801f003c99d8494801f003c020804f000e4cec8e08067007a168403980750bbe2e3c350816a80eb01ec39e84c709a6168439c80552676470403a80c71586074c1348bd516d614cc30f407580f6063455e407393b6015201ec05500f600f44ed8196807b1cec39c841b0072178c03d933b2382238c3aa80090fba2b345cc8b8d059e06340738073007a2e02033c00700f64cec8e08ac717261954401404f8072001c03d933b2382016c82887b922a21b3c2b6875d00ce013c5638b930caa2db2033c007267647042ef82870949013e003933b0d42013c561815f1599013e02a86a106361e040ef800700f64cec20e83590a7a144c07494e120f213ac06b8819226e013c32087dd0b5a3822027c07b00ce000a020c00f000e4cec55d8b4906ae2b8c0038b49168a1f743508b4e807b01ec0c682cf000e4cec3d086a5171a00f439a818f081623645b991050e0e137c47281f916460b6c0698508801f4cec03d800f010e08cc5618007173e28848e0827b0e72074c156400f800e01ec8e080ef1bde003c02782eb1e4e0e9c1d080b31d420ed42f181670562021c020807500aa08b45c94041810e106c00391c10f521e048ad83e9111622c40208b9316921f9c5c3843b035d01068ad8781010e106c02087dd0ffe03aa020d1c10f522d143f48b8f00822e12027d33b238203bc561807b26764704043822d1581003e99d807b238203bc7968def05da016c408856d04ba2af45614007a1b6001c00780f8800f001c07c87710f361bec03d933b2382040413d80870c4608cc561804f035a109c1c291512a022dac06280ad0dee136c386872918a60b34578404fa67601ec080808704662b0c07c91c104f6062c311804f0f42078c31f85e30c0254e45b588b3015a1bdca35410181f2001c3ed808701f2013c03d933b23822e3c5618623032a0ae42139151283246b45b540f981f2001c3d083370d6d03e6956804f174a03ac003807b267647043d08acd0d6e2e645a7816f171a063c0ed854b0ee6168c46c88bf220a162c35e813b085e1acc112812b071d03ae03d91c110e220fc0d681491e69013e075804f00f64cec8e08acd173219542bf40eb809e08bc5a7404f8496003e00387db0201001e007800721b62f02007d0db01d603b4a5285e30d26001c8e0804f01f216845cc8bb71702003c5c640f981d61f4a076c5b50fa503ae34990ed084e03b486d87a1294a0b040a986fb039e180400391c10a6e20b40ee845d29e219f45c08b99176e03e45918b650efa03aa0eec0810962470441680f92011054e03e8081085e054a0e7c7a1053a456a0a9c8330e521ba4a6240eda1b6470403d90ed084e06b412580070292054c15987ac800f1e843df823f294a43b4213800702a603b4160845e82a714dc02791c100f643b421381ad04964cec3d080ed08be118490c823b09aa073a076d0ed084e0aac06a81dc809f013c29a87190d0e1e3a027c3f522b9001e8e0800701da2ddc8e08153047e5294876841b084e1a4c5c8864723822d0c1678b8f0f7e1e841608601009e13645b440ed847e1a4c8e0800717222e3c8768427168652943df815300f61e8429882cb058205bc0278b1725a21fb2003c23f21da109ca5285e300f603b40fa8531059600240038415167a2d043fb918483eb43b421394a50d2607d403d8009000e2d1c59f82e7168107d63d0915b024a1bca076c23f21da109c34994a50f7e054c03d933b085e0aac0fa833d0c1203b45a3831f167e0c443008b3d27ee02b41e78b410c8216d4722431f85561a4c3d085350a061ba41fa85bf00921e52188c153047e01ec21782ab21da109c3df833d01da1824a52933b0c022cf49fb80ad0dce3842076c693294a01ec0768b1b0e2e074c3008b14847f1efc0a9807b23822e845ca8be9255a2d2c32a860116dd054e956933b15864cec8e08ac102a608fa160c7c10a1108fe99d90db1599054e03d933b02a62aec00380ed085e0aac55b4153a6762b2203dc23f02a6283c50f83e507fa4534851807a847f2a7c0a98a0f0a9a0ff411f416b8fba2e620a9c1530582054c21794bd1426287c0b587dd08de0aac50c42c3a67643e20a9d1c102a62842155d33b0f42201c34f811e82a7054c16183110556284a188ca130fee10543e78a1e858728640a987cd1559054e5098153058610543fb82aba30e0aaa09fc13f0b710b0e8e08a1082a747045088153143e061c91d933b13de152c509879d2382) (ReplayFast.packedGroup 6 0x164aa841b05460014408809b024206a40d58a2b22ca43542ec90ad0ac60692002c41b000a026c3fd85d7024206a451582350ae24354081801f232e08cc005400592aa106c20182a30ada1d7400281c1036e023c0eb8e10800b45944aa841b054615b43ae81db157a1414540813f000906d66838ce5036a315a139c7030079047608e884284d3044c268871903e9099e1848160845f00d457941ff8fa61e3c268871881ef03dc1cc8cef0ace05d207bcf7b074a0c3c7028f5f05de299c7c087b101ed07f630890c882bb05747998e7903fa3eb20aecb2716c100c638591c50b3600c2064c0c9031a2862064c0c91436284c3f080f4810b021403e85bb04d1032650280c913f2284c01a80f480af202402b40c9863a1ca40ae86ff06d20d7c169822f093a48541d0845304e2456c03a805707965364a7280c9066210bc86d882d03fd057607a87290cbe284c50281970fae287c50a89ef0f9e2494350876f085e27fc4f183810d6a44042f8815d1415097634d878e84a735543e6803d048f4f643c8423f83b6177211ec0cf0c2a428211dc389070e18cc234868a8467102401f42318c2208cc0aa42118422465420c422f8e521bfc169849d101501861c4806080230a0438d8010845b196c8e542038406428c005420395262a04608862117dd04ae5b5812b0fae2dca083d3e1061e2244a6584d3020d0136101804c84230b748e6420b83be022c20181e883ff27fc5068a11143e1de426e88bc83eb00f40f6d0db0385079e957809683cb14d43ea40e581ca094c7a741318f4a205c2a3402b804e00ac09840a585be0292044c7d1042202220f1c0d70202049414780c4800f001c11e4053800e014a0f0c0070af5077600387fc80db001c03641db800e264a0e9c0070c31074600382d8839f001c46241c3800e1f0a060c007018106ce00385ce835f001c2e64197800e107a0cac0070a31064e0038970831f001c54d418d800e24720c5c0070c590616003885282e3001c377416b800e265a0b4c00711f5059e003898e82c3001c4bd415f800e209a0a6c00728a1051e003916e828b001c89f4141800e2eb209dc007085904d60038aca8257001c5b84125800e2c82080c00715ed03e60038ba281ef001c4fa40f5800e2872079c007166103c60038bb481d7001c5ae40e7800e301206ec0071699035e0038b7e818b001c5c540bf800e2f0a05ac007177502be0038b96811f2a7404781e703d9023e6f681e11bf9004e528878513b900163e68007146602dc0ef82a3000a19c404791f10076100c02d80af1f423d4c76f8b0b104a203c98f82e5083d001651980b703be0a8c01d840300b61f3400280130c9e40c42404013800e00ec0ef8a33080602dc151805b0f9a1dac00940af83be02bc50f408f816a023c0f981ff1e59023e7c781e71e9100163e68a33016e077c151803b0806016c15a8675018a023c00280bf0289023e0478627146900160a685550bc20a4400240c5920203cc2aa8324817f077c0a040b59fe63d3c0f28f94812f001c301407b800e02fc1818097151d01de44c94112439015e02b921880eb11c42ae81c280af001c03b83ed00ea487417f82750f020b941c187370766092402b80f5063a14dc160853b0c5a436c4168fe31fda3b9c0b383e680eb01d490c4077a4320fb41c183ad00eb0c74222405f800e2efa00bc6d50d8e1e8c02f8111002d01cea04854f0db21fac13989f280df24048ca803a80cf02dc3a280cc80671474019404f801a0fda024c425007d006637e872905ba0dc43d380490a6209b400c844d089e12dc159844d0f4e00fc12591db06ce091c509867f0b89006600382dd0e5214ec37e83c506e201dc2988419232e013c0c9854122fa00643968beb1192445c1a982570779006637e83c500921ca416e83710a7201dc20c804f0326150429d80190e960d2c8398887057a095c33286af0e3204e406e40198a6214ec39486fd00ee0b7420c80490a72465c1b883c50f4e09b402781930a8200649f886e908521b4c1d383a1030a001c0e8941c80330b743948229116a0d4c14580190dd20a4c0b8825e809f0f14a118559026d01260038925283a14ec29c83ef22ba1a1c13f4041800e143a01ec007283900e6152942880470e141248022806f184c0b04023800e1e9c1c282b7287a178c11e8603004651cc004836f006e001c4bc8531166e2e0201bc00b0916001c01b85c9000e19ac3fb891f00722f0c5d78acd0ede553a01cc0070fae10fc20a4037800e2e2c3eb8b8c8047001c301823d0f4e0e1415b824b0016178c1608531058e021c011818b045a2de45c28ba50c7e00dc3214023800e2e5c3e38b8e801725e4003c0072476001ca888007084e01ec01c933b0462008c8a68a030016470401e887101e21aa201ec007070a082a01cd4bd000d002e1178007800e002c3788af52146126400593d90226003e39687908017008c01c800b0ada01042b387a1028e1e42005c00f2676002c30094188017019c005804f00f600f4070400b80ce178c8e0800f0f421ed4005855f0a3e0124037873508f101be00382ba8093013c0078187000e01ec99d91c106ea20cc22e80b50509002e02092190f6a019c02791c1001e00b4a8f81ad000e4cec039821d043614fc0b4804900161e541d092c1081e03dc03794f52aa501be003807b2382)))) (q (q (ReplayFast.packedGroup 6 0x2542a681590072112c4388bd51426171400f8096800f092c04a8087011a00141258087016e03bc0198569012a092c04380b7000a03bc225803308061534438800707922f52003c095000d03be0778005027e12ec08e413f81de153408ec033012a001433f809708061bb2077c0950496021c046c06502b900ce1258087149e021c3d187a7012a00cc93882b3036a33945098a0502921f5c0a640338f4e0254292803301de3392019c7a30ec20254043848110e2165c0198755016900ce04b818b00650016046824b028e1e8c0438095023a050c01d80c9000a04ec3d1870b027d051e04381430076118401e845f068605b2046c08d02c20254043824b023a1e9c0a1803b028204fa08ec09703162a3204ac98309d2459427180870fde46d405b8143028e155408e809502a1047627187ef010e46d405b8143023a051c3d2840308fe19fc0d5411d8f4a100c27187ef236a1b3436f86d5093a2f5405985d3038e055c14a811c838f138c3d287ef038e1ef41eb41c78daa1f2401e41ab8f4a021c27187ef236a050c20186d5028e06ac3e48474828f0f34124404d828e013473181f11df1048e09181e8813f027c29093d6832727846144189900a00f209ac7d70269048e1e98200819b095433f40a7812e17543d28174807700ec112808680cf14740438067019a048c05380a881b3147404380d9221202f415181210311059e0f88e55038e37220a3c04d03e6081c72e406382c2021c22c801108ae051c3f187c90e56064c031818f15861b1458c414788ae11642178147002204940c7810105a21f2439580f1139e1a0c1ee867d02cd002e381800a80231cdc00841ff83fe002a139c2730015047e08f800a83cb0794005405780ae002a083c1070015005e39b80168093012400540198032002a0a9c153001503b6076800a85d31d9c00541eb83d6002a01fc03f00150b9e4b3800a825f1cdc097428d851a002a035c06b001509de13b800a85cb202c00541fb83f6002a0e9c1d3001505ee0bd800a8003000400542df8b3e002a16cc595001507be0f7800a85af53e400542d38e6e2572167c61b00150b3645a800a859752ac00542c98e6e2bd2122c24500150b1e39b852c83331cdc0cc42c38ebe002a0d7c1af00150b06288800a81fb03f400542bd8dd2002a15dc6e100150ae639b8944856b1cdc26542b1858e002a00dc01b00150ab61f9800a85571a1c005424f849e002a14ed21500150a4ea83800a85230f44005428f86be002a145c34900150a1e9c5800a850b0c1400542818e6e4baa13fc73706f509ee39b8560828f1cdc0a342759386002a137d13d0015099618e800a847b445c00542398f9e002a11ad0db001508ce34f800a84631a5c005422f86da002a10ac749001508463a3800a84071d0c00541dd8e82002a0e8c73f0015073e394800a83871c9c00541b78e4a002a0afc6ff0015050637e800a822f1be400540d786d2002a068c53b0015033e29b800a818714d400540b58a62002a057c36b0015023686d801080db01b438181ce80db0744008c06d089e004408b810080db004400587d10e66018e0318af080cb06cc0368a12806b17ac09b40118f9a112c22890a3237e021c046803516f22e7458c8011170900d68df87cd0896023422890a30016019401a8087001606dc00887e3018902363e68451010e428c225842f001610e40e181dd02be0a0406186c927fe123c1c980af019e023406b40af80161c54194886d2216019405a84dd0fc602bc068814083bb00d400541c3a37e06de3f180f082bf1f342288087214610bc14080c30e7a2232061c71511e623d488587f9047a019205ac6150a3502363f1800a80cb1f8c06b40358fc60492005c00b03be057c0e187cd006a112c58e90d515e606dc2e180b50f92428c04691bf0e1a01946018bef0022308201ac1dd02be1f3421787a30016077c0db85c3016a00d415b820306fe480c50c4035801602d40db8035163a030c5c3403582be002c1fc81b7016a2494579803518060c1c064420592960dda0f7c7a30b190136102804c80f7544c03d407780ee193a0ebc7a704dd00963d2802483831e8c13240618aa60182086c10d08bd055621783d8801705540fa812f0016428c8df915b056e0e643794155950a05540058009016a0774350822e836f002c5c990a30d6214f20d5c6b1042a1e320afd42f01690556861800a81ef06f41f240d981ee036474581ef1fe503de7c78e73040e3e52072c3a905d208e431b80f71572108a06cc1f31d1102fe965878c80cb1f8c5c98b7b170e2ec42f380d880c71f8c080405f80be018c3e680be80c703940aa87cf039e017c043806300ca0e2c3e78ba5010e287c125959f0bea057c0298531088e2e0410890ca82bf3eb42e285b505ad05563e6800a822f2bcc3f18af081cb03948be800a81cb021c02f87cf063a2e9432580e501aa2c8c16e94130496567ca3c811707e614a427294030602155c0aa8b8c822f2e94043824b143e2c8c566812b022e2e641ed82311719047e2a083f281cb0c74081405f8f7e021c21d84430882017c08f8b45039e057c0728b18823f1efc01e405f8fae1f6c02f808708761f5c22084430f7e03740e7815f024a039639480e4820749ec90c82550cf103968e587a70cbe047a047c2d51541001615180e5000a016a00fc505027d) (ReplayFast.packedGroup 6 0x340fa80450069012e006801b08ba065c42d4045ab0e1aac08892b3076240ac3c94039ab0e0bca01ac01105d2091a018c0110dbe1b5c36e82f905ea0ba49ec81bd075900be09d86d700220b8416e838527661aac14382e9131500ae09d801104e60012010c011047200f2006c021073200342b38175005300540fa402580220272010c017001a15b43c8803c802b0044132400d801a01a400a400d80360084526800d04460012006c0152702003481281b2804307d400882650251005e0088234802b232440883a3002a005c0f64015919220441d18011002a02d4010940d182900868ad81f4802b0054002401794ae1e4200ac8c910220e8c00a81f50036012c1114015801a4de40c5401180aa058400886f121460b22009d3b30de217e40bc80cc8023008400b87a3002a004411182a5044e428c00988e300520094328809680530834935402587ca0e7401a4021802e031c47185c48023005c06390a311c600544ad8011001a06e431783668023005c851895b0022004c09d88e30f46005401081a70cc603ec3c68053004a1c2c16a81f90e56058ca0382af01b60982010c01721461a8400880130276238c3d180150036025c010821f0f96046445d820d08f90086851895b0d42238c3d18021017e09643c840218e160aa49eb809f05f2011200bc005002b00543df8160802b00540b080130eaa03da00ac161002e061c009841b00361e8c008813b04b60084043824b218e44240d48145014600a407380f301d600543bf813d049a3be413e845b20da038ca6c4029804205140438011030e004c20d801b01ba049406284330412477a010c011030e006c85186a1020205a444988f103c646fc07840178fc60584001851d0026004447181ad0a9e090c0b5401580362e940088957050610cc58c40138192004c014801b002e0e6401581610f4605d400a82490a9a159c52685f7018e00840d68065009d00ae01480130732005c097818f02ea005421085670b8a03e200bc01700531ffc0b0401782c2004c0bc824b03be422c37893b30bf20e9418780630f99004e009824b0052077c0158031004e004c01580170de24ecc01c8251211617e408289df03262784017402b802600ac01cc1810c9900ae01480170346004c0cb802727661bc40d0802b0bae422c2fc89df005f02240b0402ba812176c36c8271032d004e00b854f002617f44ee82810af1004e017802b002e004c18c80290072175c0f0805702c200440cb4057861e277c13c819880730ad416981e0805f1b0c0b0402b802e294402d854f0571005e00b802f14a2016c04b850d268a00a401c8197004e099c01540398022008a017c0c9002e04bc04a809702c21b0c85180bf0052065c097802e8063018c8f88196802f00c400b810b0e5a16943c84017802e1f340b0401783be018c01c8161002e277a01cc7c902c100c606480388057025c0f380bb01a500a6009805702c2004401480390d86428c35080b7005500be12d802d068e023a015c1610022428c04b84ff04f6085c92f802d006100a6009805702c200443d1801b01f600ac014802f00e6026c046808701b2116c0b283c1039a0f5a039c217047d00be07d802504960234350823f04fe00c2015c16100ae004c8519273058e07da013c02f0055004e0b080110f46004c07785db004e01ca077c1610f4600448518095016f1bc4164409594a20d1c4ee40138496004a02bc16100360044a5380950f99006e05b801b245207d200dc01b00ae04ec0c4813b0f4e03bc00240b780ae02dc09d87a70246015c05b83a30276006c1d381d713ae00f205bc01b049603d4222851d016d03d61c181090036092c1248121035a4a7494f83e103b2159c0d240ef830a040a02bc0ef03ea015c07a92288213006c00240ef803610941868038819300440b0401b8192006a066c4af0329006e08e844905c6033421287a701de045c08483ed0a4609dc00d8233046e010e12b804281df03bc066811d007a112421287a71036048e26a9218823b033409d805703e904360d7882c819b03349148109019a48a402a410981de00f2066c0cd03ea03d690c812f08890336066826503e903be22b8238819b07d490b839f24310326a498160816f15b40e240a5a29627648a381090395027611a803c812b077c031407780ee065a046c7a50baa0a62037c0870066058415680b500dd019e02680d508be019c151868c80ef0a3c22e404d81ea04cc0c68235143d00ee0e780d7021a08f201cc1ad000900ce0268122803f1db4427885f0776160a003c2530075001604a80050066100c1258007003e0a9401c808d012e027403b82a300b604ec01a866f0a5624942a8890105aa070203bc095011a025c00f8007049600140198403010e02dc03b854d22ae0adc0f384f514da08ea03bc2a5276e100c2958077027603049dc80d2813b023401c800700660014152801f0496100c04a8087013a02dc9db80a5079a01dc438819517a9029604b854d22ae0adc19b81e709fa08ec0528464813b025404680970072007c12580050066100c1518bd510e20acc2a69157056e165c285823b013a0c5a046c039000e00cc00282a5003e092c2018087002602cc15180b7276e43440ca4039800e032201ac54d0dd9007e002803302ee033425f4007826e00d400281270066001c151824b0806)) (q (ReplayFast.packedGroup 6 0x7943ca400b800a000c090800103ea00440d880a30142026c01482df2ab2002c0e180cf0186079412e8974801700340b88005000604840d880a30022028401482df0016000400d81f52ab2253c4648017001e1acc22e807703a62722006c0050002006c0fa8003024206c40518011014200a416f9559129e0a14464801701a20034149400b800607d4008856d012e0b0c3ca400383ea0044132800b002e000c00781f5000a00440f282c311ce1b9c00980e113ba00d40028011012e17542da828c8027004409d83a105c9002e00b800303ea0014008801b106611740f282c311ce1b9c8a3868d072a029a001c02527b2003c0fa800b0b6a0014000801b129e004409d815f0182000c0ca858f05fa1d8c3b48389052219dc147845d262608a2001c00f03ea002c2da80050002006c060813b0022000c00987a50cda175c2ea828f08ba15ac2fe8351044211ca009c1f5001e002c2da8003000a000400d894f0276004401681af021a4e142de824f0576004c29f821d039e0a2417240138002004400d9537011618cc0a9862b0759000e00781f5001616d400180c12296176c0b7400f8496001a005c00b001e4f644ee400f87560e1c1c480050bb6517a005c3ab07121d8c00081f5000a004400d826b0b6a253c00793d9001650649c0828f0339002e0028001003607d42da894f03be00441d5800f012e0e1c9ec856b071209ac0d086950b7a002c3b183b1092e0884114845d00ee0af414e9079003d003e0fa85b50ec6001400885fd068e04349ec80e0801707d4008856b04e900060fa801101060fd4000813b027201aa000c01b0022057c00b800101ae20cc16b81f507ea001400581dd04ca004c0c0817d001e11e43b4867700e2122434640138c9a07d2007c3ad05fe0eaa005d12b03e90006008801703ea0fd40008231115500060fa85bf0002001c0088083000a006c0058003001e086410d82e70121003e0fa83f502b5003600380110036073c0e1833a801702140fa400183ea0fd403e8083000a004400d80ab076e06040bc814f049608e412f81df02aa133ca03800b09920004251400b83ea0fd40ef80110472055444f8c0b0c6a000a003c01b000e117c003800500160484884801b23f200cc043400b800e006c22f800b000e0014a278b2b035a021c019809b0261002e002800716561474043801100364d3405e90dd234a431c4df8059010615f4005800d0276035401d820b052e059c7b78f9d1f0e00747058e75054e02e446580510b51003600d800708bd002e0028007003614740334007802200140038409007d001e008803f0836472c1c280050a3a00f402f82b7010e001428e801b218e00cc054800722ca01ba003c0050036431c043812b015a2adc56181fd157d001600680050046001c24185510226454c2bb4007801e008c0058005049608b400a801102be00bc00d800708ba13e40f54007805e00a40088023051600143788007002618cc25692b10955004e011800b000a092c116802f001a001c3198021004e09c400980c12b0e0172003c023000a092c00593b90426001a010c023000a4ecc378800d0cba024a007c023281a00ac011800b005e003c010805d074200c2010c00f0046002c002824b045a0054017800d0022006c0f780cd08ba00842d281bc806300bc014801100460a2c002824b001608b400a800d003607d411a915b08ba20cc4168bec801f00ac00580050022057c01783150216169400781f480570014ac392b3004b1e440fa4023801600140088023012e00bc0124023804600440158171046a002c002824b045a0054006801b08ba20cc5eb402b801600140178011004b0b04373402380160014125822d27661bc400a80290022057c00d85f903764e040b981b704550056014800b00220a3c002800d04961bc49d9822d004613942708633002a17e4009817f0755005600280290016004401181cf005e035c0af8313002a09c412882a102e60182011c005005e00440e7800b01ae1bc4014828f02be00340dd831304f211ac00a915303c10056089800583ea005400b8023000a0044005815f005e0034015802503f200c4165831301662f541cd8271012e01d40e482c1025a052c01ac71d000500c6005802b0022057c017849d004b005c005943d00221b540e781db004900ae00b800b000a50f4017801100360a2c01581cf0f0600d2015c02f001a00ac13680b28057004401782d880470044005943d01ae08d40114025801a006c419845d0535008e005800d0022006c16b8035106601ec07f400b801a0044012802b0062001409d800b0072008c0594039a7b235543c8802a806300ac018801105864fda018c02502760e143d3800d075a004401593f7021e13ec18581d103fd00ae0158025801a00c400680112766009401c810b0b4a1cb440982330f2500e60088235005e47dc0258011039e00949d9802f001a006c03582692b0e1cb4122810512d20d32018ca510cb2016a017c00d0dba1b5c01780310072145c02d403980621b5c36e8517002200bc0fa800d016600c409d84070472008a018c02f0dbe1b5c36e801103f60a3c01882fd046a00d6006801b08ba20cc23b403180221b7c36b802f03ea1b74006805b05ee0bec03883f5020d00be0fa800d005e00c401c8034806300bc0fa800d006100be0fa800d005e) (q (ReplayFast.packedGroup 4 0xc01f84090f4e006c13782b10462093c04b8a9703220292007c0030002004400281a3059a219c06f800f012e53f42e2400f8022073c00087a705b20dcc00c400b800e000c0008011007e0014204840d0346067c1c287a70036003c04b800b05b2098c07e81d111560d42007c0010022430c0048003000a006c2e28a39166a150c05a812a801b04d4566400b800200140d1801121861e9c206828b105a05040cd819f0036047c2a0868b00da0a7c9a5856f09620df408d40078006005c0034003800a0edc089872d00021e9c00280110016085410182110786000c125400b9192000400280110036053c12593b304720b3c11681a312c601b49de811b040a060c0ea803d00f2456c0864003822223240008005045a066c107838523ba032c1d682c5081a010c1a940018006001400081bf10a10006001800b11920002005c00b0006153c00b800f0f4a15b42ed838702e9000600586b10a9e1e9400b800f03ea0044000828d0011000600280030242000413585c4800300440fa8001001a0aac0ff400d8022000c00d8017012205ec0cb81d3000a000400581210d62153c3d281f5051a253c12285d90ae209d4006800f0342020408a84b10d2a02c41c382db00820b7c3ca83a50132039401b400d8016000c00092770ada07d400880cf0556) (ReplayFast.packedGroup 3 0x268001002201240008011000e09cc0008005000e067c1c28011003600fc20684090006155c076915b0b6a01fc1228263039e08bc1204003800a00040088003007e102400390c3003600249f4800b042a00341a8822907ea05dc3c9400d802202bc00080050346067c074882d000600040088215001a452c07e8096801b0e8c023400b800e00040088005000600fc204840d03360e143d3801b289a253c1a89503277e030c15f84e70509002600380010022430c0048005007e10340d1942b001e004c00584f10be6025c0b790d90019004e00280010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33372 : (runProg 6 (evenMask 217) (s33372,get4 s33372 0) p33372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h96 h104 h106 h111 h112 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33372 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,(R Z7763 u111 111),(R u1 Z6 1)⟩,⟨Z722,(R (R Z4806 u78 78) u112 112),Z722,Z722⟩,⟨Z1471,(R Z5797 u112 112),Z1471,Z1471⟩,⟨(R u106 Z2391 106),Z6779,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨(R u68 Z170 68),Z3581,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z935,(R (R (R Z4984 u32 32) u96 96) u112 112),Z935,Z935⟩,⟨(R Z1738 u42 42),(R Z6092 u111 111),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2668,(R Z6968 u111 111),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z351 4),Z3809,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1114,Z5284,Z1114,Z1114⟩,⟨(R u104 Z1962 104),Z6334,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2784 117),Z7206,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4422 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u57 Z1248 57),(R (R Z5607 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6564,Z2196,Z2196⟩,⟨Z3052,Z7430,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z752,(R Z4841 u78 78),Z752,Z752⟩,⟨Z1510,(R Z5843 u112 112),Z1510,Z1510⟩,⟨Z2416,Z6814,Z2416,Z2416⟩⟩,⟨⟨(R u65 Z218 65),Z3637,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z970,Z5030,Z970,Z970⟩,⟨Z1799,Z6162,Z1799,Z1799⟩,⟨Z2705,Z7053,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z418 65),Z3879,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1135,(R (R Z5441 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u104 Z2007 104),Z6394,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2822 53),(R Z7284 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z640,(R (R Z4462 u32 32) u96 96),Z640,Z640⟩,⟨(R u90 Z1325 90),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2242,Z6638,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7458 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3458,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z782 u32 32),(R Z4881 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1572,Z5982,Z1572,Z1572⟩,⟨(R u64 Z2473 64),(R Z6860 u111 111),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3719,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u68 Z1010 68),(R (R Z5119 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),(R Z6224 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),Z7080,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z515,(R Z4027 u78 78),Z515,Z515⟩,⟨Z1169,(R (R Z5512 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u104 Z2079 104),Z6442,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2892,Z7338,Z2892,Z2892⟩⟩,⟨⟨Z660,Z4644,Z660,Z660⟩,⟨Z1367,(R (R Z5651 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2293 u112 112),Z6717,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u64 Z3219 64),(R Z7561 u111 111),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3505,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u65 Z854 65),Z4926,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1603 u96 96),Z6040,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2608 u122 122),Z6907,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z316,Z3763,Z316,Z316⟩,⟨(R u117 Z1067 117),Z5217,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z6280,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R Z7149 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4204 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1207 u32 32),Z5572,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2164 106),Z6506,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2940 121),Z7400,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z706,(R Z4737 u78 78),Z706,Z706⟩,⟨(R (R Z1416 u26 26) u32 32),Z5722,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R Z2347 u111 111),Z6748,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u64 Z3276 64),(R Z7679 u111 111),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R Z7779 u111 111),(R u1 Z11 1)⟩,⟨Z728,(R Z4825 u78 78),Z728,Z728⟩,⟨Z1476,Z5802,Z1476,Z1476⟩,⟨Z2404,Z6783,Z2404,Z2404⟩⟩,⟨⟨(R u68 Z174 68),Z3586,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z942,(R (R Z4989 u32 32) u96 96),Z942,Z942⟩,⟨(R u106 Z1752 106),Z6110,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2677,Z6992,Z2677,Z2677⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3835,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1120,(R Z5294 u112 112),Z1120,Z1120⟩,⟨(R u104 Z1966 104),Z6342,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2788 117),(R Z7235 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z602,(R (R Z4440 u32 32) u96 96),Z602,Z602⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5622 u32 32) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2210,Z6586,Z2210,Z2210⟩,⟨Z3072,Z7439,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z756 u111 111),(R Z4846 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1535,(R Z5852 u112 112),Z1535,Z1535⟩,⟨Z2420,Z6825,Z2420,Z2420⟩⟩,⟨⟨Z242,Z3644,Z242,Z242⟩,⟨(R u4 Z980 4),(R Z5041 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,Z6182,Z1808,Z1808⟩,⟨Z2713,Z7059,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z430 65),Z3883,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1150,Z5476,Z1150,Z1150⟩,⟨Z2016,Z6408,Z2016,Z2016⟩,⟨(R u117 Z2836 117),Z7295,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4467 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5639 u32 32) u96 96),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R Z2264 u42 42),Z6646,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3158,Z7479,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3471,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z806 u78 78) u112 112),(R (R Z4885 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1591,Z5998,Z1591,Z1591⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6879,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z281,Z3727,Z281,Z281⟩,⟨(R u68 Z1016 68),(R (R Z5124 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),Z6238,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),Z7108,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z531,(R Z4035 u78 78),Z531,Z531⟩,⟨Z1176,(R (R Z5517 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2083,Z6462,Z2083,Z2083⟩,⟨(R u104 Z2904 104),Z7353,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z664,(R Z4672 u112 112),Z664,Z664⟩,⟨Z1373,Z5681,Z1373,Z1373⟩,⟨Z2316,Z6722,Z2316,Z2316⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7601,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3539,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z887,(R (R Z4953 u32 32) u96 96),Z887,Z887⟩,⟨(R u65 Z1689 65),Z6050,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6917,Z2623,Z2623⟩⟩,⟨⟨Z327,Z3780,Z327,Z327⟩,⟨Z1087,(R (R Z5235 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u117 Z1911 117),Z6294,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2756 53),Z7173,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4252,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1212,(R (R Z5590 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u106 Z2171 106),(R Z6522 u111 111),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2944 121),Z7409,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z710,(R (R Z4744 u78 78) u112 112),Z710,Z710⟩,⟨(R (R Z1420 u26 26) u32 32),Z5728,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2352,Z6755,Z2352,Z2352⟩,⟨(R u64 (R Z3287 u32 32) 64),(R Z7702 u111 111),(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,Z7792,(R u1 Z15 1)⟩,⟨Z734,(R (R (R Z4830 u32 32) u78 78) u96 96),Z734,Z734⟩,⟨Z1495,(R Z5819 u112 112),Z1495,Z1495⟩,⟨Z2408,(R Z6790 u111 111),Z2408,Z2408⟩⟩,⟨⟨(R u1 Z186 1),Z3593,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z954,(R Z5005 u112 112),Z954,Z954⟩,⟨Z1773,Z6126,Z1773,Z1773⟩,⟨Z2693,(R Z7006 u111 111),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z377 68),Z3866,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1124,(R (R Z5418 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1975,Z6362,Z1975,Z1975⟩,⟨(R u53 Z2808 53),Z7250,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z619,(R (R Z4448 u32 32) u96 96),Z619,Z619⟩,⟨(R u121 Z1279 121),(R (R Z5627 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6594,Z2219,Z2219⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z7448,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3428,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z760,(R Z4851 u78 78),Z760,Z760⟩,⟨Z1564,Z5861,Z1564,Z1564⟩,⟨(R u64 Z2457 64),Z6839,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z250,Z3651,Z250,Z250⟩,⟨(R u4 Z987 4),Z5053,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,Z6194,Z1816,Z1816⟩,⟨Z2717,Z7066,Z2717,Z2717⟩⟩,⟨⟨(R Z462 u42 42),Z3892,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1156,(R Z5492 u112 112),Z1156,Z1156⟩,⟨(R u104 Z2059 104),Z6416,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u117 Z2846 117),Z7302,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z650 u78 78),Z4539,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5643 u32 32) u96 96),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R Z2268 u42 42),Z6682,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u64 Z3174 64),Z7507,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3489,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4890 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1595,Z6016,Z1595,Z1595⟩,⟨Z2560,Z6889,Z2560,Z2560⟩⟩,⟨⟨Z302,Z3735,Z302,Z302⟩,⟨(R u53 Z1038 53),(R Z5158 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6254,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2742 117),Z7123,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z540,(R (R Z4070 u32 32) u96 96),Z540,Z540⟩,⟨Z1180,Z5534,Z1180,Z1180⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6480,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2920 57),Z7366,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z668,Z4692,Z668,Z668⟩,⟨Z1384,(R Z5689 u112 112),Z1384,Z1384⟩,⟨Z2321,Z6736,Z2321,Z2321⟩,⟨(R (R Z3263 u111 111) u123 123),Z7639,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3546,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u90 Z895 90),(R Z4972 u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u65 Z1703 65),Z6062,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,Z6934,Z2645,Z2645⟩⟩,⟨⟨Z332,Z3789,Z332,Z332⟩,⟨Z1100,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1100,Z1100⟩,⟨Z1924,Z6306,Z1924,Z1924⟩,⟨(R u53 Z2760 53),Z7184,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4352,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1224,(R (R Z5596 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u106 Z2180 106),Z6538,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3000 57),Z7418,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z714,(R (R Z4761 u78 78) u112 112),Z714,Z714⟩,⟨Z1430,(R Z5736 u112 112),Z1430,Z1430⟩,⟨Z2362,Z6767,Z2362,Z2362⟩,⟨Z3327,Z7737,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z742,(R (R (R Z4834 u32 32) u78 78) u96 96),Z742,Z742⟩,⟨Z1499,Z5837,Z1499,Z1499⟩,⟨Z2412,(R Z6803 u111 111),Z2412,Z2412⟩⟩,⟨⟨(R u65 Z208 65),Z3611,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z966,(R Z5022 u112 112),Z966,Z966⟩,⟨Z1789,Z6142,Z1789,Z1789⟩,⟨Z2699,Z7043,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1128,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1128,Z1128⟩,⟨(R Z1998 u40 40),Z6382,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2818 53),Z7261,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z623,(R (R Z4455 u32 32) u96 96),Z623,Z623⟩,⟨(R u90 Z1317 90),(R (R Z5631 u32 32) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6618 u111 111),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7453,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3445,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z773,(R (R Z4869 u78 78) u112 112),Z773,Z773⟩,⟨Z1568,Z5966,Z1568,Z1568⟩,⟨(R u64 Z2464 64),Z6846,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z257,Z3683,Z257,Z257⟩,⟨(R u68 Z1002 68),(R Z5095 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z6214,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),Z7073,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1161,Z5500,Z1161,Z1161⟩,⟨(R u104 Z2068 104),Z6434,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u64 Z2868 64),Z7316,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z656,Z4604,Z656,Z656⟩,⟨Z1347,(R (R Z5647 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2276,Z6694,Z2276,Z2276⟩,⟨(R (R Z3206 u122 122) u128 128),Z7522,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3498,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u65 Z843 65),(R Z4898 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1599,Z6022,Z1599,Z1599⟩,⟨Z2598,(R Z6898 u111 111),Z2598,Z2598⟩⟩,⟨⟨Z307,Z3741,Z307,Z307⟩,⟨(R u117 Z1059 117),(R Z5173 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),Z6262,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),(R Z7134 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z545,(R (R Z4139 u32 32) u96 96),Z545,Z545⟩,⟨Z1198,(R Z5559 u112 112),Z1198,Z1198⟩,⟨(R u121 Z2125 121),Z6494,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),(R Z7392 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z672,Z4719,Z672,Z672⟩,⟨(R Z1392 u123 123),(R Z5718 u112 112),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2342 u111 111),Z6743,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u64 Z3269 64),(R Z7649 u111 111),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3574,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u90 Z908 90),(R (R Z4979 u32 32) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1724,Z6074,Z1724,Z1724⟩,⟨(R Z2661 u123 123),Z6942,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z339 4),Z3799,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1107,(R (R Z5246 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u104 Z1952 104),Z6316,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2780 117),Z7193,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4370 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1232 u96 96),(R (R (R Z5601 u32 32) u96 96) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6554,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3012 57),Z7423,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z718,(R (R (R Z4771 u32 32) u78 78) u96 96),Z718,Z718⟩,⟨Z1447,(R Z5789 u112 112),Z1447,Z1447⟩,⟨(R Z2370 u42 42),Z6774,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3339,Z7749,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3355,Z7764,(R u1 Z8 1)⟩,⟨Z723,(R Z4812 u78 78),Z723,Z723⟩,⟨Z1472,(R Z5798 u112 112),Z1472,Z1472⟩,⟨(R (R Z2398 u78 78) u112 112),Z6780,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩⟩,⟨⟨(R u68 Z171 68),Z3582,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z938,(R (R Z4986 u32 32) u96 96),Z938,Z938⟩,⟨(R u106 Z1743 106),Z6094,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2669,Z6977,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z361 68),Z3823,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1116,(R Z5285 u112 112),Z1116,Z1116⟩,⟨(R u104 Z1963 104),Z6336,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2785 117),(R Z7212 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4426 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5617 u32 32) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2198,Z6570,Z2198,Z2198⟩,⟨(R u64 Z3069 64),(R Z7431 u111 111),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z753 u111 111),(R (R Z4842 u78 78) u112 112),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1520,(R Z5845 u112 112),Z1520,Z1520⟩,⟨Z2417,Z6819,Z2417,Z2417⟩⟩,⟨⟨(R u65 Z219 65),Z3639,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u4 Z973 4),Z5032,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,Z6170,Z1802,Z1802⟩,⟨Z2706,Z7056,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z424 65),Z3880,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1137,(R (R Z5442 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u104 Z2009 104),Z6402,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2833 117),(R Z7287 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z641,(R (R Z4464 u32 32) u96 96),Z641,Z641⟩,⟨(R u90 Z1326 90),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2248,Z6640,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7459,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3462,Z88,Z88⟩,⟨(R Z783 u32 32),(R Z4882 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1573,Z5986,Z1573,Z1573⟩,⟨Z2507,Z6874,Z2507,Z2507⟩⟩,⟨⟨Z277,Z3721,Z277,Z277⟩,⟨(R u68 Z1012 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),Z6226,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),Z7095,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z517,(R Z4028 u78 78),Z517,Z517⟩,⟨Z1172,(R (R Z5513 u32 32) u96 96),Z1172,Z1172⟩,⟨(R (R u104 Z2080 104) u112 112),Z6450,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u104 Z2895 104),Z7339,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z661,Z4648,Z661,Z661⟩,⟨Z1368,(R (R Z5652 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2295,Z6718,Z2295,Z2295⟩,⟨(R u64 Z3220 64),Z7574,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3527,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z859,Z4929,Z859,Z859⟩,⟨(R Z1604 u96 96),Z6042,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2610 u122 122),Z6908,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z321,Z3775,Z321,Z321⟩,⟨(R u117 Z1069 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),(R Z6282 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,Z7163,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z555 4),(R Z4228 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1208 u32 32),Z5583,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2166 106),Z6514,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2941 121),Z7401,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z707,(R (R (R Z4738 u32 32) u78 78) u96 96),Z707,Z707⟩,⟨(R (R Z1417 u26 26) u32 32),Z5723,(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨Z2348,Z6749,Z2348,Z2348⟩,⟨(R u64 Z3278 64),(R Z7682 u111 111),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,Z7787,(R u1 Z12 1)⟩,⟨Z729,(R (R (R Z4826 u32 32) u78 78) u96 96),Z729,Z729⟩,⟨Z1479,Z5804,Z1479,Z1479⟩,⟨Z2405,Z6784,Z2405,Z2405⟩⟩,⟨⟨Z175,Z3587,Z175,Z175⟩,⟨Z944,(R (R Z4990 u32 32) u96 96),Z944,Z944⟩,⟨(R u106 Z1755 106),Z6114,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2683,(R Z6998 u111 111),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z371 68),Z3837,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1121,(R Z5295 u112 112),Z1121,Z1121⟩,⟨Z1967,Z6350,Z1967,Z1967⟩,⟨(R u117 Z2789 117),Z7244,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z603,(R (R (R Z4442 u32 32) u96 96) u112 112),Z603,Z603⟩,⟨(R u121 Z1274 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z6588,Z2212,Z2212⟩,⟨Z3098,Z7440,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z757 u111 111),(R Z4847 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u90 Z1544 90),Z5853,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2421,(R Z6826 u111 111),Z2421,Z2421⟩⟩,⟨⟨Z243,Z3645,Z243,Z243⟩,⟨(R u4 Z982 4),Z5042,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,Z6184,Z1813,Z1813⟩,⟨Z2714,Z7063,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z431 65),Z3884,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1151,Z5478,Z1151,Z1151⟩,⟨Z2022,Z6410,Z2022,Z2022⟩,⟨(R u117 Z2843 117),Z7296,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4468 u32 32) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5640 u32 32) u96 96),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R Z2265 u42 42),Z6674,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u64 Z3170 64),(R Z7480 u111 111),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3472,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4886 u78 78) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1592,Z6002,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6885,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z289,Z3729,Z289,Z289⟩,⟨Z1023,(R (R Z5125 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6242,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2739 117),Z7109,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z532,(R Z4039 u78 78),Z532,Z532⟩,⟨Z1177,(R (R Z5518 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z6466,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2907 u128 128),Z7357,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z665,Z4674,Z665,Z665⟩,⟨Z1375,Z5685,Z1375,Z1375⟩,⟨Z2318,Z6727,Z2318,Z2318⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7602 u111 111),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3540,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z888 u26 26),(R Z4959 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u65 Z1692 65),Z6052,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z6923,Z2634,Z2634⟩⟩,⟨⟨Z328,Z3784,Z328,Z328⟩,⟨Z1088,(R (R Z5236 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1913 117),Z6298,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2757 53),Z7176,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4318 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1215,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1215,Z1215⟩,⟨(R u106 Z2173 106),(R Z6524 u111 111),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7411,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z711,(R Z4745 u78 78),Z711,Z711⟩,⟨(R u90 Z1422 90),Z5731,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2356,Z6760,Z2356,Z2356⟩,⟨Z3317,(R Z7724 u111 111),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R Z7812 u111 111),(R u1 Z17 1)⟩,⟨Z736,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z736,Z736⟩,⟨Z1496,(R Z5821 u112 112),Z1496,Z1496⟩,⟨Z2409,Z6791,Z2409,Z2409⟩⟩,⟨⟨(R u65 Z202 65),Z3594,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z956,Z5008,Z956,Z956⟩,⟨Z1782,Z6130,Z1782,Z1782⟩,⟨Z2694,(R Z7028 u111 111),Z2694,Z2694⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3868,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1125,(R Z5424 u112 112),Z1125,Z1125⟩,⟨Z1977,Z6366,Z1977,Z1977⟩,⟨(R u53 Z2809 53),Z7252,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z620,(R (R Z4450 u32 32) u96 96),Z620,Z620⟩,⟨(R u121 Z1280 121),(R (R Z5628 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6602,Z2224,Z2224⟩,⟨(R (R Z3102 u122 122) u123 123),Z7449,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3430,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z762,(R (R Z4852 u78 78) u112 112),Z762,Z762⟩,⟨Z1565,Z5954,Z1565,Z1565⟩,⟨Z2458,Z6843,Z2458,Z2458⟩⟩,⟨⟨Z251,Z3671,Z251,Z251⟩,⟨(R u4 Z989 4),(R (R Z5060 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,Z6200,Z1817,Z1817⟩,⟨Z2718,Z7070,Z2718,Z2718⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z3959,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1157,(R Z5493 u112 112),Z1157,Z1157⟩,⟨(R u104 Z2060 104),Z6418,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u117 Z2847 117),Z7303,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z653,Z4592,Z653,Z653⟩,⟨Z1341,(R (R Z5644 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u106 Z2270 106),(R Z6689 u111 111),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3183,Z7508,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3491,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z811,(R Z4891 u78 78),Z811,Z811⟩,⟨Z1596,(R Z6017 u111 111),Z1596,Z1596⟩,⟨Z2576,Z6891,Z2576,Z2576⟩⟩,⟨⟨Z303,Z3737,Z303,Z303⟩,⟨(R u117 Z1053 117),Z5164,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6256,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2743 117),Z7124,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z541,(R (R Z4072 u32 32) u96 96),Z541,Z541⟩,⟨Z1181,(R Z5535 u112 112),Z1181,Z1181⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6482 u111 111),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2921 57),(R Z7367 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z669,Z4695,Z669,Z669⟩,⟨(R Z1389 u123 123),(R Z5691 u112 112),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2326,Z6737,Z2326,Z2326⟩,⟨(R u64 Z3265 64),Z7643,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3547,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u90 Z899 90),Z4973,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1706,Z6066,Z1706,Z1706⟩,⟨Z2649,Z6936,Z2649,Z2649⟩⟩,⟨⟨Z333,Z3791,Z333,Z333⟩,⟨Z1103,(R (R Z5243 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1942,Z6310,Z1942,Z1942⟩,⟨(R u53 Z2761 53),(R Z7185 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4355,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1229 u96 96),(R (R Z5597 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6544,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z3002 57),Z7419,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z715,(R Z4763 u78 78),Z715,Z715⟩,⟨(R u90 Z1435 90),(R Z5737 u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2363,Z6768,Z2363,Z2363⟩,⟨Z3331,(R Z7738 u111 111),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z743,(R (R (R Z4835 u32 32) u78 78) u96 96),Z743,Z743⟩,⟨Z1500,(R Z5838 u112 112),Z1500,Z1500⟩,⟨Z2413,Z6806,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z212 65),Z3613,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z967,Z5023,Z967,Z967⟩,⟨Z1790,Z6154,Z1790,Z1790⟩,⟨Z2700,Z7048,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z392 1),Z3876,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,(R (R Z5438 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2001 u40 40),Z6386,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2819 53),(R Z7262 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z637,(R (R Z4456 u32 32) u96 96),Z637,Z637⟩,⟨(R u90 Z1319 90),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2239 u123 123),(R Z6620 u111 111),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7454,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3446,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z779 u32 32),(R Z4871 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1569,Z5970,Z1569,Z1569⟩,⟨(R u64 Z2466 64),Z6848,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z264,Z3684,Z264,Z264⟩,⟨(R u68 Z1004 68),(R (R Z5102 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z6218,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z7077,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z493,(R (R (R Z4000 u32 32) u78 78) u96 96),Z493,Z493⟩,⟨Z1163,Z5502,Z1163,Z1163⟩,⟨(R u104 Z2072 104),Z6436,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u64 Z2874 64),Z7328,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z657,Z4612,Z657,Z657⟩,⟨Z1349,(R (R Z5648 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2278,(R Z6702 u111 111),Z2278,Z2278⟩,⟨(R (R Z3207 u122 122) u128 128),Z7526,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3500,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u65 Z845 65),(R Z4902 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1600 u96 96),Z6030,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2602,Z6901,Z2602,Z2602⟩⟩,⟨⟨Z309,Z3749,Z309,Z309⟩,⟨(R u117 Z1062 117),(R Z5177 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),Z6266,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),Z7137,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z546,(R (R Z4140 u32 32) u96 96),Z546,Z546⟩,⟨(R Z1203 u32 32),Z5565,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),Z6498,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z7393,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z676,Z4732,Z676,Z676⟩,⟨(R Z1393 u123 123),Z5719,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2344 u111 111),Z6744,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u64 Z3270 64),Z7655,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3575,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z913,(R (R Z4980 u32 32) u96 96),Z913,Z913⟩,⟨(R Z1734 u42 42),Z6082,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2665 u123 123),(R Z6943 u111 111),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u4 Z340 4),Z3801,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1108,(R Z5261 u112 112),Z1108,Z1108⟩,⟨(R u104 Z1954 104),Z6318,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2781 117),Z7197,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4372 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1233 u96 96),(R (R Z5604 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6556,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z3013 57),Z7424,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z719,(R (R Z4777 u78 78) u112 112),Z719,Z719⟩,⟨Z1450,Z5794,Z1450,Z1450⟩,⟨(R Z2374 u42 42),Z6775,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3341,(R Z7751 u111 111),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R Z7766 u111 111),(R u1 Z9 1)⟩,⟨Z724,(R (R (R Z4813 u32 32) u78 78) u96 96),Z724,Z724⟩,⟨Z1473,(R Z5800 u112 112),Z1473,Z1473⟩,⟨Z2402,Z6781,Z2402,Z2402⟩⟩,⟨⟨(R u68 Z172 68),Z3583,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z940,(R (R Z4987 u32 32) u96 96),Z940,Z940⟩,⟨(R u106 Z1746 106),Z6102,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2670,Z6978,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z365 68),Z3830,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1117,Z5291,Z1117,Z1117⟩,⟨(R u104 Z1964 104),(R Z6338 u111 111),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2786 117),(R Z7224 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z595,(R (R Z4434 u32 32) u96 96),Z595,Z595⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2200,Z6574,Z2200,Z2200⟩,⟨(R u64 Z3070 64),Z7434,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z754 u111 111),(R Z4843 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u90 Z1531 90),(R Z5847 u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2418,Z6820,Z2418,Z2418⟩⟩,⟨⟨Z225,Z3641,Z225,Z225⟩,⟨(R u4 Z976 4),Z5035,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,Z6174,Z1803,Z1803⟩,⟨Z2709,Z7057,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z427 65),Z3881,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1138,Z5456,Z1138,Z1138⟩,⟨(R u104 Z2010 104),Z6404,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2834 117),(R Z7290 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z644,(R (R Z4465 u32 32) u96 96),Z644,Z644⟩,⟨(R u90 Z1328 90),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2250,(R Z6642 u111 111),Z2250,Z2250⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7465 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3469,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z784 u32 32),(R (R Z4883 u78 78) u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1574 u32 32),Z5990,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6875 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z279 u78 78),Z3722,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u68 Z1013 68),(R (R Z5121 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6234,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2736 53),Z7097,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z518,(R Z4031 u78 78),Z518,Z518⟩,⟨Z1174,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1174,Z1174⟩,⟨(R (R u104 Z2081 104) u112 112),Z6454,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u104 Z2897 104),(R Z7340 u111 111),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z662,(R Z4656 u112 112),Z662,Z662⟩,⟨Z1370,(R Z5673 u112 112),Z1370,Z1370⟩,⟨Z2299,Z6719,Z2299,Z2299⟩,⟨(R u64 Z3221 64),(R Z7575 u111 111),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3531,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z864,(R Z4930 u112 112),Z864,Z864⟩,⟨Z1605,Z6044,Z1605,Z1605⟩,⟨(R Z2611 u122 122),Z6913,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z322,Z3776,Z322,Z322⟩,⟨Z1076,(R Z5228 u112 112),Z1076,Z1076⟩,⟨(R u117 Z1907 117),(R Z6284 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),(R Z7164 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4236,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1209,(R (R Z5587 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u106 Z2167 106),Z6518,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2942 121),Z7402,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z708,(R Z4740 u78 78),Z708,Z708⟩,⟨(R Z1418 u26 26),Z5724,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2350,Z6751,Z2350,Z2350⟩,⟨(R u64 Z3281 64),Z7700,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3375,(R Z7788 u111 111),(R u1 Z13 1)⟩,⟨Z732,(R (R (R Z4827 u32 32) u78 78) u96 96),Z732,Z732⟩,⟨Z1481,Z5816,Z1481,Z1481⟩,⟨Z2406,Z6788,Z2406,Z2406⟩⟩,⟨⟨(R u1 Z176 1),Z3589,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z948,Z5003,Z948,Z948⟩,⟨Z1761,Z6118,Z1761,Z1761⟩,⟨Z2691,Z7004,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z372 68),Z3854,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1122,(R Z5297 u112 112),Z1122,Z1122⟩,⟨Z1968,Z6354,Z1968,Z1968⟩,⟨Z2806,(R Z7245 u111 111),Z2806,Z2806⟩⟩,⟨⟨Z609,(R (R (R Z4444 u32 32) u96 96) u112 112),Z609,Z609⟩,⟨(R u121 Z1276 121),(R (R Z5624 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2215,(R Z6590 u111 111),Z2215,Z2215⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z7441 u111 111),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3425,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z758,(R Z4848 u78 78),Z758,Z758⟩,⟨(R (R Z1550 u78 78) u96 96),Z5854,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2423,Z6829,Z2423,Z2423⟩⟩,⟨⟨Z248,Z3647,Z248,Z248⟩,⟨(R u4 Z984 4),Z5044,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,Z6186,Z1814,Z1814⟩,⟨Z2715,Z7064,Z2715,Z2715⟩⟩,⟨⟨Z436,Z3885,Z436,Z436⟩,⟨Z1154,(R Z5488 u112 112),Z1154,Z1154⟩,⟨(R Z2029 u111 111),Z6412,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2844 117),Z7297,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z648 u78 78),Z4520,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5641 u32 32) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2266 u42 42),Z6676,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u64 Z3171 64),(R Z7483 u111 111),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3473,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4887 u78 78) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1593,Z6010,Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6886,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z291,Z3730,Z291,Z291⟩,⟨(R u53 Z1027 53),(R (R Z5126 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),Z6246,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),Z7114,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z535,(R Z4046 u78 78),Z535,Z535⟩,⟨Z1178,(R (R Z5519 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6474,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2916 57),Z7358,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z666,Z4676,Z666,Z666⟩,⟨Z1379,(R Z5687 u112 112),Z1379,Z1379⟩,⟨Z2319,Z6732,Z2319,Z2319⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z7624 u111 111),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3542,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z890 u26 26),Z4960,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u65 Z1698 65),Z6054,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6928,Z2635,Z2635⟩⟩,⟨⟨Z329,Z3786,Z329,Z329⟩,⟨Z1090,(R (R Z5238 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u117 Z1914 117),Z6302,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),Z7178,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4320 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1218,(R (R Z5594 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u106 Z2175 106),Z6526,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2947 57),Z7413,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z712,(R Z4750 u78 78),Z712,Z712⟩,⟨(R u90 Z1424 90),(R Z5733 u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2357,(R Z6761 u111 111),Z2357,Z2357⟩,⟨Z3319,(R Z7727 u111 111),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3382,(R Z7843 u111 111),(R u1 Z18 1)⟩,⟨Z737,(R (R (R Z4832 u32 32) u78 78) u96 96),Z737,Z737⟩,⟨Z1497,(R Z5822 u112 112),Z1497,Z1497⟩,⟨Z2410,Z6801,Z2410,Z2410⟩⟩,⟨⟨(R u65 Z206 65),Z3595,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z961,Z5011,Z961,Z961⟩,⟨Z1787,Z6134,Z1787,Z1787⟩,⟨Z2696,(R Z7031 u111 111),Z2696,Z2696⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3873,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1126,(R (R Z5431 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1990,Z6370,Z1990,Z1990⟩,⟨(R u53 Z2810 53),(R Z7254 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z621,(R (R Z4452 u32 32) u96 96),Z621,Z621⟩,⟨(R u90 Z1315 90),(R (R Z5629 u32 32) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2230,Z6610,Z2230,Z2230⟩,⟨(R (R Z3104 u122 122) u128 128),(R Z7450 u111 111),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3441,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z765,(R Z4858 u78 78),Z765,Z765⟩,⟨Z1566,Z5958,Z1566,Z1566⟩,⟨(R u64 Z2460 64),Z6844,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z253,Z3675,Z253,Z253⟩,⟨(R u4 Z990 4),(R Z5066 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,Z6202,Z1818,Z1818⟩,⟨(R u53 Z2724 53),Z7071,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z3984 u78 78),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨Z1158,Z5494,Z1158,Z1158⟩,⟨(R u104 Z2062 104),Z6422,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2848 117),(R Z7304 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z654,(R Z4596 u112 112),Z654,Z654⟩,⟨Z1344,(R (R Z5645 u32 32) u96 96),Z1344,Z1344⟩,⟨(R u106 Z2271 106),(R Z6690 u111 111),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3204,(R Z7509 u111 111),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3493,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u1 Z814 1),(R Z4894 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1597,(R Z6018 u111 111),Z1597,Z1597⟩,⟨Z2581,Z6892,Z2581,Z2581⟩⟩,⟨⟨Z304,Z3738,Z304,Z304⟩,⟨(R u117 Z1056 117),(R Z5165 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),Z6258,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),Z7128,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z543,Z4088,Z543,Z543⟩,⟨Z1182,Z5551,Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R Z6484 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),Z7379,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z670,Z4704,Z670,Z670⟩,⟨(R Z1390 u123 123),(R Z5692 u112 112),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2328,Z6738,Z2328,Z2328⟩,⟨(R u64 Z3266 64),Z7647,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3548,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u90 Z901 90),Z4975,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,⟨Z2658,Z6937,Z2658,Z2658⟩⟩,⟨⟨Z334,Z3792,Z334,Z334⟩,⟨Z1104,(R (R Z5244 u32 32) u96 96),Z1104,Z1104⟩,⟨(R Z1948 u40 40),Z6312,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2762 53),Z7190,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4364,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1230 u96 96),(R (R Z5599 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6550,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z3010 57),(R Z7420 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z716,(R Z4766 u78 78),Z716,Z716⟩,⟨(R u90 Z1436 90),Z5738,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2364,Z6769,Z2364,Z2364⟩,⟨Z3335,Z7739,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z745,(R (R (R Z4836 u32 32) u78 78) u96 96),Z745,Z745⟩,⟨Z1508,(R Z5839 u112 112),Z1508,Z1508⟩,⟨Z2414,Z6808,Z2414,Z2414⟩⟩,⟨⟨(R u65 Z213 65),Z3620,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z968,Z5028,Z968,Z968⟩,⟨Z1796,Z6156,Z1796,Z1796⟩,⟨Z2701,Z7049,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z398 1),Z3877,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1132,(R (R Z5439 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2003,Z6388,Z2003,Z2003⟩,⟨(R u53 Z2820 53),(R Z7269 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z638,(R (R Z4458 u32 32) u96 96),Z638,Z638⟩,⟨(R u90 Z1320 90),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2240 u111 111) u123 123),Z6622,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7456,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3451,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z780,(R Z4875 u78 78),Z780,Z780⟩,⟨Z1570,Z5974,Z1570,Z1570⟩,⟨Z2467,Z6852,Z2467,Z2467⟩⟩,⟨⟨Z270,Z3686,Z270,Z270⟩,⟨(R u68 Z1006 68),(R (R Z5115 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),Z6220,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),Z7078,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z512,(R Z4016 u78 78),Z512,Z512⟩,⟨Z1164,(R (R Z5509 u32 32) u96 96),Z1164,Z1164⟩,⟨(R (R u104 Z2077 104) u112 112),(R Z6438 u111 111),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨(R u64 Z2877 64),Z7333,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z658,Z4620,Z658,Z658⟩,⟨Z1358,(R (R Z5649 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u106 Z2282 106),Z6713,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3208 u128 128),(R Z7528 u111 111),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3501,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u65 Z849 65),(R (R Z4908 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1601 u96 96),Z6034,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2605,Z6902,Z2605,Z2605⟩⟩,⟨⟨Z310,Z3754,Z310,Z310⟩,⟨(R u117 Z1064 117),(R (R Z5209 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),Z6274,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2750 117),Z7141,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4167,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1204 u32 32),(R Z5570 u112 112),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u121 Z2128 121),Z6500,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),Z7398,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z677,(R Z4734 u78 78),Z677,Z677⟩,⟨Z1394,Z5720,Z1394,Z1394⟩,⟨(R Z2345 u111 111),(R Z6745 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u64 Z3272 64),Z7656,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3577,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z917,(R (R Z4982 u32 32) u96 96),Z917,Z917⟩,⟨Z1735,Z6086,Z1735,Z1735⟩,⟨Z2666,Z6949,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z345 4),Z3803,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1110,Z5277,Z1110,Z1110⟩,⟨Z1955,Z6322,Z1955,Z1955⟩,⟨(R u117 Z2782 117),Z7198,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4407,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1234 u96 96),(R (R Z5605 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2189,(R Z6558 u111 111),Z2189,Z2189⟩,⟨(R u57 Z3014 57),Z7425,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z720,(R Z4799 u78 78),Z720,Z720⟩,⟨Z1469,Z5795,Z1469,Z1469⟩,⟨(R u106 Z2379 106),(R Z6776 u111 111),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3351,Z7759,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3359,Z7772,(R u1 Z10 1)⟩,⟨Z725,(R (R Z4819 u78 78) u112 112),Z725,Z725⟩,⟨Z1475,(R Z5801 u112 112),Z1475,Z1475⟩,⟨Z2403,Z6782,Z2403,Z2403⟩⟩,⟨⟨(R u68 Z173 68),Z3585,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z941,(R (R Z4988 u32 32) u96 96),Z941,Z941⟩,⟨(R u106 Z1749 106),Z6106,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2671,(R Z6979 u111 111),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z366 68),Z3833,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1119,(R Z5293 u112 112),Z1119,Z1119⟩,⟨(R u104 Z1965 104),(R Z6340 u111 111),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2787 117),Z7229,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z599,(R (R Z4438 u32 32) u96 96),Z599,Z599⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5621 u32 32) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2207,Z6582,Z2207,Z2207⟩,⟨(R u64 Z3071 64),Z7435,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z755 u111 111),(R Z4844 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u90 Z1533 90),(R Z5848 u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2419,Z6824,Z2419,Z2419⟩⟩,⟨⟨Z228,Z3642,Z228,Z228⟩,⟨(R u4 Z978 4),(R Z5036 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z6178,Z1805,Z1805⟩,⟨Z2710,Z7058,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z428 65),Z3882,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1146,(R Z5457 u112 112),Z1146,Z1146⟩,⟨(R u104 Z2013 104),Z6406,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2835 117),Z7293,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z645,(R (R Z4466 u32 32) u96 96),Z645,Z645⟩,⟨(R u90 Z1331 90),(R (R Z5638 u32 32) u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2263 u42 42),(R Z6644 u111 111),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7471 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3470,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4884 u78 78) u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1590,Z5994,Z1590,Z1590⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6878 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z280 u78 78),Z3726,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u68 Z1015 68),(R (R Z5123 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),Z6236,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),Z7098,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z523,(R Z4032 u78 78),Z523,Z523⟩,⟨Z1175,(R (R Z5516 u32 32) u96 96),Z1175,Z1175⟩,⟨(R (R u104 Z2082 104) u112 112),Z6460,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R u104 Z2901 104),Z7349,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z663,(R Z4668 u112 112),Z663,Z663⟩,⟨Z1372,(R Z5680 u112 112),Z1372,Z1372⟩,⟨Z2306,Z6721,Z2306,Z2306⟩,⟨Z3237,Z7600,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3538,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z885 u26 26),Z4936,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u1 Z1663 1),Z6046,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6914 u111 111),Z2613,Z2613⟩⟩,⟨⟨Z323,Z3778,Z323,Z323⟩,⟨Z1077,Z5234,Z1077,Z1077⟩,⟨(R u117 Z1909 117),Z6286,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2755 53),(R Z7167 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4248,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1211,(R (R Z5589 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u106 Z2169 106),Z6520,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2943 121),Z7407,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z709,(R Z4743 u78 78),Z709,Z709⟩,⟨(R Z1419 u32 32),(R Z5725 u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2351,Z6754,Z2351,Z2351⟩,⟨(R u64 (R Z3286 u32 32) 64),Z7701,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3376,(R Z7791 u111 111),(R u1 Z14 1)⟩,⟨Z733,(R (R (R Z4829 u32 32) u78 78) u96 96),Z733,Z733⟩,⟨Z1487,(R Z5817 u112 112),Z1487,Z1487⟩,⟨Z2407,Z6789,Z2407,Z2407⟩⟩,⟨⟨(R u1 Z180 1),Z3591,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z950,Z5004,Z950,Z950⟩,⟨Z1765,Z6122,Z1765,Z1765⟩,⟨Z2692,Z7005,Z2692,Z2692⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3861,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1123,Z5309,Z1123,Z1123⟩,⟨Z1970,Z6358,Z1970,Z1970⟩,⟨(R u53 Z2807 53),Z7248,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z615,(R (R Z4446 u32 32) u96 96),Z615,Z615⟩,⟨(R u121 Z1277 121),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,(R Z6592 u111 111),Z2217,Z2217⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z7444,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3427,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z759,(R Z4850 u78 78),Z759,Z759⟩,⟨Z1553,Z5855,Z1553,Z1553⟩,⟨Z2455,Z6835,Z2455,Z2455⟩⟩,⟨⟨Z249,Z3649,Z249,Z249⟩,⟨(R u4 Z986 4),Z5045,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,Z6190,Z1815,Z1815⟩,⟨Z2716,(R Z7065 u111 111),Z2716,Z2716⟩⟩,⟨⟨Z440,Z3886,Z440,Z440⟩,⟨Z1155,(R Z5490 u112 112),Z1155,Z1155⟩,⟨(R u104 Z2057 104),Z6414,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u117 Z2845 117),Z7298,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4528 u112 112),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5642 u32 32) u96 96),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2267,(R Z6678 u111 111),Z2267,Z2267⟩,⟨(R u64 Z3173 64),Z7484,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3488,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4888 u78 78) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1594,Z6014,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6888,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z301,Z3733,Z301,Z301⟩,⟨(R u53 Z1032 53),Z5157,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),Z6250,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),Z7118,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z538,(R Z4048 u78 78),Z538,Z538⟩,⟨Z1179,(R (R Z5520 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6478,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2917 57),(R Z7359 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z667,Z4690,Z667,Z667⟩,⟨Z1381,(R Z5688 u112 112),Z1381,Z1381⟩,⟨Z2320,Z6733,Z2320,Z2320⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7627 u111 111),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3543,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u90 Z892 90),(R (R Z4966 u32 32) u96 96),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u65 Z1700 65),Z6058,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,(R Z6929 u111 111),Z2639,Z2639⟩⟩,⟨⟨Z330,Z3787,Z330,Z330⟩,⟨Z1093,(R (R Z5239 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u117 Z1917 117),Z6304,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),Z7179,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4344 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1221,(R (R Z5595 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u106 Z2177 106),Z6534,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2951 57),Z7414,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z713,(R (R (R Z4755 u32 32) u78 78) u96 96),Z713,Z713⟩,⟨Z1429,(R Z5734 u112 112),Z1429,Z1429⟩,⟨Z2358,Z6764,Z2358,Z2358⟩,⟨Z3323,Z7733,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R Z7849 u111 111),(R u65 Z20 65)⟩,⟨Z739,(R (R (R Z4833 u32 32) u78 78) u96 96),Z739,Z739⟩,⟨Z1498,Z5823,Z1498,Z1498⟩,⟨Z2411,Z6802,Z2411,Z2411⟩⟩,⟨⟨(R u65 Z207 65),Z3596,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z964,Z5021,Z964,Z964⟩,⟨Z1788,Z6138,Z1788,Z1788⟩,⟨Z2697,Z7038,Z2697,Z2697⟩⟩,⟨⟨Z387,Z3874,Z387,Z387⟩,⟨Z1127,(R (R Z5435 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1995,Z6374,Z1995,Z1995⟩,⟨(R u53 Z2817 53),Z7260,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z622,(R (R Z4454 u32 32) u96 96),Z622,Z622⟩,⟨(R u90 Z1316 90),(R (R Z5630 u32 32) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6614,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3105,Z7451,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3443,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z771,(R Z4868 u78 78),Z771,Z771⟩,⟨Z1567,Z5962,Z1567,Z1567⟩,⟨Z2461,(R Z6845 u111 111),Z2461,Z2461⟩⟩,⟨⟨Z254,Z3679,Z254,Z254⟩,⟨(R u68 Z999 68),(R (R Z5089 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),Z6206,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z7072,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z3994 u78 78),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1160,Z5496,Z1160,Z1160⟩,⟨(R u104 Z2066 104),Z6430,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2859,Z7305,Z2859,Z2859⟩⟩,⟨⟨Z655,Z4600,Z655,Z655⟩,⟨Z1346,(R (R Z5646 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u106 Z2272 106),(R Z6692 u111 111),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7518,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3495,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u65 Z840 65),(R Z4895 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1598,(R Z6020 u111 111),Z1598,Z1598⟩,⟨Z2582,Z6897,Z2582,Z2582⟩⟩,⟨⟨Z306,Z3739,Z306,Z306⟩,⟨(R u117 Z1058 117),Z5171,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z7133,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z544,(R (R Z4138 u32 32) u96 96),Z544,Z544⟩,⟨Z1186,(R Z5552 u112 112),Z1186,Z1186⟩,⟨(R u121 Z2123 121),Z6486,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),Z7388,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z671,Z4708,Z671,Z671⟩,⟨(R Z1391 u123 123),Z5717,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2330,Z6739,Z2330,Z2330⟩,⟨(R u64 Z3267 64),Z7648,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3550,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u90 Z905 90),Z4978,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1715,Z6070,Z1715,Z1715⟩,⟨(R Z2660 u123 123),Z6941,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z335 4),Z3793,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1105,(R (R Z5245 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u104 Z1951 104),Z6314,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2763 53),Z7192,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4368,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1231,(R (R Z5600 u32 32) u96 96),Z1231,Z1231⟩,⟨(R (R u106 Z2186 106) u122 122),Z6552,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z3011 57),Z7421,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z717,(R Z4769 u78 78),Z717,Z717⟩,⟨(R Z1445 u96 96),Z5740,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2368,Z6770,Z2368,Z2368⟩,⟨Z3337,(R Z7745 u111 111),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z748,(R (R (R Z4837 u32 32) u78 78) u96 96),Z748,Z748⟩,⟨Z1509,(R Z5840 u112 112),Z1509,Z1509⟩,⟨Z2415,Z6809,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z214 65),Z3633,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z969,(R Z5029 u112 112),Z969,Z969⟩,⟨Z1797,(R Z6158 u111 111),Z1797,Z1797⟩,⟨Z2703,(R Z7050 u111 111),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z415 65),Z3878,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1134,(R (R Z5440 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u104 Z2004 104),(R Z6390 u111 111),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2821 53),(R Z7275 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z639,(R (R Z4460 u32 32) u96 96),Z639,Z639⟩,⟨(R u90 Z1322 90),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6634,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7457,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3456,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z781 u32 32),(R (R Z4876 u78 78) u112 112),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1571,Z5978,Z1571,Z1571⟩,⟨(R u64 Z2470 64),(R Z6853 u111 111),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R Z275 u78 78),Z3718,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u68 Z1008 68),(R (R Z5118 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),(R Z6222 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),(R Z7079 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z514,(R (R Z4024 u78 78) u112 112),Z514,Z514⟩,⟨Z1167,(R (R Z5510 u32 32) u96 96),Z1167,Z1167⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z6440 u111 111),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u104 Z2891 104),Z7334,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z659,(R Z4624 u112 112),Z659,Z659⟩,⟨Z1363,(R (R Z5650 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u106 Z2284 106),Z6716,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3211,Z7535,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3503,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u65 Z851 65),(R (R Z4924 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1602 u96 96),Z6038,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2607 u122 122),Z6905,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,⟨(R u117 Z1065 117),(R Z5215 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1900 117),Z6278,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),(R Z7142 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4202 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1205,(R Z5571 u112 112),Z1205,Z1205⟩,⟨(R u106 Z2163 106),Z6502,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2939 121),Z7399,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z705,(R Z4736 u78 78),Z705,Z705⟩,⟨(R (R Z1415 u26 26) u32 32),Z5721,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2346,Z6746,Z2346,Z2346⟩,⟨(R u64 Z3275 64),(R Z7657 u111 111),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3579,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z926,(R (R Z4983 u32 32) u96 96),Z926,Z926⟩,⟨(R Z1736 u42 42),(R Z6090 u111 111),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2667,Z6967,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z346 4),Z3806,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1113,(R Z5278 u112 112),Z1113,Z1113⟩,⟨(R u104 Z1961 104),Z6330,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2783 117),(R Z7199 u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4416,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1235,(R (R Z5606 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2194,Z6562,Z2194,Z2194⟩,⟨(R u57 Z3015 57),Z7429,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z721,(R (R (R Z4800 u32 32) u78 78) u96 96),Z721,Z721⟩,⟨Z1470,(R Z5796 u112 112),Z1470,Z1470⟩,⟨(R u106 Z2380 106),Z6777,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3352,(R Z7760 u111 111),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33372 ok33372)
